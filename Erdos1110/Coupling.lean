module

public import Erdos1110.Localisation
public import Erdos1110.Matching
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp

@[expose] public section

section MajorArcsLocalised

/-!
# A common grid law for density and the finite searches

The same pair of finite mixtures supplies both native marginals, the
antichain and unit support, and the input to the finite Fourier inequality.
-/

namespace Erdos1110.GridLaw
open Finset ZMod

/-- The path-level estimate applies at fixed physical roots. -/
theorem energy_pair_le_path
    {m B₁ B₂ : ℕ} [NeZero m] [NeZero B₁] [NeZero B₂]
    {α β : Type*} {δ : α → Type*} {γ : β → Type*}
    (P : GridLaw α) (Q : GridLaw β)
    (R : ∀ a, GridLaw (δ a)) (S : ∀ b, GridLaw (γ b))
    (F : Sigma δ → ℕ) (G : Sigma γ → ℕ)
    (f : ZMod m → ZMod B₁ → ↥P.outcomes → PathScore)
    (g : ZMod m → ZMod B₂ → ↥Q.outcomes → PathScore)
    (hf : ∀ j u a, (f j u a).weight = P.scheduleWeight R F j u a)
    (hg : ∀ j u b, (g j u b).weight = Q.scheduleWeight S G j u b)
    (s : Finset (ZMod (B₁ * B₂ * m))) :
    (∑ k ∈ s, ‖dft (((P.mix R).prod (Q.mix S)).law (B₁ * B₂ * m)
      (pairedValue B₁ B₂ F G)) k‖ ^ 2) ≤
      ∑ k ∈ s, (PathScore.paired f g 0 0 k) ^ 2 := by
  refine sum_le_sum fun k _ => ?_
  simp only [PathScore.paired, PathScore.root, PathScore.tilt_zero, hf, hg]
  exact P.energy_pair_le Q R S F G k

end Erdos1110.GridLaw

namespace Erdos1110.PhysicalWing
open Finset ZMod

variable {p q w n w' n' A B r s k Y M D K : ℕ} [NeZero p] [NeZero q]
    [NeZero A] [NeZero B] [NeZero M] {α β : Type} {e : ℝ}

/-- Once the tail is bounded, no further conditioning of the physical law
is needed to use it in the two native searches. -/
theorem physicalLocalisedAt (W : PhysicalWing p q w n α) (V : PhysicalWing q p w' n' β)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hW : W.HasBalance A) (hV : V.HasBalance B)
    (a : A ∣ q ^ s) (b : B ∣ p ^ r)
    (kw : s + k ≤ w * n) (kv : r + k ≤ w' * n')
    (size : W.joinedLimit V ≤ Y) (grid : Y < M) (dvd : D ∣ M)
    (tail : (∑ j ∈ (majorArcs M D K)ᶜ,
      ‖dft ((W.law.prod V.law).law M (W.joined V)) j‖ ^ 2) ≤ e ^ 2) :
    PhysicalLocalisedAt p q r s Y D K k e := by
  refine ⟨_, W.law.prod V.law, W.joined V, M, inferInstance, grid, dvd, ?_, tail, ?_, ?_⟩
  · intro v hv
    obtain ⟨hi, hu, hr⟩ := W.joined_support V hp hq hc v hv
    exact ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans size⟩, hu, hr⟩
  · have hz := (V.kills hc.symm (pow_dvd_pow p kv) hV).mono b
    exact hz.right W.law W.read (hc.symm.pow _ _) _
  · have hz := (W.kills hc (pow_dvd_pow q kw) hW).mono a
    exact hz.left V.law V.read (hc.pow _ _) _

/-- Tail-input form for the weighted centres proof, with the concrete grid
and exactly one copy of each primary modulus. -/
theorem physicalLocalisedAt_of_paths {m : ℕ} [NeZero m]
    (W : PhysicalWing p q w n α) (V : PhysicalWing q p w' n' β)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hW : W.HasBalance A) (hV : V.HasBalance B)
    (a : A ∣ q ^ s) (b : B ∣ p ^ r)
    (kw : s + k ≤ w * n) (kv : r + k ≤ w' * n')
    (size : W.joinedLimit V ≤ Y)
    (grid : Y < base q w n * base p w' n' * m)
    (dvd : D ∣ base q w n * base p w' n' * m)
    (f : ZMod m → ZMod (base q w n) → ↥W.schedules.outcomes → PathScore)
    (g : ZMod m → ZMod (base p w' n') → ↥V.schedules.outcomes → PathScore)
    (hf : ∀ j u i, (f j u i).weight = W.schedules.scheduleWeight W.sample W.read j u i)
    (hg : ∀ j u i, (g j u i).weight = V.schedules.scheduleWeight V.sample V.read j u i)
    (tail : (∑ j ∈ (majorArcs (base q w n * base p w' n' * m) D K)ᶜ,
      (PathScore.paired f g 0 0 j) ^ 2) ≤ e ^ 2) :
    PhysicalLocalisedAt p q r s Y D K k e := by
  apply W.physicalLocalisedAt V hp hq hc hW hV a b kw kv size grid dvd
  exact (W.schedules.energy_pair_le_path V.schedules W.sample V.sample W.read V.read
    f g hf hg _).trans tail

end Erdos1110.PhysicalWing

end MajorArcsLocalised

section Matched

/-!
# Physical laws at matched scales

The hypotheses below are all estimates at finite word lengths. The same
schedule weights occur in the Fourier transform, both one-wing estimates
and the deterministic-profile estimate. No concentration or density is
assumed. The two native depths may be increased after fixing the arcs.
-/

namespace Erdos1110

open PhysicalWing PathScore

/-- Data for a single finite wing. Its length, height budget, native
modulus and path weights are shared by the three estimates. -/
structure ScoredWing (p q w n m h : ℕ) [NeZero m] [NeZero q]
    (M : GridMenu q) (r : Rates) where
  α : Type
  words : PhysicalWing p q w n α
  budget : words.columns = p ^ h
  balance : words.HasBalance M.A
  score : ZMod m → ZMod (base q w n) → ↥words.schedules.outcomes → PathScore
  weight : ∀ j u i, (score j u i).weight =
    words.schedules.scheduleWeight words.sample words.read j u i
  geo : Geometry p M score
  length : ∀ i, (geo.wing i).n = n
  sums : OneWing score r.a r.b r.c r.C

/-- The word construction and three estimates at all sufficiently large
comparable grids. The tolerance is absent from this statement. -/
def MatchedEstimates (p q r s : ℕ) [NeZero p] [NeZero q] : Prop :=
  ∃ w v H G : ℕ, 0 < w ∧ 0 < v ∧ q ^ (w*2) < p ^ H ∧ p ^ (v*2) < q ^ G ∧
  ∀ S : ℕ, 0 < S → ∃ (M : GridMenu q) (N : GridMenu p) (a : Rates) (L : ℕ),
    M.A ∣ q ^ s ∧ N.A ∣ p ^ r ∧
    ∀ i j m : ℕ, ∀ [NeZero m], L ≤ i → L ≤ j → L < m →
      p ^ (H*i) < m * q ^ (w*(2*i)) → q ^ (G*j) < m * p ^ (v*(2*j)) →
      m * q ^ (w*(2*i)) ≤ S * p ^ (H*i) → m * p ^ (v*(2*j)) ≤ S * q ^ (G*j) →
      ∃ (X : ScoredWing p q w (2*i) m (H*i) M a)
        (Y : ScoredWing q p v (2*j) m (G*j) N a),
        Nonempty (ProfileBounds X.score Y.score a.A a.E a.D a.ρ a.t)

private theorem drift_lt {B C R T u v m : ℕ} (hB : 0 < B) (hC : 0 < C)
    (h : C * (R * (u+1)) + B * (T * (v+1)) < B * C * m) :
    R < m * B ∧ T < m * C := by
  have h₁ := (Nat.le_add_right _ _).trans_lt h
  have h₂ := (Nat.le_add_left _ _).trans_lt h
  constructor
  · apply (mul_lt_mul_iff_right₀ hC).mp
    calc
      _ ≤ C * (R * (u+1)) := Nat.mul_le_mul_left C (Nat.le_mul_of_pos_right _ (by omega))
      _ < B * C * m := h₁
      _ = _ := by ac_rfl
  · apply (mul_lt_mul_iff_right₀ hB).mp
    calc
      _ ≤ B * (T * (v+1)) := Nat.mul_le_mul_left B (Nat.le_mul_of_pos_right _ (by omega))
      _ < B * C * m := h₂
      _ = _ := by ac_rfl

theorem MatchedEstimates.localise {p q r s : ℕ} [NeZero p] [NeZero q]
    (data : MatchedEstimates p q r s)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) :
    PhysicalLocalisation p q r s := by
  obtain ⟨w,v,H,G,hw,hv,h₁,h₂,make⟩ := data
  apply physicalLocalisation_of_matched_scales hp hq hw hv h₁ h₂
  intro S hS e he
  obtain ⟨M,N,a,L,hM,hN,build⟩ := make S hS
  obtain ⟨c⟩ := cut_exists M N a he
  refine ⟨c.denom,c.K,c.native,?_⟩
  intro k hk
  refine ⟨L + c.mesh + c.L + r + s + k,?_⟩
  intro i j m Y hi hj hm size grid r₁ r₂
  have : NeZero m := ⟨by omega⟩
  have : NeZero M.A := ⟨M.posA.ne'⟩
  have : NeZero N.A := ⟨N.posA.ne'⟩
  obtain ⟨hx,hy⟩ := drift_lt (by positivity) (by positivity) (size.trans_lt grid)
  obtain ⟨X,Z,⟨prof⟩⟩ := build i j m (by omega) (by omega) (by omega) hx hy r₁ r₂
  have nx : ∀ t, 2 * c.L ≤ (X.geo.wing t).n := fun t => by rw [X.length]; omega
  have nz : ∀ t, 2 * c.L ≤ (Z.geo.wing t).n := fun t => by rw [Z.length]; omega
  obtain ⟨dvd,tail⟩ := c.major hc X.geo Z.geo nx nz (by omega) X.sums Z.sums prof
  have kx : s + k ≤ w * (2*i) :=
    le_trans (by omega : s + k ≤ 2*i) (Nat.le_mul_of_pos_left _ hw)
  have kz : r + k ≤ v * (2*j) :=
    le_trans (by omega : r + k ≤ 2*j) (Nat.le_mul_of_pos_left _ hv)
  have hsize : X.words.joinedLimit Z.words ≤ Y := by
    rw [joinedLimit, limit, limit, X.budget, Z.budget]
    exact size
  exact X.words.physicalLocalisedAt_of_paths Z.words hp hq hc
    X.balance Z.balance hM hN kx kz hsize grid dvd X.score Z.score X.weight Z.weight tail

end Erdos1110

end Matched

section Alphabet

/-!
# From the two fixed alphabets to matched grids

We first make both damping constants and prefactors common. Only after
the one-wing bounds and the deletion saving are fixed do we choose
the rate at which the deterministic estimate must hold.
-/

namespace Erdos1110

open Finset PathScore

namespace PathScore

theorem allRoots_mono {m B : ℕ} [NeZero B] {ι : Type*} [Fintype ι]
    (f : ZMod m → ZMod B → ι → PathScore)
    {a a' c c' : ℝ} (ha : a ≤ a') (hc : c ≤ c') (j : ZMod m) :
    allRoots f a c' j ≤ allRoots f a' c j := by
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (f j u i).nonneg
  exact Real.exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_right ha (f j u i).gaps_nonneg)
    (mul_le_mul_of_nonneg_right hc (f j u i).bad_nonneg))

end PathScore

namespace GridAlphabet.Settings

variable {p q S i m : ℕ} [NeZero p] [NeZero q]
  {G : GridAlphabet p q} {H : GridAlphabet q p}
  {μ : Settings G} {ν : Settings H}

omit [NeZero p] in
theorem one_wing (hf : μ.FibreBound) (hi : μ.InverseBound) (hS : 0 < S) :
    ∃ c C : ℝ, ∃ L : ℕ, ∀ c' C' : ℝ, c ≤ c' → C ≤ C' →
    ∀ n m : ℕ, ∀ [NeZero m], L ≤ n → L < m → G.Fits S n m →
      OneWing (μ.scores (n := n) (m := m)) (2/5) (11/10) c' C' := by
  obtain ⟨c₁,C₁,L₁,f⟩ := hf
  obtain ⟨c₂,C₂,L₂,g⟩ := hi S hS
  refine ⟨max c₁ c₂, max C₁ C₂, L₁ + L₂, ?_⟩
  intro c C hc hC n m _ hn hm hfit
  obtain ⟨hc₁,hc₂⟩ := max_le_iff.mp hc
  obtain ⟨hC₁,hC₂⟩ := max_le_iff.mp hC
  constructor
  · exact fun j => (allRoots_mono _ le_rfl hc₁ j).trans ((f n m (by omega) j).trans hC₁)
  · exact (sum_le_sum fun j _ => allRoots_mono _ le_rfl hc₂ j).trans
      ((g n m (by omega) (by omega) hfit).trans hC₂)

noncomputable def scored (μ : Settings G) (a : Rates) [NeZero m]
    (hi : 0 < i) (fit : m * G.B i ≤ S * p ^ (G.pairHeight * i))
    (h : OneWing (μ.scores (n := i) (m := m)) a.a a.b a.c a.C) :
    ScoredWing p q G.w (2*i) m (G.pairHeight*i) (μ.menu S) a where
  α := Finset ℕ
  words := G.wing hi
  budget := rfl
  balance := G.wing_balance hi
  score := μ.scores (n := i) (m := m)
  weight := μ.weight_eq hi
  geo := μ.geometry S fit
  length := μ.geometry_length S fit
  sums := h

theorem matched {r s : ℕ}
    (x : G.A ∣ q ^ s) (y : H.A ∣ p ^ r)
    (fx : μ.FibreBound) (fy : ν.FibreBound)
    (ix : μ.InverseBound) (iy : ν.InverseBound)
    (prof : μ.ProfileBound ν) : MatchedEstimates p q r s := by
  refine ⟨G.w,H.w,G.pairHeight,H.pairHeight,G.width,H.width,
    G.expands_pair,H.expands_pair,?_⟩
  intro S hS
  obtain ⟨c₁,C₁,L₁,u⟩ := one_wing fx ix hS
  obtain ⟨c₂,C₂,L₂,v⟩ := one_wing fy iy hS
  obtain ⟨A,D,ρ,hA,hD,hρ,det⟩ := prof S hS
  let c := max 0 (max c₁ c₂)
  let C := max C₁ C₂
  have hc : 0 ≤ c := le_max_left _ _
  have hd : 0 < (3 * (2/5 : ℝ) - 11/10) / 4 := by norm_num
  obtain ⟨σ,t,hσ,ht,pays,tr⟩ := exists_tilt_rates hd hc hD hρ
  obtain ⟨E,hE,L,de⟩ := det t ht
  let a : Rates := ⟨2/5,11/10,c,C,A,E,D,ρ,σ,t,hA,hE,hD,
    add_pos_of_pos_of_nonneg hd hc,hσ,ht,pays,tr⟩
  refine ⟨μ.menu S,ν.menu S,a,L₁ + L₂ + L + 1,x,y,?_⟩
  intro i j m _ hi hj hm i₁ j₁ i₂ j₂
  have fit₁ : G.Fits S i m := ⟨i₁,i₂⟩
  have fit₂ : H.Fits S j m := ⟨j₁,j₂⟩
  have bu := u c C ((le_max_left _ c₂).trans (le_max_right 0 _)) (le_max_left _ _)
    i m (by omega) (by omega) fit₁
  have bv := v c C ((le_max_right c₁ _).trans (le_max_right 0 _)) (le_max_right _ _)
    j m (by omega) (by omega) fit₂
  exact ⟨μ.scored a (by omega : 0 < i) i₂ bu, ν.scored a (by omega : 0 < j) j₂ bv,
    de i j m (by omega) (by omega) (by omega) fit₁ fit₂⟩

end GridAlphabet.Settings
end Erdos1110

end Alphabet

section ExtractionFlag

/-!
Candidate estimates can be made directly on the physical slot alphabet.
The injective change of labels sends the quiet symbol to none. This lets
the physical tests run independently of the occupied-rank parametrisation.
-/

open Finset
open scoped Classical

namespace Erdos1110

variable {Ω Α : Type*} [Zero Α] {sym : Ω → ℕ → Α} {W V : Finset Ω}
variable {w : Ω → ℕ → ℝ} {T t n : ℕ} {κ G B : ℝ} {slope : ℕ → ℝ}

namespace Extraction

noncomputable def flag (sym : Ω → ℕ → Α) (u : Ω) (t : ℕ) : Option Α :=
  if sym u t = 0 then none else some (sym u t)

@[simp] theorem flag_eq_none {u : Ω} :
    flag sym u t = none ↔ sym u t = 0 := by
  by_cases h : sym u t = 0 <;> simp [flag, h]

@[simp] theorem flag_eq_flag {u v : Ω} :
    flag sym u t = flag sym v t ↔ sym u t = sym v t := by
  by_cases hu : sym u t = 0
  · by_cases hv : sym v t = 0 <;> simp [flag, hu, hv, eq_comm]
  by_cases hv : sym v t = 0 <;> simp [flag, hu, hv]

/-- The finite estimate required of any fixed family of physical slot words. -/
def SlotPressure (sym : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (W : Finset Ω)
    (T : ℕ) (κ G : ℝ) (B : ℕ) : Prop :=
  ∀ V : Finset Ω, V ⊆ W → V.Nonempty → ∀ (S : Finset ℕ) (lo : ℕ),
    Framed V (flag sym) S lo T →
    (∑ i ∈ range (S.card - 1), Packing.gapCost (Packing.sortedPositions S) i) ≤
        G * S.card →
    B ≤ S.card →
    partition V (candidateCode (flag sym) S) (candidateWeight w S) S.card ≤
        Real.exp (κ * S.card)

theorem SlotPressure.subset (h : SlotPressure sym w W T κ G n) (hs : V ⊆ W) :
    SlotPressure sym w V T κ G n :=
  fun U hu => h U (hu.trans hs)

end Extraction

local instance : Zero (Option Α) := ⟨none⟩

/-- The slot tests are unchanged by the injective relabelling. -/
def TwoStart.SlotModel.flag (m : TwoStart.SlotModel W sym T B slope) :
    TwoStart.SlotModel W (Extraction.flag sym) T B slope where
  L := m.L
  R := m.R
  left := m.left
  right := m.right
  left_ok := m.left_ok
  right_ok := m.right_ok
  hB := m.hB
  bounded := m.bounded
  base := m.base
  transported := m.transported
  reports := fun a ha b hb t ht =>
    Extraction.flag_eq_flag.trans (m.reports a ha b hb t ht)
  quiet := fun a ha t ht => Extraction.flag_eq_none.trans (m.quiet a ha t ht)

end Erdos1110

end ExtractionFlag

section LongWaitBudget

/-!
A budget on logarithmic gaps after exempting one gap, including the possible
terminal gap, controls the total binary scale.
The exempt index can be arbitrary.
-/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait

variable {J T i j e : ℕ} {x : ℕ → ℕ} {B : ℝ}

/-- Append the terminal cut at rank J. -/
def augmented (x : ℕ → ℕ) (T J i : ℕ) : ℕ := if i = J then T else x i

theorem gap_augmented (x : ℕ → ℕ) (T : ℕ) (hi : i < J) :
    gap (augmented x T J) i = gap x i := by
  cases i with
  | zero => simp [gap, augmented, ne_of_lt hi]
  | succ i => simp [augmented, ne_of_lt hi, show i ≠ J by omega]

def logGap (x : ℕ → ℕ) (i : ℕ) : ℝ := Real.log (1 + (gap x i : ℝ))

theorem logGap_nonneg (x : ℕ → ℕ) (i : ℕ) : 0 ≤ logGap x i :=
  Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))

def residual (x : ℕ → ℕ) (T J e : ℕ) : ℝ :=
  ∑ i ∈ (range (J+1)).erase e, logGap (augmented x T J) i

theorem span_cost (x : ℕ → ℕ) (hij : i ≤ j) :
    Real.log (1 + ((x j - x i : ℕ) : ℝ)) ≤ ∑ h ∈ Ioc i j, logGap x h := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [sum_Ioc_succ_top hij]
    refine le_trans ?_ (add_le_add ih (le_refl _))
    rw [logGap, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have h : ((x (j+1) - x i : ℕ) : ℝ) ≤ ((x j - x i : ℕ) : ℝ) + gap x (j+1) := by
      exact_mod_cast (show x (j+1) - x i ≤ x j - x i + gap x (j+1) by rw [gap_succ]; omega)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (x j - x i))
      (Nat.cast_nonneg (α := ℝ) (gap x (j+1)))]

theorem binary_le_log {m d : ℕ} (h : m ≤ d) :
    (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (1 + (d : ℝ)) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  have hh := Nat.pow_log_le_add_one 2 m
  exact_mod_cast (show 2 ^ Nat.log 2 m ≤ 1 + d by omega)

theorem single_scale (x : ℕ → ℕ) (T i : ℕ) :
    (scale x T i : ℝ) * Real.log 2 ≤ logGap x i :=
  binary_le_log (min_le_left _ _)

theorem omitted_scale (x : ℕ → ℕ) (T : ℕ) (he : e < J) :
    (scale x T e : ℝ) * Real.log 2 ≤ residual x T J e := by
  have h : near x T e ≤ augmented x T J J - augmented x T J e := by
    simpa [augmented, he.ne] using (show near x T e ≤ T - x e from min_le_right _ _)
  apply (binary_le_log h).trans
  refine (span_cost (augmented x T J) he.le).trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => logGap_nonneg _ _)
  intro i hi
  obtain ⟨hei, hij⟩ := mem_Ioc.mp hi
  exact mem_erase.mpr ⟨hei.ne', mem_range.mpr (Nat.lt_succ_of_le hij)⟩

theorem gap_budget_prefix (b : residual x T J e ≤ B) :
    (∑ i ∈ (range J).erase e, Real.log (1 + (gap x i : ℝ))) ≤ B := by
  calc
    _ = ∑ i ∈ (range J).erase e, logGap (augmented x T J) i := by
      refine sum_congr rfl fun i hi => ?_
      rw [logGap, gap_augmented _ _ (mem_range.mp (mem_erase.mp hi).2)]
    _ ≤ residual x T J e := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => logGap_nonneg _ _)
      intro i hi
      obtain ⟨hne, hlt⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨hne, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hlt))⟩
    _ ≤ _ := b

theorem short_scales (b : residual x T J e ≤ B) :
    (∑ i ∈ range J, (scale x T i : ℝ)) ≤ 2 * B / Real.log 2 := by
  have h : ∑ i ∈ (range J).erase e, (scale x T i : ℝ) * Real.log 2 ≤ B :=
    (sum_le_sum fun i _ => single_scale x T i).trans (gap_budget_prefix b)
  rw [le_div_iff₀ (Real.log_pos (by norm_num)), sum_mul, two_mul]
  by_cases he : e < J
  · rw [← sum_erase_add _ _ (mem_range.mpr he)]
    exact add_le_add h ((omitted_scale x T he).trans b)
  · rw [erase_eq_of_notMem (show e ∉ range J by simpa using he)] at h
    have hB : 0 ≤ B := (sum_nonneg fun _ _ => logGap_nonneg _ _).trans b
    exact h.trans (le_add_of_nonneg_right hB)

end Erdos1110.LongWait

end
end LongWaitBudget

section ExtractionDirect

/-!
From a quiet two-start test and the fixed candidate pressure input to the
uniform deterministic bound for the original slot weights. Each observation
may use its own longest gap. No probability distributions on the observations
or assumptions of independence are required.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W : Finset Ω} {x : Ω → ℕ → ℕ}
variable {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ} {T J N : ℕ} {η C : ℝ}

/-- A common linear bound with one arbitrary gap, possibly terminal, removed. -/
def Budget (W : Finset Ω) (x : Ω → ℕ → ℕ) (T J N : ℕ) (C : ℝ) : Prop :=
  ∀ u ∈ W, ∃ e : ℕ, LongWait.residual (x u) T J e ≤ C * N

theorem Budget.subset {V : Finset Ω} (h : Budget W x T J N C) (hs : V ⊆ W) :
    Budget V x T J N C := fun u hu => h u (hs hu)

/-- The terminal quiet weights omitted in the compressed word are at most
one. Agreement of all occupied ranks implies equality of the slot words. -/
theorem full_partition_le [Zero Α] {sym : Ω → ℕ → Α}
    (enc : LongWait.Encoding W x c sym J T)
    (hw : ∀ u ∈ W, ∀ t < T, 0 < w u t ∧ w u t ≤ 1) :
    partition W sym w T ≤ partition W (LongWait.code x c) (rankWeight x w) J := by
  apply partition_le
  intro V hs sep
  have hsep : Separated (LongWait.code x c) 0 J V :=
    fun u hu v hv h => sep u hu v hv (enc.full (hs hu) (hs hv) h)
  refine le_trans ?_ (le_partition hs hsep _)
  refine sum_le_sum fun u hu => ?_
  change _ ≤ ∏ i ∈ range J, blocks w (cursor (LongWait.gap (x u))) u i
  rw [← Nat.Ico_zero_eq_range J, blocks_product w u (cursor_mono _) (Nat.zero_le J),
    cursor_zero, Nat.Ico_zero_eq_range]
  have hsub := range_mono (cursor_le_horizon (enc.path u (hs hu)) (le_refl J))
  exact prod_restrict hsub fun i hi =>
    ⟨(hw u (hs hu) i (mem_range.mp hi)).1.le, (hw u (hs hu) i (mem_range.mp hi)).2⟩

/-- Zero-product observations can be removed before taking logarithms. -/
noncomputable def active (W : Finset Ω) (w : Ω → ℕ → ℝ) (T : ℕ) : Finset Ω :=
  W.filter fun u => ∀ t < T, 0 < w u t

theorem active_subset (W : Finset Ω) (w : Ω → ℕ → ℝ) (T : ℕ) :
    active W w T ⊆ W := filter_subset _ _

theorem AllScales.subset [Fintype Α] {threshold : ℕ → ℕ} {V : Finset Ω}
    (h : AllScales x c w W J T η threshold) (hs : V ⊆ W) :
    AllScales x c w V J T η threshold :=
  fun M hM => (h M hM).subset hs

theorem active_bound (c : Ω → ℕ → Α)
    (hw : ∀ u ∈ W, ∀ t < T, 0 ≤ w u t ∧ w u t ≤ 1) :
    partition W c w T ≤ partition (active W w T) c w T := by
  apply partition_le
  intro V hs sep
  let U := V ∩ active W w T
  have huv : U ⊆ V := inter_subset_left
  have hua : U ⊆ active W w T := inter_subset_right
  refine le_trans ?_ (le_partition hua (sep.subset huv) w)
  apply le_of_eq
  symm
  apply sum_subset huv
  intro u hu hout
  have hbad : ¬∀ t < T, 0 < w u t :=
    fun h => hout (mem_inter.mpr ⟨hu, mem_filter.mpr ⟨hs hu, h⟩⟩)
  push Not at hbad
  obtain ⟨t, ht, hle⟩ := hbad
  exact prod_eq_zero (mem_range.mpr ht) (le_antisymm hle (hw u (hs hu) t ht).1)

end Erdos1110.Extraction

/-!
For a fixed population of occupied slots the canonical rank description
is exact. Transfer the physical pressure estimate to this description
without changing any of the bounds or introducing additional choices.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} [Zero Α] {W V : Finset Ω} {x : Ω → ℕ → ℕ}
variable {c sym : Ω → ℕ → Α} {w : Ω → ℕ → ℝ} {T J t B : ℕ} {κ G η : ℝ}
variable {threshold : ℕ → ℕ}

theorem slot_eq_flag (enc : LongWait.Encoding W x c sym J T)
    {u : Ω} (hu : u ∈ W) (ht : t < T) :
    slot x c J u t = flag sym u t := by
  by_cases h : sym u t = 0
  · have he : ¬ ∃ i < J, x u i = t :=
      fun he => (enc.support u hu t ht).mpr he h
    simp [slot, flag, he, h]
  obtain ⟨i, hi, hit⟩ := (enc.support u hu t ht).mp h
  rw [flag, ite_eq_right h]
  exact (slot_some (enc.path u hu)).mpr ⟨i, hi, hit, by rw [enc.read u hu i hi, hit]⟩

theorem SlotPressure.to_candidate (h : SlotPressure sym w W T κ G B)
    (enc : LongWait.Encoding W x c sym J T) :
    CandidatePressure x c w W J T κ G B := by
  intro V hs hne S lo frame budget size
  have he (u : Ω) (hu : u ∈ V) (t : ℕ) (ht : t < T) :
      slot x c J u t = flag sym u t := slot_eq_flag enc (hs hu) ht
  have frame' : Framed V (flag sym) S (min lo T) T := by
    constructor
    · intro t ht
      exact ⟨(min_le_left _ _).trans (frame.inside t ht).1, (frame.inside t ht).2⟩
    · intro u hu v hv t ht
      obtain ⟨_, ht'⟩ := mem_Ico.mp ht
      obtain ⟨hl, hh⟩ := lt_min_iff.mp ht'
      rw [← he u hu t hh, ← he v hv t hh]
      exact frame.past u hu v hv t (mem_Ico.mpr ⟨t.zero_le, hl⟩)
    · intro u hu j hj t ht hout
      obtain ⟨hlo, hhi⟩ := frame.inside j hj
      rw [min_eq_left (hlo.trans hhi.le)] at ht
      have ht' := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_Ico.mp ht).2) hhi
      exact (he u hu t ht').symm.trans (frame.quiet u hu j hj t ht hout)
  have est := h V hs hne S _ frame' budget size
  apply partition_le
  intro U hsub sep
  refine le_trans (le_partition hsub ?_ _) est
  intro u hu v hv same
  apply sep u hu v hv
  intro i hi
  have ht := (frame.inside _ (Packing.sortedPositions_mem (mem_Ico.mp hi).2)).2
  exact (he _ (hsub hu) _ ht).trans ((same i hi).trans (he _ (hsub hv) _ ht).symm)

variable [Fintype Α]

/-- Physical pressure bounds at the countably many rate and gap pairs
used when choosing the finitely many cutoffs. -/
def SlotScales (sym : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (W : Finset Ω)
    (T : ℕ) (η : ℝ) (threshold : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → SlotPressure sym w W T (η / ↑(M*M : ℕ))
    (Real.log (1 + ↑(M*M : ℕ)) + alphabet Α) (threshold M)

theorem SlotScales.subset (h : SlotScales sym w W T η threshold)
    (hs : V ⊆ W) : SlotScales sym w V T η threshold :=
  fun M hM => (h M hM).subset hs

theorem SlotScales.to_all (h : SlotScales sym w W T η threshold)
    (counts : ∀ u ∈ W, (LongWait.support sym T u).card = J) :
    AllScales (LongWait.positions sym T) (LongWait.symbols sym T) w W J T η threshold :=
  fun M hM => (h M hM).to_candidate (LongWait.canonical_encoding counts)

end Erdos1110.Extraction

/-!
Direct multiplicative separation suffices for the quiet tests. The
bound below uses that form of exclusion at the full slot level.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} [Zero Α] {W V : Finset Ω} {sym : Ω → ℕ → Α}
variable {T A : ℕ} {η : ℝ}

theorem direct_subset
    (quiet : TwoStart.DirectExclusion (LongWait.SlotAlternative W sym T) A)
    (hs : V ⊆ W) :
    TwoStart.DirectExclusion (LongWait.SlotAlternative V sym T) A := by
  have mono (t l s : ℕ) (h : LongWait.SlotAlternative V sym T t l s) :
      LongWait.SlotAlternative W sym T t l s := by
    obtain ⟨he, u, hu, v, hv, hrest⟩ := h
    exact ⟨he, u, hs hu, v, hs hv, hrest⟩
  exact fun t u l s ht hu => quiet t u l s (mono t l s ht) (mono u l s hu)

/-- Uniform bound for nonnegative weights at a fixed number of occupied
slots, with one gap exempted. All families use the same pressure thresholds
and the same additive constant. -/
theorem fixed_rank_direct (Α : Type*) [Fintype Α] [Zero Α]
    (hη : 0 < η) (hη' : η ≤ 1) (C : ℝ) (A : ℕ) (threshold : ℕ → ℕ) :
    ∃ K : ℝ, ∀ {Ω : Type*} (W : Finset Ω) (sym : Ω → ℕ → Α)
      (w : Ω → ℕ → ℝ) (T J N : ℕ),
      (∀ u ∈ W, ∀ t < T, 0 ≤ w u t ∧ w u t ≤ 1) →
      (∀ u ∈ W, (LongWait.support sym T u).card = J) → J ≤ N →
      Budget W (LongWait.positions sym T) T J N C →
      TwoStart.DirectExclusion (LongWait.SlotAlternative W sym T) A →
      SlotScales sym w (active W w T) T η threshold →
      partition W sym w T ≤ Real.exp (15 * η * N + K) := by
  obtain ⟨D, hD, ref⟩ := LongWait.reference_masses_direct Α hη (2*C / Real.log 2) A
  obtain ⟨K, est⟩ := deterministic_bound Α hη hη' C hD threshold
  refine ⟨K, ?_⟩
  intro Ω W sym w T J N hw count hJ budget quiet scales
  let V := active W w T
  let x := LongWait.positions sym T
  let c := LongWait.symbols sym T
  have hs : V ⊆ W := active_subset W w T
  have hw' (u : Ω) (hu : u ∈ V) (t : ℕ) (ht : t < T) :
      0 < w u t ∧ w u t ≤ 1 :=
    ⟨(mem_filter.mp hu).2 t ht, (hw u (hs hu) t ht).2⟩
  have counts : ∀ u ∈ V, (LongWait.support sym T u).card = J :=
    fun u hu => count u (hs hu)
  have enc := LongWait.canonical_encoding counts
  have hscale (u : Ω) (hu : u ∈ V) :
      (∑ i ∈ range J, (LongWait.scale (x u) T i : ℝ)) ≤ (2*C / Real.log 2) * N := by
    obtain ⟨_, he⟩ := budget u (hs hu)
    exact (LongWait.short_scales he).trans_eq (by ring)
  have quiet' : TwoStart.DirectExclusion (LongWait.Alternative V x c J) A :=
    fun t u l s ht hu => direct_subset quiet hs t u l s
      (enc.slot_alternative ht) (enc.slot_alternative hu)
  obtain ⟨q, hp, hl, hc⟩ := ref V x c T J N enc.path quiet' hJ hscale
  refine (active_bound sym hw).trans ((full_partition_le enc hw').trans
    (est V x c w q T J N ⟨enc.path, hw'⟩ hJ ?_ ⟨hp, hl, hc⟩ (scales.to_all counts)))
  intro u hu
  obtain ⟨e, he⟩ := budget u (hs hu)
  exact ⟨e, LongWait.gap_budget_prefix he⟩

end Erdos1110.Extraction

end ExtractionDirect

section MajorArcsSlotBounds

/-!
# The two fixed scheduled wings on the common physical grid

The deletion estimate at one root is unchanged by the slot assignment.
Both the schedule probability and the physical grid labels stay fixed.
-/

namespace Erdos1110.GridAlphabet.Settings

open Finset PathScore Inverse
noncomputable section

variable {p q n i j m S C : ℕ} {G : GridAlphabet p q} {H : GridAlphabet q p}
variable (μ : Settings G) (ν : Settings H) {ρ : ℝ}

/-- The representative interval avoids both endpoints by the marking threshold. -/
def interior : Prop := max (1 - μ.α) μ.α ≤ 1 - μ.τ

/-- At the centred cut the marking threshold already gives the required
distance from both endpoints. -/
theorem interior_of_centered (h : μ.α = 1/2) : μ.interior := by
  have hu : (1 : ℝ) ≤ ((p ^ (G.h + G.step) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p ^ (G.h + G.step) from Nat.pow_pos (Nat.zero_lt_of_lt G.hp))
  have hq : (1 : ℝ) ≤ ((q ^ G.w : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ q ^ G.w from Nat.pow_pos (Nat.zero_lt_of_lt G.hq))
  have hτ : μ.τ ≤ 1/2 := by
    linarith only [μ.threshold, mul_le_mul_of_nonneg_right (add_le_add hu hq) μ.τ_pos.le]
  unfold interior
  rw [h]
  exact max_le (by linarith) (by linarith)

def pays (ρ : ℝ) : Prop :=
  μ.interior ∧ 2 * ρ ≤ (G.D.card : ℝ)⁻¹ ^ 2 * (16 * μ.τ ^ 2)

theorem common_rate (h : μ.interior) (h' : ν.interior) :
    ∃ ρ : ℝ, 0 < ρ ∧ μ.pays ρ ∧ ν.pays ρ := by
  let x : ℝ := (G.D.card : ℝ)⁻¹ ^ 2 * (16 * μ.τ ^ 2)
  let y : ℝ := (H.D.card : ℝ)⁻¹ ^ 2 * (16 * ν.τ ^ 2)
  have hx : 0 < x := by
    have := μ.τ_pos
    have hcard := card_pos.mpr G.nonempty
    unfold x
    positivity
  have hy : 0 < y := by
    have := ν.τ_pos
    have hcard := card_pos.mpr H.nonempty
    unfold y
    positivity
  refine ⟨min x y / 2, half_pos (lt_min hx hy), ⟨h, ?_⟩, ⟨h', ?_⟩⟩
  · change 2 * (min x y / 2) ≤ x
    linarith only [min_le_left x y]
  · change 2 * (min x y / 2) ≤ y
    linarith only [min_le_right x y]

variable [NeZero q] [NeZero m]

def fixedWing {κ : Type} (F : G.Flip) (hc : Nat.Coprime p q) (hr : μ.pays ρ)
    (fit : G.Fits S n m) (t : ↥(tallSets n)) (d : Drift (2 * n) (gridHorizon m) C)
    (labels : κ → ZMod m × ZMod (G.B n)) :
    FixedWing κ (G.expanding n t) m (G.B n) (gridHorizon m) C G.correctionBound S μ.τ ρ where
  labels := labels
  p k := μ.path (labels k).1 (labels k).2 t
  layout k := μ.layout (labels k).1 (labels k).2 t
  drift := d
  mask k := G.maskProduct n t (angle (labels k).1 (labels k).2)
  slot k := G.slotWeight F t (angle (labels k).1 (labels k).2) d
  base := (G.expanding_B t).symm
  cop := G.coprime_end hc t
  scale := G.scale_end fit t
  growth := G.columns_expand t
  bound := G.alphabet_le t
  positive := μ.τ_pos
  marks k := μ.marks _ _ t
  supported k := μ.supported _ _ t
  weights k a _ := ⟨G.slotWeight_nonneg F t _ d a, G.slotWeight_le_one F t _ d a⟩
  saving k := by
    rw [G.slotWeight_prod]
    exact μ.maskProduct_compare F _ _ t hr.1 hr.2

variable [NeZero p]

def leftLabels (G : GridAlphabet p q) (H : GridAlphabet q p) (i j m : ℕ) [NeZero m]
    (k : G.pairedGrid H i j m) : ZMod m × ZMod (G.B i) :=
  let x := gridLabels m (G.B i) (H.B j) k
  (x.1, x.2.1)

def rightLabels (G : GridAlphabet p q) (H : GridAlphabet q p) (i j m : ℕ) [NeZero m]
    (k : G.pairedGrid H i j m) : ZMod m × ZMod (H.B j) :=
  let x := gridLabels m (G.B i) (H.B j) k
  (x.1, x.2.2)

theorem labels_joint (hc : Nat.Coprime p q) (k l : G.pairedGrid H i j m)
    (h : leftLabels G H i j m k = leftLabels G H i j m l ∧
         rightLabels G H i j m k = rightLabels G H i j m l) : k = l :=
  grid_eq_of_labels (hc.symm.pow _ _) h

variable (F : G.Flip) (L : H.Flip)
variable (s : ProfilePair i j) (d : Drift (2 * i) (gridHorizon m) C)
    (e : Drift (2 * j) (gridHorizon m) C)

def pairWeight (k : G.pairedGrid H i j m) (a : ℕ) : ℝ :=
  let x := gridLabels m (G.B i) (H.B j) k
  G.slotWeight F s.1 (angle x.1 x.2.1) d a * H.slotWeight L s.2 (angle x.1 x.2.2) e a

theorem pairWeight_Ico (k : G.pairedGrid H i j m) (a b : ℕ) :
    (∏ l ∈ Ico a b, pairWeight F L s d e k l) =
      let x := gridLabels m (G.B i) (H.B j) k
      (∏ r ∈ Ico (d.cut a) (d.cut b), F.star (G.phase i s.1 (angle x.1 x.2.1) r)) *
      (∏ r ∈ Ico (e.cut a) (e.cut b), L.star (H.phase j s.2 (angle x.1 x.2.2) r)) := by
  simp only [pairWeight, prod_mul_distrib, slotWeight_Ico]

end
end Erdos1110.GridAlphabet.Settings

/-!
# Uniform quiet and pressure estimates at a shared physical scale

The height order may depend on the schedule. Neither the quiet constant
nor the pressure thresholds are allowed to depend on this order.
-/

namespace Erdos1110.GridAlphabet

open Finset
noncomputable section

variable {p q i j m S : ℕ} {G : GridAlphabet p q} {H : GridAlphabet q p}

/-- The arithmetic comparisons required at one pair of lengths. -/
structure AtScale (G : GridAlphabet p q) (H : GridAlphabet q p) (S i j m : ℕ) : Prop where
  positive : 0 < S
  fast : 3 * q ^ G.w ≤ p ^ G.h
  fast' : 3 * p ^ H.w ≤ q ^ H.h
  fit : G.Fits S i m
  fit' : H.Fits S j m

namespace AtScale

variable [NeZero m] (g : AtScale G H S i j m) (s : ProfilePair i j)

def left : Drift (2 * i) (gridHorizon m) (G.driftBound H S) :=
  G.drift s.1 g.fast g.positive (by unfold driftBound; omega)
    (by unfold driftBound; omega) g.fit

def right : Drift (2 * j) (gridHorizon m) (G.driftBound H S) :=
  H.drift s.2 g.fast' g.positive (by unfold driftBound; omega)
    (by unfold driftBound; omega) g.fit'

theorem time_left (a : ℕ) :
    (g.left s).time a = (G.expanding i s.1).elapsed a := rfl

theorem time_right (a : ℕ) :
    (g.right s).time a = (H.expanding j s.2).elapsed a := rfl

end AtScale

namespace Settings

variable [NeZero p] [NeZero q] (μ : Settings G) (ν : Settings H)

def tags (s : ProfilePair i j) (S : ℕ) [NeZero m] (k : G.pairedGrid H i j m) :
    Inverse.GridPath.Tag G.A S × Inverse.GridPath.Tag H.A S :=
  ((μ.leftPath s k).tag S, (ν.rightPath s k).tag S)

def fibre (s : ProfilePair i j) (S : ℕ) [NeZero m]
    (l : Inverse.GridPath.Tag G.A S × Inverse.GridPath.Tag H.A S) :
    Finset (G.pairedGrid H i j m) :=
  univ.filter fun k => μ.tags ν s S k = l

theorem tags_eq [NeZero m] (s : ProfilePair i j) (S : ℕ)
    {l : Inverse.GridPath.Tag G.A S × Inverse.GridPath.Tag H.A S}
    {k k' : G.pairedGrid H i j m}
    (hk : k ∈ μ.fibre ν s S l) (hk' : k' ∈ μ.fibre ν s S l) :
    μ.tags ν s S k = μ.tags ν s S k' :=
  (mem_filter.mp hk).2.trans (mem_filter.mp hk').2.symm

def QuietBound : Prop :=
  ∀ S : ℕ, 0 < S → ∃ A N : ℕ, ∀ i j m : ℕ, ∀ [NeZero m],
    N ≤ i → N ≤ j → N < m → ∀ (g : AtScale G H S i j m) (s : ProfilePair i j) l,
    TwoStart.DirectExclusion
      (LongWait.SlotAlternative (μ.fibre ν s S l) (μ.symbols ν s (g.left s) (g.right s)) (gridHorizon m)) A

def PressureBound (F : G.Flip) (L : H.Flip) : Prop :=
  ∀ S : ℕ, 0 < S → ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ threshold : ℕ → ℕ, ∃ N : ℕ,
    ∀ i j m : ℕ, ∀ [NeZero m],
    N ≤ i → N ≤ j → N < m → ∀ (g : AtScale G H S i j m) (s : ProfilePair i j) l,
    Extraction.SlotScales (μ.symbols ν s (g.left s) (g.right s))
      (pairWeight F L s (g.left s) (g.right s))
      (Extraction.active (μ.fibre ν s S l) (pairWeight F L s (g.left s) (g.right s)) (gridHorizon m))
      (gridHorizon m) η threshold

end Settings
end
end Erdos1110.GridAlphabet

end MajorArcsSlotBounds

section LocalProfileTape

/-!
Physical slot boundaries give both inequalities on the expansion of
every contiguous block. The argument allows padding up to the horizon
and includes empty blocks and empty schedules.
-/

open Real Finset

namespace Erdos1110

noncomputable section

open TwoStart

namespace Drift

variable {n T D : ℕ} (d : Drift n T D)

/-- Two successive transitions cannot be placed in the same slot. -/
theorem cut_step (t : ℕ) : d.cut (t+1) ≤ d.cut t + 1 := by
  by_contra! h
  have hj : d.cut t + 1 < n := h.trans_le (d.cut_le _)
  have hi : d.cut t < n := by omega
  have hs := d.slot_strict (Nat.lt_succ_self _) hj
  change d.slot (d.cut t) < d.slot (d.cut t + 1) at hs
  have hs' := (d.lt_cut_iff hj).mp h
  exact (Nat.lt_irrefl _) ((d.lt_cut_iff (t:=t) hi).mpr (by omega))

theorem cut_run (t l : ℕ) : d.cut (t+l) ≤ d.cut t + l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact (d.cut_step _).trans (Nat.add_le_add_right ih _)

/-- Drift accumulated over l slots differs from l by at most D. -/
theorem time_run {t l : ℕ} (ht : t+l ≤ T) :
    |d.time (d.cut (t+l)) - d.time (d.cut t) - (l:ℝ)| ≤ D := by
  obtain ⟨ha,hb⟩ := d.cut_interval (show t ≤ T by omega)
  obtain ⟨hc,hd⟩ := d.cut_interval ht
  rw [Nat.cast_add] at hc hd
  rw [abs_le]
  constructor <;> linarith

end Drift

namespace GridWing

variable {T D i j t l : ℕ} {B : ℝ} (w : GridWing) (d : Drift w.n T D)
  (hc : ∀ i < w.n, Nat.Coprime w.Q (w.P i))

theorem posP_at (hi : i < w.n) : 0 < w.P i := by
  have h := w.posR (i+1) hi
  rw [w.step i hi] at h
  by_contra! h₀
  rw [Nat.eq_zero_of_le_zero h₀, zero_mul] at h
  exact (lt_irrefl _ h)

/-- Extend the finite profile by ones, which are never read. -/
def tape : Tape where
  P i := if i < w.n then w.P i else 1
  Q := w.Q
  cut := d.cut
  hp i := by split; exact w.posP_at ‹_›; exact Nat.one_pos
  hq := w.posQ
  hc i := by split; exact hc i ‹_›; simp
  start := d.cut_zero
  mono := d.cut_mono

@[simp] theorem tape_cut (j : ℕ) : (w.tape d hc).cut j = d.cut j := rfl
@[simp] theorem tape_Q : (w.tape d hc).Q = w.Q := rfl

theorem tape_P (hi : i < w.n) : (w.tape d hc).P i = w.P i := ite_eq_left hi

theorem tape_cols (hj : j ≤ w.n) : cols (w.tape d hc).P j = w.R j := by
  induction j with
  | zero => exact w.initial.symm
  | succ j ih => rw [cols, tape_P _ _ _ hj, ih (by omega), w.step _ hj]

theorem tape_run (t l : ℕ) : (w.tape d hc).run t l ≤ l := by
  change d.cut (t+l) - d.cut t ≤ l
  have := d.cut_run t l
  omega

theorem cols_shifted (hj : d.cut t + j ≤ w.n) :
    w.R (d.cut t + j) = cols ((w.tape d hc).shift t) j * w.R (d.cut t) := by
  induction j with
  | zero => simp [cols]
  | succ j ih =>
    have hi : d.cut t + j < w.n := by omega
    have hp : (w.tape d hc).shift t j = w.P (d.cut t+j) := w.tape_P d hc hi
    rw [← Nat.add_assoc, w.step _ hi, ih hi.le, cols, hp, Nat.mul_assoc]

/-- Elapsed times computed by the physical integer products. -/
def Timed : Prop :=
  ∀ j ≤ w.n, exp (d.time j) = (w.R j:ℝ) / (w.Q:ℝ)^j

theorem tape_mult (htime : w.Timed d) (t : ℕ) :
    (w.tape d hc).mult t = exp (d.time (d.cut t)) := by
  rw [Tape.mult, tape_cut, tape_Q, tape_cols _ _ _ (d.cut_le t), htime _ (d.cut_le t)]

theorem tape_ratio (htime : w.Timed d) (t l : ℕ) :
    exp (d.time (d.cut (t+l)) - d.time (d.cut t)) =
      (cols ((w.tape d hc).shift t) ((w.tape d hc).run t l):ℝ) /
        (w.Q:ℝ)^((w.tape d hc).run t l) := by
  let n := (w.tape d hc).run t l
  have he : d.cut t + n = d.cut (t+l) := (w.tape d hc).end_run t l
  have hr := w.posR _ (d.cut_le t)
  have hq := w.posQ
  have hn : d.cut t + n ≤ w.n := he.trans_le (d.cut_le _)
  rw [exp_sub, htime _ (d.cut_le _), htime _ (d.cut_le _), ← he,
    w.cols_shifted d hc hn, Nat.cast_mul, pow_add]
  change _ = (cols ((w.tape d hc).shift t) n:ℝ) / (w.Q:ℝ)^n
  field_simp

theorem tape_expansion (htime : w.Timed d) (hD : (D:ℝ) ≤ B) :
    (w.tape d hc).Expansion T B := by
  intro t l ht
  have hq := w.posQ
  rw [tape_Q, ← div_le_iff₀ (by positivity), ← w.tape_ratio d hc htime, exp_le_exp]
  linarith only [hD,(abs_le.mp (d.time_run ht)).2]

theorem tape_row (t l : ℕ) :
    (w.Q:ℝ) ^ (w.tape d hc).run t l ≤ exp (log w.Q * (l:ℝ)) := by
  have hq : 1 ≤ (w.Q:ℝ) := by exact_mod_cast w.posQ
  rw [mul_comm, exp_nat_mul, exp_log (by linarith)]
  exact pow_le_pow_right₀ hq (w.tape_run d hc t l)

private theorem exp_plus_one {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x+1) := by
  rw [exp_add]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1:ℝ)) (exp_pos x).le
  linarith only [h, one_le_exp_iff.mpr hx]

theorem tape_admissible (htime : w.Timed d) (hD : (D:ℝ)+1 ≤ B)
    (hQ : log (w.Q:ℝ)+1 ≤ B) : (w.tape d hc).Admissible T B where
  cap t l ht := by
    let r := (w.Q:ℝ) ^ (w.tape d hc).run t l
    have he := w.tape_expansion d hc htime le_rfl t l ht
    rw [tape_Q] at he ⊢
    calc
      _ ≤ (exp ((D:ℝ)+l) + 1) * r := by
        rw [add_mul, one_mul]
        exact add_le_add he le_rfl
      _ ≤ exp ((D:ℝ)+l+1) * exp (log w.Q * (l:ℝ)) :=
        mul_le_mul (exp_plus_one (by positivity)) (w.tape_row d hc t l)
          (by unfold r; positivity) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp, TwoStart.height]
        linarith only [hD,mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α:=ℝ) l)]
  row t l _ := by
    rw [tape_Q]
    exact (w.tape_row d hc t l).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hQ]) (Nat.cast_nonneg _)))
  drift t l ht := by
    rw [tape_Q, ← inv_div, ← w.tape_ratio d hc htime, ← exp_neg, exp_le_exp]
    linarith only [hD,(abs_le.mp (d.time_run ht)).1]

end GridWing

end

end Erdos1110

end LocalProfileTape

section LocalProfilePhysical

/-!
A multiplicative grid for a finite pair of opposed profiles. Extend the
slope after the terminal slot by a factor q² per slot. This harmless
extension provides the global grid used by the two-start comparisons.
-/

open Finset Real

namespace Erdos1110

noncomputable section

open TwoStart

namespace Drift

variable {n T D : ℕ} (d : Drift n T D)

theorem cut_late {t : ℕ} (ht : T ≤ t) : d.cut t = n :=
  (d.cut_le _).antisymm (d.cut_top.symm.trans_le (d.cut_mono ht))

/-- Account for the artificial slots beyond the common horizon. -/
theorem adjusted (t : ℕ) :
    d.time (d.cut t) + ((t-T:ℕ):ℝ) ≤ t ∧
    (t:ℝ) ≤ d.time (d.cut t) + ((t-T:ℕ):ℝ) + D := by
  rcases le_total t T with h|h
  · simpa only [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero] using d.cut_interval h
  rw [d.cut_late h,Nat.cast_sub h]
  constructor <;> linarith only [d.terminal,d.padding]

theorem increment_lower {t u : ℕ} (htu : t ≤ u) :
    ((u-t:ℕ):ℝ) ≤ d.time (d.cut u) - d.time (d.cut t) +
      ((u-T-(t-T):ℕ):ℝ) + D := by
  rw [Nat.cast_sub htu, Nat.cast_sub (Nat.sub_le_sub_right htu T)]
  linarith only [(d.adjusted t).1,(d.adjusted u).2]

end Drift

namespace GridWing

variable {p q a b T D t u : ℕ} {w : GridWing} {d : Drift w.n T D}

/-- Exponent bounds for one physical wing. -/
structure Powers (w : GridWing) (p q a b : ℕ) : Prop where
  row : w.Q = q^b
  col : ∀ i < w.n, ∃ r ≤ a, w.P i = p^r

namespace Powers

variable (h : w.Powers p q a b)

include h in
theorem product {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.n) :
    ∃ r ≤ a*(j-i), w.R j = p^r * w.R i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0,Nat.zero_le _,by simp⟩
  | succ j hij ih =>
    obtain ⟨r,hr,he⟩ := ih (by omega)
    obtain ⟨s,hs,hp⟩ := h.col j hj
    refine ⟨r+s, ?_, ?_⟩
    · rw [Nat.succ_sub hij,Nat.mul_succ]
      exact Nat.add_le_add hr hs
    rw [w.step j hj, hp, he, ← Nat.mul_assoc, Nat.mul_comm (p^s), ← pow_add]

include h in
theorem product_between (d : Drift w.n T D) (htu : t ≤ u) :
    ∃ r ≤ a*(u-t), w.R (d.cut u) = p^r * w.R (d.cut t) := by
  obtain ⟨r,hr,he⟩ := h.product (d.cut_mono htu) (d.cut_le u)
  have hcut : d.cut u - d.cut t ≤ u-t := by
    have := d.cut_run t (u-t)
    rw [Nat.add_sub_of_le htu] at this
    omega
  exact ⟨r,hr.trans (Nat.mul_le_mul_left _ hcut),he⟩

include h in
theorem segment (htime : w.Timed d) (htu : t ≤ u) :
    ∃ r ≤ a*(u-t), ∃ s ≤ b*(u-t),
      exp (d.time (d.cut u) - d.time (d.cut t)) = (p:ℝ)^r / (q:ℝ)^s := by
  obtain ⟨r,hr,he⟩ := h.product_between d htu
  let k := d.cut u - d.cut t
  have hk : k ≤ u-t := by
    have := d.cut_run t (u-t)
    rw [Nat.add_sub_of_le htu] at this
    unfold k
    omega
  refine ⟨r,hr,b*k,Nat.mul_le_mul_left _ hk,?_⟩
  have hcut : d.cut u = d.cut t + k := (Nat.add_sub_of_le (d.cut_mono htu)).symm
  have hq := w.posQ
  have hv := w.posR _ (d.cut_le t)
  have hpow : (q:ℝ)^(b*k) = (w.Q:ℝ)^k := by rw [h.row,Nat.cast_pow,pow_mul]
  rw [exp_sub,htime _ (d.cut_le _),htime _ (d.cut_le _),he,Nat.cast_mul,Nat.cast_pow,
    hpow,hcut,pow_add]
  field_simp

include h in
theorem coprime (hpq : Nat.Coprime p q) (i : ℕ) (hi : i < w.n) :
    Nat.Coprime w.Q (w.P i) := by
  obtain ⟨r,_,hr⟩ := h.col i hi
  rw [h.row,hr]
  exact hpq.symm.pow _ _

end Powers

end GridWing

/-- One real constant for expansion, base slopes and the two-start grid. -/
def slotSize (A₁ A₂ Q₁ Q₂ D a b c e : ℕ) : ℝ :=
  (A₁:ℝ) + A₂ + Q₁ + Q₂ + D + 2*((a:ℝ) + b + c + e + 3) + 3

theorem slotSize_one {A₁ A₂ Q₁ Q₂ D a b c e : ℕ} :
    1 ≤ slotSize A₁ A₂ Q₁ Q₂ D a b c e := by
  unfold slotSize
  have h : (0:ℝ) ≤ (A₁:ℝ) + A₂ + Q₁ + Q₂ + D + 2*((a:ℝ)+b+c+e+3) := by positivity
  linarith

section Bounds

variable {A₁ A₂ Q₁ Q₂ D a b c e : ℕ}

theorem slotSize_bounds :
    let B := slotSize A₁ A₂ Q₁ Q₂ D a b c e
    (D:ℝ)+1 ≤ B ∧ log Q₁+1 ≤ B ∧ log Q₂+1 ≤ B ∧
    (A₁:ℝ)+A₂+D+1 ≤ B ∧ 2*((a:ℝ)+b+c+e+3)+1 ≤ B ∧ 2 ≤ B := by
  dsimp [slotSize]
  have h := log_le_self (Nat.cast_nonneg (α:=ℝ) Q₁)
  have h' := log_le_self (Nat.cast_nonneg (α:=ℝ) Q₂)
  have h₁ : 0 ≤ (A₁:ℝ) := Nat.cast_nonneg _
  have h₂ : 0 ≤ (A₂:ℝ) := Nat.cast_nonneg _
  have h₃ : 0 ≤ (Q₁:ℝ) := Nat.cast_nonneg _
  have h₄ : 0 ≤ (Q₂:ℝ) := Nat.cast_nonneg _
  have h₅ : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  have h₆ : 0 ≤ (a:ℝ)+b+c+e := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem log_two_lower : 1 ≤ 2 * log 2 := by
  linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

private theorem height_cap {j k r : ℕ} {B : ℝ}
    (h : j+k ≤ (a+b+c+e+2)*r)
    (hB : 2*((a:ℝ)+b+c+e+3)+1 ≤ B) :
    log (2+(j:ℝ)+k) ≤ B * log (2+(r:ℝ)) := by
  let z := (a:ℝ)+b+c+e+3
  have hz : 3 ≤ z := by
    unfold z
    exact le_add_of_nonneg_left (by positivity)
  have hh : (j:ℝ)+k ≤ ((a:ℝ)+b+c+e+2)*r := by exact_mod_cast h
  have ht : 2+(j:ℝ)+k ≤ z*(2+(r:ℝ)) := by
    unfold z at hz ⊢
    linarith only [hz,hh,Nat.cast_nonneg (α:=ℝ) r]
  have hr := log_le_log (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ 2+r by simp)
  have hs : 1 ≤ 2 * log (2+(r:ℝ)) := by linarith only [hr,log_two_lower]
  calc
    _ ≤ log (z*(2+(r:ℝ))) := log_le_log (by positivity) ht
    _ ≤ (2*z+1) * log (2+(r:ℝ)) := by
      rw [log_mul (by linarith only [hz]) (by positivity)]
      have hz₀ : 0 ≤ z := by linarith only [hz]
      linarith only [log_le_self hz₀,mul_le_mul_of_nonneg_left hs hz₀]
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by linarith only [hs])

end Bounds

section Slope

variable {n n' T D q t u : ℕ}

def jointSlope (A A' q : ℕ) (d : Drift n T D) (d' : Drift n' T D) (t : ℕ) : ℝ :=
  ((A':ℝ)/A) * exp (d'.time (d'.cut t) - d.time (d.cut t)) * (q:ℝ)^(2*(t-T))

theorem jointSlope_inside (A A' q : ℕ) (d : Drift n T D) (d' : Drift n' T D)
    (ht : t ≤ T) :
    jointSlope A A' q d d' t =
      ((A':ℝ)/A) * exp (d'.time (d'.cut t) - d.time (d.cut t)) := by
  rw [jointSlope, Nat.sub_eq_zero_of_le ht, Nat.mul_zero, pow_zero, mul_one]

theorem jointSlope_initial (A A' q : ℕ) (d : Drift n T D) (d' : Drift n' T D) :
    jointSlope A A' q d d' 0 = (A':ℝ) / A := by
  rw [jointSlope_inside _ _ _ _ _ (Nat.zero_le T), d.cut_zero, d'.cut_zero,
    d.initial, d'.initial, sub_zero, exp_zero, mul_one]

theorem jointSlope_bounds {A A' : ℕ} (q : ℕ) (d : Drift n T D) (d' : Drift n' T D)
    {B : ℝ} (hA : 0 < A) (hA' : 0 < A') (hB : (A:ℝ)+A'+D+1 ≤ B) (ht : t ≤ T) :
    exp (-B) ≤ jointSlope A A' q d d' t ∧
      1 + jointSlope A A' q d d' t ≤ exp B := by
  obtain ⟨h₁,h₂⟩ := d.cut_interval ht
  obtain ⟨h₃,h₄⟩ := d'.cut_interval ht
  have h₅ := log_nonneg (show (1:ℝ) ≤ A by exact_mod_cast hA)
  have h₆ := log_nonneg (show (1:ℝ) ≤ A' by exact_mod_cast hA')
  have h₇ := log_le_self (Nat.cast_nonneg (α:=ℝ) A)
  have h₈ := log_le_self (Nat.cast_nonneg (α:=ℝ) A')
  have he : (A':ℝ) / A = exp (log A' - log A) := by
    rw [exp_sub, exp_log (by positivity), exp_log (by positivity)]
  rw [jointSlope_inside _ _ _ _ _ ht, he, ← exp_add]
  constructor
  · rw [exp_le_exp]
    linarith
  · let X := (A:ℝ)+A'+D
    have hx : 0 ≤ X := by unfold X; positivity
    calc
      _ ≤ 1 + exp X := add_le_add le_rfl (exp_le_exp.mpr (by unfold X; linarith))
      _ ≤ exp (X+1) := by
        rw [exp_add X 1]
        linarith only [one_le_exp_iff.mpr hx,
          mul_le_mul_of_nonneg_left (add_one_le_exp (1:ℝ)) (exp_pos X).le]
      _ ≤ _ := exp_le_exp.mpr hB

private theorem slope_move {p r s i j : ℕ} (A A' : ℕ) (hA : 0 < A)
    (d : Drift n T D) (d' : Drift n' T D) (hp : 0 < p) (hq : 0 < q)
    (htu : t ≤ u)
    (h : exp (d.time (d.cut u) - d.time (d.cut t)) = (p:ℝ)^i / (q:ℝ)^j)
    (h' : exp (d'.time (d'.cut u) - d'.time (d'.cut t)) = (q:ℝ)^r / (p:ℝ)^s) :
    jointSlope A A' q d d' u =
      (q:ℝ)^(r+j+2*(u-T-(t-T))) / (p:ℝ)^(s+i) * jointSlope A A' q d d' t := by
  have he : d'.time (d'.cut u) - d.time (d.cut u) =
      (d'.time (d'.cut t) - d.time (d.cut t)) +
      (d'.time (d'.cut u) - d'.time (d'.cut t)) -
      (d.time (d.cut u) - d.time (d.cut t)) := by ring
  have hh : 2*(u-T) = 2*(t-T) + 2*(u-T-(t-T)) := by omega
  rw [jointSlope, jointSlope, he, exp_sub, exp_add, h, h', hh, pow_add, pow_add,
    pow_add, pow_add]
  field_simp

private theorem slope_large {p r s : ℕ} {B : ℝ} (d' : Drift n' T D)
    (hp : 1 < p) (hq : 1 < q) (hB : 2 ≤ B) (htu : t ≤ u) (hD : 2*D ≤ u-t)
    (h' : exp (d'.time (d'.cut u) - d'.time (d'.cut t)) = (q:ℝ)^r / (p:ℝ)^s)
    (j : ℕ) :
    ((u-t:ℕ):ℝ) ≤ B * log ((q:ℝ)^(r+j+2*(u-T-(t-T)))) := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.le
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₁ : 1 ≤ (q:ℝ) := by linarith
  have hbase : 1 ≤ 2 * log q :=
    log_two_lower.trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) hq')
      (by norm_num))
  have hmove : d'.time (d'.cut u) - d'.time (d'.cut t) ≤ (r:ℝ)*log q := by
    rw [← log_pow, ← exp_le_exp, exp_log (by positivity), h']
    exact div_le_self (by positivity) (one_le_pow₀ hp')
  have htime := d'.increment_lower htu
  have hD' : (2:ℝ)*D ≤ ((u-t:ℕ):ℝ) := by exact_mod_cast hD
  rw [log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hq₁)))
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [htime,hD',hmove,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (log_nonneg hq₁),
    mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α:=ℝ) (u-T-(t-T)))]

end Slope

theorem jointSlope_grid {p q D T a b c e : ℕ} {w v : GridWing}
    {d : Drift w.n T D} {d' : Drift v.n T D}
    (hp : 1 < p) (hq : 1 < q)
    (hL : w.Powers p q a b) (hR : v.Powers q p c e)
    (hd : w.Timed d) (hd' : v.Timed d') :
    Grid q p (slotSize w.A v.A w.Q v.Q D a b c e) (2*D)
      (jointSlope w.A v.A q d d') := by
  intro t u htu hD
  obtain ⟨i,hi,j,hj,h⟩ := hL.segment hd htu.le
  obtain ⟨r,hr,s,hs,h'⟩ := hR.segment hd' htu.le
  obtain ⟨_,_,_,_,h₁,h₂⟩ := slotSize_bounds
    (A₁:=w.A) (A₂:=v.A) (Q₁:=w.Q) (Q₂:=v.Q) (D:=D) (a:=a) (b:=b) (c:=c) (e:=e)
  refine ⟨r+j+2*(u-T-(t-T)),s+i,
    slope_move w.A v.A w.posA d d' (by omega) (by omega) htu.le h h',
    slope_large d' hp hq h₂ htu.le hD h' j, height_cap ?_ h₁⟩
  simp only [Nat.add_mul]
  omega

end

end Erdos1110

/-!
The concrete two-start model on a single pair of tag fibres.
Both slots have the same time coordinate on the physical Fourier grid.
-/

open Finset Real

namespace Erdos1110

noncomputable section

open TwoStart Inverse

variable {Ω : Type*} {w v : GridWing} {p q a b c e m B B' T D F G S S' : ℕ}
  [NeZero m] [NeZero B] [NeZero B']

namespace Drift

theorem in_single_slot {n : ℕ} (d : Drift n T D) {t i : ℕ} :
    i ∈ Ico (d.cut t) (d.cut (t+1)) ↔ i < n ∧ d.slot i = t := by
  rw [mem_Ico]
  by_cases hi : i < n
  · have h := d.lt_cut_iff (t:=t) hi
    have h' := d.lt_cut_iff (t:=t+1) hi
    omega
  have h := d.cut_le (t+1)
  omega

end Drift

namespace Inverse.GridPath

variable {x x' : ZMod m × ZMod B} (P : GridPath w m B x) (P' : GridPath w m B x')
  (d : Drift w.n T D) (hF : ∀ i < w.n, w.P i + w.Q ≤ F)
  (hc : ∀ i < w.n, Nat.Coprime w.Q (w.P i))

/-- Centred grid observations already satisfy the two-start recurrence. -/
def asTrace (hz : ∀ i ≤ w.n, -1 ≤ 2*P.z i ∧ 2*P.z i < 1) :
    (w.tape d hc).Path T where
  z := P.z
  b := P.corr
  cent i hi := hz i (hi.trans (d.cut_le _))
  step i hi := by
    have hi' : i < w.n := hi.trans_le (d.cut_le _)
    rw [w.tape_P d hc hi', GridWing.tape_Q]
    exact P.step i hi'

omit [NeZero m] [NeZero B] in
theorem digit_same
    (hz : ∀ i ≤ w.n, -1 ≤ 2*P.z i ∧ 2*P.z i < 1)
    (hz' : ∀ i ≤ w.n, -1 ≤ 2*P'.z i ∧ 2*P'.z i < 1) (t : ℕ) :
    P.digit d hF t = P'.digit d hF t ↔
      (w.tape d hc).Same (P.asTrace d hc hz) (P'.asTrace d hc hz') t (t+1) := by
  constructor
  · intro h i hi
    obtain ⟨hi, he⟩ := d.in_single_slot.mp hi
    change P.corr i = P'.corr i
    rw [← P.digit_at d hF hi, ← P'.digit_at d hF hi, he, h]
  · intro h
    unfold digit
    split
    · rename_i hi
      apply SlotLetter.ext
      exact h _ (d.in_single_slot.mpr hi)
    · exact rfl

omit [NeZero m] [NeZero B] in
theorem digit_quiet
    (hz : ∀ i ≤ w.n, -1 ≤ 2*P.z i ∧ 2*P.z i < 1) (t : ℕ) :
    P.digit d hF t = 0 ↔ (w.tape d hc).ZeroAt (P.asTrace d hc hz) t := by
  constructor
  · intro h i hi
    obtain ⟨hi, he⟩ := d.in_single_slot.mp hi
    change P.corr i = 0
    rw [← P.digit_at d hF hi, he, h, SlotLetter.val_zero]
  · intro h
    unfold digit
    split
    · rename_i hi
      apply SlotLetter.ext
      exact h _ (d.in_single_slot.mpr hi)
    · exact rfl

/-- Fixing the wrap tag removes every initial integer ambiguity. -/
theorem tag_delta (h : P.tag S = P'.tag S) :
    P.z 0 - P'.z 0 = (w.A:ℝ)*((x.1.val:ℝ) - x'.1.val) / m := by
  have hh := congrArg Prod.fst h
  have h₁ := P.wrap_exists.choose_spec
  have h₂ := P'.wrap_exists.choose_spec
  rw [show P.wrap_exists.choose = P'.wrap_exists.choose from hh] at h₁
  rw [eq_div_iff (by exact_mod_cast (NeZero.ne m) : (m:ℝ) ≠ 0)]
  linarith only [h₁,h₂]

end Inverse.GridPath

namespace GridWing.Powers

omit [NeZero m] [NeZero B] [NeZero B'] in
theorem tape_budget {A : ℕ} (h : w.Powers p q a b)
    (d : Drift w.n T D) (hc : ∀ i < w.n, Nat.Coprime w.Q (w.P i))
    (hF : ∀ i < w.n, w.P i + w.Q ≤ F) (ha : a ≤ A) (hA : F ≤ A) :
    (w.tape d hc).Budget T p A 1 where
  steps t _ := d.cut_step t
  power j hj := by
    have hj' : j < w.n := hj.trans_le (d.cut_le _)
    obtain ⟨k,hk,he⟩ := h.col j hj'
    exact ⟨k,hk.trans ha,(w.tape_P d hc hj').trans he⟩
  bound j hj := by
    have hj' : j < w.n := hj.trans_le (d.cut_le _)
    rw [w.tape_P d hc hj', GridWing.tape_Q]
    exact (hF _ hj').trans hA

end GridWing.Powers

theorem slotModel_grid (W : Finset Ω)
    (x : Ω → ZMod m × ZMod B) (y : Ω → ZMod m × ZMod B')
    (P : ∀ k, GridPath w m B (x k)) (Q : ∀ k, GridPath v m B' (y k))
    (d : Drift w.n T D) (d' : Drift v.n T D)
    (hF : ∀ i < w.n, w.P i + w.Q ≤ F) (hG : ∀ i < v.n, v.P i + v.Q ≤ G)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hL : w.Powers p q a b) (hR : v.Powers q p c e)
    (hd : w.Timed d) (hd' : v.Timed d')
    (hz : ∀ k, ∀ j ≤ w.n, -1 ≤ 2*(P k).z j ∧ 2*(P k).z j < 1)
    (hz' : ∀ k, ∀ j ≤ v.n, -1 ≤ 2*(Q k).z j ∧ 2*(Q k).z j < 1)
    (hxy : ∀ k, (x k).1 = (y k).1)
    (htag : ∀ k ∈ W, ∀ l ∈ W,
      ((P k).tag S,(Q k).tag S') = ((P l).tag S,(Q l).tag S')) :
    ∃ slope : ℕ → ℝ,
    ∃ M : SlotModel W (fun k => (P k).pairWord (Q k) d d' hF hG) T
        (slotSize w.A v.A w.Q v.Q D a b c e) slope,
      Grid q p (slotSize w.A v.A w.Q v.Q D a b c e) (2*D) slope ∧
      M.L.Budget T p (a+c+F+G) 1 ∧ M.R.Budget T q (a+c+F+G) 1 ∧
      M.L.Expansion T (slotSize w.A v.A w.Q v.Q D a b c e) ∧
      M.R.Expansion T (slotSize w.A v.A w.Q v.Q D a b c e) ∧
      M.L.Q = q^b ∧ M.R.Q = p^e ∧
      M.L.cut = d.cut ∧ M.R.cut = d'.cut ∧
      (∀ k j, j ≤ w.n → (M.left k).z j = (P k).z j) ∧
      (∀ k j, j ≤ v.n → (M.right k).z j = (Q k).z j) ∧
      (∀ j < w.n, M.L.P j = w.P j) ∧ (∀ j < v.n, M.R.P j = v.P j) := by
  let H := slotSize w.A v.A w.Q v.Q D a b c e
  obtain ⟨hD,h₁,h₂,hA,_,_⟩ := slotSize_bounds
    (A₁:=w.A) (A₂:=v.A) (Q₁:=w.Q) (Q₂:=v.Q) (D:=D) (a:=a) (b:=b) (c:=c) (e:=e)
  have hC : (D:ℝ) ≤ H := by unfold H; linarith only [hD]
  let hc₁ := hL.coprime hc
  let hc₂ := hR.coprime hc.symm
  let M : SlotModel W (fun k => (P k).pairWord (Q k) d d' hF hG) T H
      (jointSlope w.A v.A q d d') := {
    L := w.tape d hc₁
    R := v.tape d' hc₂
    left := fun k => (P k).asTrace d hc₁ (hz k)
    right := fun k => (Q k).asTrace d' hc₂ (hz' k)
    left_ok := w.tape_admissible d hc₁ hd hD h₁
    right_ok := v.tape_admissible d' hc₂ hd' hD h₂
    hB := slotSize_one
    bounded := fun _ ht => jointSlope_bounds q d d' w.posA v.posA hA ht
    base := by
      intro k hk l hl
      have hh := htag k hk l hl
      have h₁ := (P k).tag_delta (P l) (S:=S) (congrArg Prod.fst hh)
      have h₂ := (Q k).tag_delta (Q l) (S:=S') (congrArg Prod.snd hh)
      change (Q k).z 0 - (Q l).z 0 =
        jointSlope w.A v.A q d d' 0 * ((P k).z 0 - (P l).z 0)
      rw [h₁,h₂,hxy k,hxy l,jointSlope_initial]
      have hpos := w.posA
      have hm := NeZero.pos m
      field_simp
    transported := by
      intro t ht
      rw [w.tape_mult d hc₁ hd, v.tape_mult d' hc₂ hd',
        jointSlope_initial, jointSlope_inside _ _ _ _ _ ht, exp_sub]
      have hpos := w.posA
      field_simp
    reports := by
      intro k _ l _ t _
      rw [GridPath.pairWord, GridPath.pairWord, Prod.mk.injEq]
      exact and_congr
        ((P k).digit_same (P l) d hF hc₁ (hz k) (hz l) t)
        ((Q k).digit_same (Q l) d' hG hc₂ (hz' k) (hz' l) t)
    quiet := by
      intro k _ t _
      change ((P k).digit d hF t, (Q k).digit d' hG t) = (0,0) ↔ _
      rw [Prod.mk.injEq]
      exact and_congr ((P k).digit_quiet d hF hc₁ (hz k) t)
        ((Q k).digit_quiet d' hG hc₂ (hz' k) t)
  }
  exact ⟨_,M,jointSlope_grid hp hq hL hR hd hd',
    hL.tape_budget d hc₁ hF (by omega) (by omega),
    hR.tape_budget d' hc₂ hG (by omega) (by omega),
    w.tape_expansion d hc₁ hd hC, v.tape_expansion d' hc₂ hd' hC,
    hL.row,hR.row,rfl,rfl,(fun _ _ _ => rfl),(fun _ _ _ => rfl),
    (fun _ hi => w.tape_P d hc₁ hi),(fun _ hi => v.tape_P d' hc₂ hi)⟩

end

end Erdos1110

end LocalProfilePhysical

section CentresSlotModel

/-!
# From the scheduled menus to the common slot model

On a fixed tag fibre the two initial representatives have a common affine
relation. The slot construction carries that relation to all later cuts.
We retain the cut and state identities for use in the mask estimates.
-/

namespace Erdos1110.GridAlphabet

open Inverse TwoStart Finset
noncomputable section

variable {p q i j m S : ℕ} {G : GridAlphabet p q} {H : GridAlphabet q p}

def slotBound (G : GridAlphabet p q) (H : GridAlphabet q p) (S : ℕ) : ℝ :=
  slotSize G.A H.A (q ^ G.w) (p ^ H.w) (G.driftBound H S)
    (G.h+G.step) G.w (H.h+H.step) H.w

theorem slotBound_one (G : GridAlphabet p q) (H : GridAlphabet q p) (S : ℕ) :
    1 ≤ G.slotBound H S := slotSize_one

def slotBudget (G : GridAlphabet p q) (H : GridAlphabet q p) : ℕ :=
  (G.h+G.step) + (H.h+H.step) + G.correctionBound + H.correctionBound

theorem expanding_powers (G : GridAlphabet p q) (i : ℕ) (t : Finset ℕ) :
    (G.expanding i t).Powers p q (G.h+G.step) G.w :=
  ⟨rfl, fun k _ => ⟨G.height t k, G.large_height t k, rfl⟩⟩

namespace Settings

variable (μ : Settings G) (ν : Settings H)

theorem state_centered (hα : μ.α = 1/2) (a : ZMod m) (b : ZMod (G.B i))
    (t : Finset ℕ) (k : ℕ) :
    -1 ≤ 2 * μ.state a b t k ∧ 2 * μ.state a b t k < 1 := by
  have h : μ.α - 1 ≤ μ.state a b t k ∧ μ.state a b t k < μ.α := rep_range
  constructor <;> linarith only [h.1, h.2, hα]

variable [NeZero p] [NeZero q] [NeZero m]

/-- The two tapes carry the physical corrections and the original trace
states at exactly the menu boundaries. -/
structure PhysicalModel (g : AtScale G H S i j m) (s : ProfilePair i j)
    (l : GridPath.Tag G.A S × GridPath.Tag H.A S) where
  slope : ℕ → ℝ
  model : SlotModel (μ.fibre ν s S l) (μ.symbols ν s (g.left s) (g.right s))
    (gridHorizon m) (G.slotBound H S) slope
  grid : Grid q p (G.slotBound H S) (2*G.driftBound H S) slope
  left_budget : model.L.Budget (gridHorizon m) p (G.slotBudget H) 1
  right_budget : model.R.Budget (gridHorizon m) q (G.slotBudget H) 1
  left_expansion : model.L.Expansion (gridHorizon m) (G.slotBound H S)
  right_expansion : model.R.Expansion (gridHorizon m) (G.slotBound H S)
  left_base : model.L.Q = q ^ G.w
  right_base : model.R.Q = p ^ H.w
  left_cut : model.L.cut = (g.left s).cut
  right_cut : model.R.cut = (g.right s).cut
  left_z : ∀ k r, r ≤ 2*i → (model.left k).z r = (μ.leftPath s k).z r
  right_z : ∀ k r, r ≤ 2*j → (model.right k).z r = (ν.rightPath s k).z r
  left_column : ∀ r < 2*i, model.L.P r = (G.expanding i s.1).P r
  right_column : ∀ r < 2*j, model.R.P r = (H.expanding j s.2).P r

theorem slotModel_physical (hc : Nat.Coprime p q) (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (g : AtScale G H S i j m) (s : ProfilePair i j)
    (l : GridPath.Tag G.A S × GridPath.Tag H.A S) :
    Nonempty (μ.PhysicalModel ν g s l) := by
  obtain ⟨slope, M, hg, hb, hb', hu, hu', hq, hq', ht, ht', hz, hz', hP, hP'⟩ :=
    Erdos1110.slotModel_grid (w := G.expanding i s.1) (v := H.expanding j s.2)
      (S := S) (S' := S) (μ.fibre ν s S l)
      (leftLabels G H i j m) (rightLabels G H i j m)
      (μ.leftPath s) (ν.rightPath s) (g.left s) (g.right s)
      (G.alphabet_le s.1) (H.alphabet_le s.2) G.hp G.hq hc
      (G.expanding_powers i s.1) (H.expanding_powers j s.2)
      (fun _ hr => GridWing.exp_elapsed (w := G.expanding i s.1) hr)
      (fun _ hr => GridWing.exp_elapsed (w := H.expanding j s.2) hr)
      (fun k r _ => μ.state_centered hα (leftLabels G H i j m k).1
        (leftLabels G H i j m k).2 s.1 r)
      (fun k r _ => ν.state_centered hα' (rightLabels G H i j m k).1
        (rightLabels G H i j m k).2 s.2 r)
      (fun _ => rfl) (fun _ hk _ hk' => μ.tags_eq ν s S hk hk')
  exact ⟨⟨slope, M, hg, hb, hb', hu, hu', hq, hq', ht, ht', hz, hz', hP, hP'⟩⟩

theorem slotModel_grid (hc : Nat.Coprime p q) (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (g : AtScale G H S i j m) (s : ProfilePair i j)
    (l : GridPath.Tag G.A S × GridPath.Tag H.A S) :
    ∃ slope : ℕ → ℝ,
      Nonempty (SlotModel (μ.fibre ν s S l) (μ.symbols ν s (g.left s) (g.right s))
        (gridHorizon m) (G.slotBound H S) slope) ∧
      Grid q p (G.slotBound H S) (2*G.driftBound H S) slope := by
  obtain ⟨M⟩ := μ.slotModel_physical ν hc hα hα' g s l
  exact ⟨M.slope, ⟨M.model⟩, M.grid⟩

end Settings
end
end Erdos1110.GridAlphabet

end CentresSlotModel

section LongWaitMerge

/-!
A convenient version of the logarithmic budget for a union of time lists.
Subtract the log of the whole horizon instead of the log of the largest
gap. The resulting cost increases under insertion and is subadditive
under union. The two versions differ by at most log(1 + number of slots).
-/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait

variable {S U : Finset ℕ} {t u v T : ℕ}

def lg (d : ℕ) : ℝ := Real.log (1 + (d : ℝ))

@[simp] theorem lg_zero : lg 0 = 0 := by simp [lg]

theorem lg_mono {d e : ℕ} (h : d ≤ e) : lg d ≤ lg e :=
  Real.log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h))

theorem lg_le (n : ℕ) : lg n ≤ n := by
  unfold lg
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (n : ℝ))
  linarith

/-- Increment obtained by splitting a gap. -/
def splitFee (d e : ℕ) : ℝ := lg d + lg e - lg (d+e)

theorem splitFee_mono {d d' : ℕ} (hd : d ≤ d') (e : ℕ) :
    splitFee d e ≤ splitFee d' e := by
  have h : lg d + lg (d'+e) ≤ lg d' + lg (d+e) := by
    unfold lg
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd)
      (Nat.cast_nonneg (α := ℝ) e)]
  unfold splitFee
  linarith

theorem splitFee_nonneg (d e : ℕ) : 0 ≤ splitFee d e := by
  simpa [splitFee] using splitFee_mono (Nat.zero_le d) e

theorem splitFee_le (d e : ℕ) : splitFee d e ≤ lg e := by
  unfold splitFee
  linarith [lg_mono (Nat.le_add_right d e)]

/-- One plus the preceding position, zero if there is none. -/
def anchor (S : Finset ℕ) (t : ℕ) : ℕ :=
  (S.filter (· < t)).sup (fun i => i+1)

theorem anchor_le (S : Finset ℕ) (t : ℕ) : anchor S t ≤ t :=
  Finset.sup_le fun _ h => (mem_filter.mp h).2

theorem le_anchor (hu : u ∈ S) (hut : u < t) : u+1 ≤ anchor S t :=
  Finset.le_sup (f := fun i => i+1) (mem_filter.mpr ⟨hu, hut⟩)

theorem anchor_subset (h : S ⊆ U) (t : ℕ) : anchor S t ≤ anchor U t :=
  Finset.sup_mono (filter_subset_filter _ h)

theorem anchor_insert (S : Finset ℕ) (a t : ℕ) :
    anchor (insert a S) t = if a < t then max (a+1) (anchor S t) else anchor S t := by
  unfold anchor
  by_cases h : a < t
  · simp [filter_insert, h, sup_insert]
  · simp [filter_insert, h]

def term (T : ℕ) (S : Finset ℕ) (t : ℕ) : ℝ :=
  splitFee (t+1-anchor S t) (T-t)

/-- The total excess over the fee of one uncut horizon. -/
def mergedCost (T : ℕ) (S : Finset ℕ) : ℝ := ∑ t ∈ S, term T S t

theorem term_nonneg (T : ℕ) (S : Finset ℕ) (t : ℕ) : 0 ≤ term T S t :=
  splitFee_nonneg _ _

theorem term_anti (h : S ⊆ U) (t T : ℕ) : term T U t ≤ term T S t :=
  splitFee_mono (Nat.sub_le_sub_left (anchor_subset h t) _) _

theorem mergedCost_union (T : ℕ) (S U : Finset ℕ) :
    mergedCost T (S ∪ U) ≤ mergedCost T S + mergedCost T U := by
  have h : (∑ t ∈ S ∪ U, term T (S ∪ U) t) + (∑ t ∈ S ∩ U, term T (S ∪ U) t)
      = (∑ t ∈ S, term T (S ∪ U) t) + (∑ t ∈ U, term T (S ∪ U) t) := sum_union_inter
  have h0 := sum_nonneg (s := S ∩ U) (fun i _ => term_nonneg T (S ∪ U) i)
  have hS := sum_le_sum (s := S) fun i _ => term_anti (show S ⊆ S ∪ U from subset_union_left) i T
  have hU := sum_le_sum (s := U) fun i _ => term_anti (show U ⊆ S ∪ U from subset_union_right) i T
  unfold mergedCost
  exact (le_add_of_nonneg_right h0).trans (h.le.trans (add_le_add hS hU))

theorem term_insert_right (S : Finset ℕ) (T : ℕ) (htu : t ≤ u) :
    term T (insert u S) t = term T S t := by
  simp only [term, anchor_insert, ite_eq_right htu.not_gt]

private theorem unchanged (hu : u ∈ S) (htu : t < u)
    (hnext : ∀ j ∈ S, t < j → u ≤ j) (T : ℕ) {v : ℕ} (hv : v ∈ S.erase u) :
    term T (insert t S) v = term T S v := by
  obtain ⟨ne, mem⟩ := mem_erase.mp hv
  by_cases htv : t < v
  · have huv := lt_of_le_of_ne (hnext v mem htv) ne.symm
    have ha := le_anchor hu huv
    rw [term, anchor_insert, ite_eq_left htv, max_eq_right (by omega), term]
  · exact term_insert_right S T (le_of_not_gt htv)

private theorem split_next (ht : t ∉ S) (htu : t < u)
    (hnext : ∀ j ∈ S, t < j → u ≤ j) (huT : u ≤ T) :
    term T S u ≤ term T (insert t S) t + term T (insert t S) u := by
  have hsame : anchor S u = anchor S t := by
    unfold anchor
    congr 1
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj, hju⟩
      have hne : j ≠ t := ne_of_mem_of_not_mem hj ht
      have := hnext j hj
      exact ⟨hj, by omega⟩
    · exact fun h => ⟨h.1, h.2.trans htu⟩
  have ha := anchor_le S t
  rw [term_insert_right S T le_rfl]
  simp only [term, anchor_insert, ite_eq_left htu, hsame, max_eq_left (show anchor S t ≤ t+1 by omega)]
  have he : u + 1 - anchor S t = t + 1 - anchor S t + (u + 1 - (t + 1)) := by omega
  have hgap := splitFee_nonneg (t+1-anchor S t) (u+1-(t+1))
  unfold splitFee at *
  rw [← he] at hgap
  rw [show u + 1 - anchor S t + (T - u) = t + 1 - anchor S t + (T - t) by omega,
      show u + 1 - (t+1) + (T - u) = T - t by omega]
  linarith

theorem mergedCost_insert (bounded : ∀ u ∈ S, u ≤ T) (t : ℕ) :
    mergedCost T S ≤ mergedCost T (insert t S) := by
  by_cases ht : t ∈ S
  · rw [insert_eq_of_mem ht]
  unfold mergedCost
  rw [sum_insert ht]
  by_cases right : ∃ u ∈ S, t < u
  · let R := S.filter (fun i => t < i)
    have hr : R.Nonempty := by
      obtain ⟨u, hu, htu⟩ := right
      exact ⟨u, mem_filter.mpr ⟨hu, htu⟩⟩
    let u := R.min' hr
    have hu : u ∈ R := R.min'_mem hr
    obtain ⟨huS, htu⟩ := mem_filter.mp hu
    have hnext (j : ℕ) (hj : j ∈ S) (htj : t < j) : u ≤ j :=
      R.min'_le j (mem_filter.mpr ⟨hj,htj⟩)
    have eq := sum_congr (rfl : S.erase u = S.erase u)
      (fun _ h => unchanged huS htu hnext T h)
    rw [← sum_erase_add S (term T S) huS, ← sum_erase_add S (term T (insert t S)) huS, eq]
    have h := split_next ht htu hnext (bounded u huS)
    linarith
  · push Not at right
    have eq := sum_congr (rfl : S = S) (fun i h => term_insert_right S T (right i h))
    rw [eq]
    exact le_add_of_nonneg_left (term_nonneg T (insert t S) t)

theorem mergedCost_mono (h : S ⊆ U) (bounded : ∀ t ∈ U, t ≤ T) :
    mergedCost T S ≤ mergedCost T U := by
  have aux (V : Finset ℕ) (hv : V ⊆ U) :
      mergedCost T S ≤ mergedCost T (V ∪ S) := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert a V _ ih =>
      have sub : V ⊆ U := (subset_insert a V).trans hv
      rw [insert_union]
      exact (ih sub).trans (mergedCost_insert (fun u hu => bounded u ((union_subset sub h) hu)) a)
  simpa [union_eq_left.mpr h] using aux U Subset.rfl

end Erdos1110.LongWait

end
end LongWaitMerge

section LongWaitFormula

/-! Relating the insertion cost of a set to the actual ordered gap list.
Weakly increasing lists are allowed, so coincident drift cuts cost nothing. -/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait

variable {S : Finset ℕ} {x : ℕ → ℕ} {u t T J e : ℕ}

def slotSet (x : ℕ → ℕ) (m : ℕ) : Finset ℕ := (range m).image x

theorem mergedCost_append (hu : u ∈ S) (last : ∀ j ∈ S, j ≤ u) (hut : u ≤ t)
    (T : ℕ) :
    mergedCost T (insert t S) = mergedCost T S + splitFee (t-u) (T-t) := by
  rcases hut.eq_or_lt with rfl | hlt
  · simp [insert_eq_of_mem hu, splitFee]
  have hn : t ∉ S := fun h => hlt.not_ge (last t h)
  have ha : anchor S t = u+1 := by
    refine le_antisymm (Finset.sup_le ?_) (le_anchor hu hlt)
    intro v hv
    exact Nat.succ_le_succ (last v (mem_filter.mp hv).1)
  have hsame := sum_congr (rfl : S = S)
    (fun j hj => term_insert_right S T ((last j hj).trans hlt.le))
  unfold mergedCost
  rw [sum_insert hn, hsame, term_insert_right S T le_rfl, term, ha, Nat.add_sub_add_right, add_comm]

@[simp] theorem mergedCost_end (S : Finset ℕ) (T : ℕ) (bound : ∀ j ∈ S, j ≤ T) :
    mergedCost T (insert T S) = mergedCost T S := by
  by_cases h : T ∈ S
  · rw [insert_eq_of_mem h]
  have hsame := sum_congr (rfl : S = S) (fun j hj => term_insert_right S T (bound j hj))
  unfold mergedCost
  rw [sum_insert h, hsame]
  simp [term, splitFee]

theorem upto_mono {i j : ℕ} (h : ∀ v < J, x v ≤ x (v+1))
    (hij : i ≤ j) (hj : j ≤ J) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j hj)

theorem mergedCost_formula (mono : ∀ i < J, x i ≤ x (i+1)) (last : x J ≤ T) :
    mergedCost T (slotSet x (J+1)) + lg (T+1) =
      (∑ i ∈ range (J+1), logGap x i) + lg (T - x J) := by
  induction J with
  | zero =>
    have ha : anchor {x 0} (x 0) = 0 := by
      rw [show ({x 0} : Finset ℕ) = insert (x 0) ∅ from rfl, anchor_insert]
      simp [anchor]
    have he : x 0 + 1 + (T - x 0) = T + 1 := by omega
    rw [show slotSet x (0+1) = {x 0} by simp [slotSet], mergedCost, sum_singleton,
      term, ha, Nat.sub_zero, splitFee, he, sum_range_one, logGap, gap, ite_eq_left rfl]
    unfold lg
    ring
  | succ m ih =>
    have hmt := mono m (Nat.lt_succ_self _)
    have hprev := ih (fun i hi => mono i (Nat.lt_succ_of_lt hi)) (hmt.trans last)
    have hm (j : ℕ) (hj : j ∈ slotSet x (m+1)) : j ≤ x m := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
      have hv' := Nat.le_of_lt_succ (mem_range.mp hv)
      exact upto_mono mono hv' (by omega)
    have hmem : x m ∈ slotSet x (m+1) :=
      mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_self _), rfl⟩
    have heq : slotSet x (m+1+1) = insert (x (m+1)) (slotSet x (m+1)) := by
      rw [slotSet, range_add_one, image_insert]
      rfl
    rw [heq, mergedCost_append hmem hm hmt, sum_range_succ, splitFee,
      show logGap x (m+1) = lg (gap x (m+1)) from rfl,
      gap_succ, show x (m+1) - x m + (T - x (m+1)) = T - x m by omega]
    unfold lg at *
    linarith

theorem sum_gap (mono : ∀ i < J, x i ≤ x (i+1)) :
    ∑ i ∈ range (J+1), gap x i = x J + 1 := by
  induction J with
  | zero => simp [gap]
  | succ m ih =>
    rw [sum_range_succ, ih (fun i hi => mono i (Nat.lt_succ_of_lt hi)), gap_succ]
    have := mono m (Nat.lt_succ_self _)
    omega

theorem with_end (mono : ∀ i < J, x i ≤ x (i+1)) (last : x J = T) :
    mergedCost T (slotSet x (J+1)) + lg (T+1) =
      ∑ i ∈ range (J+1), logGap x i := by
  simpa [last] using mergedCost_formula mono last.le

theorem mergedCost_drop (mono : ∀ i < J, x i ≤ x (i+1)) (last : x J = T)
    (he : e ≤ J) :
    mergedCost T (slotSet x (J+1)) ≤ ∑ i ∈ (range (J+1)).erase e, logGap x i := by
  have h := with_end mono last
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.lt_succ_of_le he))] at h
  have hg : gap x e ≤ T+1 :=
    (single_le_sum (f := gap x) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le he))).trans (by rw [sum_gap mono, last])
  have hlg : logGap x e ≤ lg (T+1) := lg_mono hg
  linarith

theorem exists_drop (mono : ∀ i < J, x i ≤ x (i+1)) (last : x J = T) :
    ∃ e ≤ J, (∑ i ∈ (range (J+1)).erase e, logGap x i) ≤
        mergedCost T (slotSet x (J+1)) + J := by
  obtain ⟨e, he, maxe⟩ := exists_max_image (range (J+1)) (gap x)
    ⟨J, mem_range.mpr (Nat.lt_succ_self _)⟩
  have hsum : T+1 ≤ (J+1)*gap x e := by
    have h := sum_le_sum maxe
    rw [sum_gap mono, last, sum_const, card_range, smul_eq_mul] at h
    exact h
  have hc : lg (T+1) ≤ lg J + lg (gap x e) := by
    unfold lg
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 1 + (T+1) ≤ (1+J)*(1+gap x e) by
      rw [add_comm 1 J, mul_add, mul_one]; omega)
  have hs := with_end mono last
  rw [← sum_erase_add _ _ he] at hs
  change lg (T+1) ≤ lg J + logGap x e at hc
  exact ⟨e, Nat.le_of_lt_succ (mem_range.mp he), by linarith [lg_le J]⟩

theorem choose_residual (path : Path x J T) :
    ∃ e ≤ J, residual x T J e ≤ mergedCost T (slotSet x J) + J := by
  have hmono (i : ℕ) (hi : i < J) : augmented x T J i ≤ augmented x T J (i+1) := by
    by_cases h : i+1 = J
    · simpa [augmented, hi.ne, h] using (path.bound hi).le
    · have hlt : i+1 < J := by omega
      simpa [augmented, hi.ne, h] using (path.lt (Nat.lt_succ_self _) hlt).le
  have hset : slotSet (augmented x T J) (J+1) = insert T (slotSet x J) := by
    rw [slotSet, range_add_one, image_insert,
      show augmented x T J J = T by simp [augmented]]
    congr 1
    exact image_congr (fun i hi => ite_eq_right (mem_range.mp hi).ne)
  have hbound (i : ℕ) (hi : i ∈ slotSet x J) : i ≤ T := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    exact (path.bound (mem_range.mp hv)).le
  have h := exists_drop hmono (T := T) (by simp [augmented])
  rw [hset, mergedCost_end _ _ hbound] at h
  exact h

end Erdos1110.LongWait

end
end LongWaitFormula

section CentresSlots

/-!
# The cost of the occupied slots of a physical pair

A correction touches a bad state or the terminal endpoint. At most
one transition of each wing lands in each slot. These two statements
control the number of occupied slots from both directions. Mapping
both edges of the bad positions to slot coordinates also bounds the
cost with one long gap omitted.
-/

namespace Erdos1110

open Finset Inverse LongWait
open scoped Classical
noncomputable section

namespace LongWait

variable {Ω Α : Type*} [Zero Α] (sym : Ω → ℕ → Α) (T : ℕ) (a : Ω)

def slotCost : ℝ :=
  mergedCost T (slotSet (positions sym T a) (support sym T a).card) + (support sym T a).card

theorem single_encoding :
    Encoding {a} (positions sym T) (symbols sym T) sym (support sym T a).card T :=
  canonical_encoding (fun b hb => by rw [mem_singleton.mp hb])

theorem support_ne (i : ℕ) (hi : i ∈ support sym T a) : sym a i ≠ 0 :=
  (mem_filter.mp hi).2

theorem slotCost_budget :
    ∃ e : ℕ, residual (positions sym T a) T (support sym T a).card e ≤ slotCost sym T a := by
  obtain ⟨e, _, he⟩ := choose_residual ((single_encoding sym T a).path a (mem_singleton_self _))
  exact ⟨e, he⟩

end LongWait

namespace Inverse.GridPath

variable {w v : GridWing} {m B B' T C D E : ℕ}
variable {x : ZMod m × ZMod B} {x' : ZMod m × ZMod B'}
variable (p : GridPath w m B x) (q : GridPath v m B' x')
variable (d : Drift w.n T C) (e : Drift v.n T C)
variable (u : RunLayout w.n) (z : RunLayout v.n)
variable (hD : ∀ i < w.n, w.P i + w.Q ≤ D) (hE : ∀ i < v.n, v.P i + v.Q ≤ E)

variable {Ω : Type*} (sym : Ω → ℕ → SlotLetter D × SlotLetter E) (a : Ω)

theorem support_card (hp : p.Supported u) (hq : q.Supported z)
    (hs : sym a = p.pairWord q d e hD hE) :
    (support sym T a).card ≤ 2 * (1 + u.count + z.count) := by
  apply p.occupied_card u q z hp hq d.slot e.slot
  intro t ht
  have hn := support_ne sym T a t ht
  rw [hs] at hn
  exact (p.pairWord_ne_iff q d e hD hE).mp hn

theorem marked_le {β : Type*} [Zero β] (s : Ω → ℕ → β) {τ : ℝ}
    (hP : ∀ j < w.n, w.Q < w.P j)
    (hu : u.Marks (fun j => τ < |p.z j|)) (hτ : 0 < τ)
    (hs : ∀ j < w.n, p.corr j ≠ 0 → s a (d.slot j) ≠ 0) :
    (u.count : ℝ) ≤ (((w.Q : ℝ)+1)*2/τ) * (1 + (support s T a).card) := by
  have enc := single_encoding s T a
  have h := p.bad_count u (J := (support s T a).card) hP hu hτ d.slot (positions s T a)
    (fun j hj hn => by
      obtain ⟨i, hi, he⟩ := (enc.support a (mem_singleton_self _) _ (d.slot_lt hj)).mp (hs j hj hn)
      exact ⟨i, hi, he.symm⟩)
    (fun _ _ => d.capacity _)
  norm_num at h
  exact h

def badRate (Q Q' : ℕ) (τ σ : ℝ) :=
  (((Q : ℝ)+1)*2/τ) + (((Q' : ℝ)+1)*2/σ)

theorem bad_le {τ σ : ℝ} (hP : ∀ j < w.n, w.Q < w.P j) (hP' : ∀ j < v.n, v.Q < v.P j)
    (hu : u.Marks (fun j => τ < |p.z j|)) (hz : z.Marks (fun j => σ < |q.z j|))
    (hτ : 0 < τ) (hσ : 0 < σ) (hs : sym a = p.pairWord q d e hD hE) :
    (u.count : ℝ)+z.count ≤ badRate w.Q v.Q τ σ * (1 + (support sym T a).card) := by
  rw [badRate, add_mul]
  refine add_le_add (p.marked_le d u a sym hP hu hτ ?_) (q.marked_le e z a sym hP' hz hσ ?_)
  · intro j hj hn
    rw [hs, pairWord_ne_iff]
    exact Or.inl ⟨j, hj, hn, rfl⟩
  · intro j hj hn
    rw [hs, pairWord_ne_iff]
    exact Or.inr ⟨j, hj, hn, rfl⟩

def costRate (C : ℕ) (F : ℝ) : ℝ :=
  let M : ℝ := (2*C+1 : ℕ)
  2 + 2*(M+1)*F + M*(M+1)

theorem badRate_nonneg (Q Q' : ℕ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    0 ≤ badRate Q Q' τ σ := by unfold badRate; positivity

theorem le_costRate (C : ℕ) {F : ℝ} (hF : 0 ≤ F) : F ≤ costRate C F := by
  let M : ℝ := (2*C+1 : ℕ)
  have hM : 0 ≤ M := by unfold M; positivity
  change F ≤ 2 + 2*(M+1)*F + M*(M+1)
  linarith only [hF, hM, mul_nonneg hM hF, sq_nonneg M]

end Inverse.GridPath
end
end Erdos1110

end CentresSlots

section CentresCap

/-!
# Uniform mass bound with bounded tags

At a fixed schedule pair the full word and a bounded tag determine
the grid point. Sum first by the number of occupied slots, then by
tag. The resulting factor N+1 uses just one further unit of the
available exponential rate.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Α Λ Ω : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Split the finite sum over the possible tags of one word. -/
theorem tagged_partition (W : Finset Ω) (sym : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (tag : Ω → Λ) (T : ℕ) {B : ℝ}
    (hs : ∀ u v, tag u = tag v → (∀ i < T, sym u i = sym v i) → u = v)
    (hB : ∀ l, partition (W.filter fun u => tag u = l) sym w T ≤ B) :
    (∑ u ∈ W, ∏ i ∈ range T, w u i) ≤ Fintype.card Λ * B := by
  have hm : ∀ u ∈ W, tag u ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _l : Λ, B := by
      refine sum_le_sum fun l _ => (le_partition Subset.rfl ?_ w).trans (hB l)
      intro u hu v hv h
      apply hs u v ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      exact fun i hi => h i (mem_Ico.mpr ⟨Nat.zero_le _, hi⟩)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The extra linear factor is harmless even for a very small rate. -/
theorem rank_loss {η t : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (ht : 16 * η ≤ t)
    (N : ℕ) (K : ℝ) :
    ((N : ℝ) + 1) * Real.exp (15 * η * N + K) ≤
        η⁻¹ * Real.exp K * Real.exp (t * N) := by
  have hN : (N : ℝ) + 1 ≤ η⁻¹ * Real.exp (η * N) := by
    rw [le_inv_mul_iff₀ hη]
    exact (show η * (N + 1) ≤ η * N + 1 by linarith).trans (Real.add_one_le_exp _)
  calc
    _ ≤ η⁻¹ * Real.exp (η * N) * Real.exp (15 * η * N + K) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc (η⁻¹) (Real.exp (η * N)), mul_assoc (η⁻¹) (Real.exp K),
        ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) N)]))
          (inv_nonneg.mpr hη.le)

/-- A cap uniform in the grid, schedule and horizon. Only the alphabet,
tag set, rate and the constants in the local tests must be fixed. -/
def Capped (Α Λ : Type*) [Zero Α] [Fintype Α] [Fintype Λ] [DecidableEq Λ]
    (η C E t : ℝ) (A : ℕ) (threshold : ℕ → ℕ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (sym : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (tag : Ω → Λ) (cost : Ω → ℝ) (T : ℕ),
    (∀ u v, tag u = tag v → (∀ i < T, sym u i = sym v i) → u = v) →
    (∀ u, ∀ i < T, 0 ≤ w u i ∧ w u i ≤ 1) →
    (∀ u, ∃ e : ℕ, LongWait.residual (LongWait.positions sym T u) T
      (LongWait.support sym T u).card e ≤ cost u) →
    (∀ l, TwoStart.DirectExclusion
      (LongWait.SlotAlternative (univ.filter fun u => tag u = l) sym T) A) →
    (∀ l, SlotScales sym w (active (univ.filter fun u => tag u = l) w T) T η threshold) →
    ∀ N : ℕ, (∑ u with (LongWait.support sym T u).card ≤ N ∧ cost u ≤ C * N,
      ∏ i ∈ range T, w u i) ≤ E * Real.exp (t * N)

theorem capped_exists (Α Λ : Type*) [Zero Α] [Fintype Α] [Fintype Λ] [DecidableEq Λ]
    {η t : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (ht : 16 * η ≤ t)
    (C : ℝ) (A : ℕ) (threshold : ℕ → ℕ) :
    ∃ E ≥ 0, Capped Α Λ η C E t A threshold := by
  obtain ⟨K, hk⟩ := fixed_rank_direct Α hη hη' C A threshold
  refine ⟨(Fintype.card Λ : ℝ) * (η⁻¹ * Real.exp K), by positivity, ?_⟩
  intro Ω _ sym w tag cost T hs hw hr quiet scales N
  let count : Ω → ℕ := fun u => (LongWait.support sym T u).card
  let W := univ.filter fun u => count u ≤ N ∧ cost u ≤ C * N
  have hm : ∀ u ∈ W, count u ∈ range (N+1) := fun _ hu =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hu).2.1)
  change (∑ u ∈ W, ∏ i ∈ range T, w u i) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _j ∈ range (N+1), Fintype.card Λ * Real.exp (15 * η * N + K) := by
      refine sum_le_sum fun j hj => ?_
      let U := W.filter (fun u => count u = j)
      refine tagged_partition U sym w tag T hs (fun l => ?_)
      let V := U.filter fun u => tag u = l
      have hv : V ⊆ univ.filter (fun u => tag u = l) := fun u hu =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
      have hu : V ⊆ U := filter_subset _ _
      have hcount (u : Ω) (h : u ∈ V) : (LongWait.support sym T u).card = j :=
        (mem_filter.mp (hu h)).2
      refine hk V sym w T j N (fun u _ => hw u) hcount
        (Nat.le_of_lt_succ (mem_range.mp hj)) ?_ (direct_subset (quiet l) hv) ?_
      · intro u h
        obtain ⟨e, he⟩ := hr u
        rw [hcount u h] at he
        exact ⟨e, he.trans (mem_filter.mp (mem_filter.mp (hu h)).1).2.2⟩
      · refine (scales l).subset ?_
        intro u hu
        exact mem_filter.mpr ⟨hv (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_left_comm, mul_assoc (Fintype.card Λ : ℝ)]
      exact mul_le_mul_of_nonneg_left (rank_loss hη hη' ht N K) (Nat.cast_nonneg _)

end Erdos1110.Extraction

end CentresCap

section LongWaitLayout

/-!
A physical slot may be cut by either edge adjacent to a bad state in
either wing or by a terminal edge. The cost of all occupied slots is
linear in the two run-layout costs, the bad-state count and slot count.
-/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait

open Inverse

variable {T n m C J i j : ℕ} {x f a b c d : ℕ → ℕ}

structure SlotMap (T n C : ℕ) (f : ℕ → ℕ) : Prop where
  start : f 0 ≤ C
  step : ∀ i < n, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + C
  last : f n = T

def covers (u : RunLayout n) (f : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ j < u.count, f (u.pos j) = t

theorem SlotMap.mono (h : SlotMap T n C f) (hij : i ≤ j) (hj : j ≤ n) : f i ≤ f j :=
  upto_mono (fun k hk => (h.step k hk).1) hij hj

theorem SlotMap.diff (h : SlotMap T n C f) (hij : i ≤ j) (hj : j ≤ n) :
    f j ≤ f i + C * (j-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hs := (h.step j hj).2
    rw [show j+1-i = j-i+1 by omega, mul_add, mul_one]
    have := ih (by omega)
    omega

def cuts (u : RunLayout n) (f : ℕ → ℕ) (j : ℕ) := f (u.pos j)

theorem SlotMap.cuts_mono (h : SlotMap T n C f) (u : RunLayout n) :
    ∀ i < u.count, cuts u f i ≤ cuts u f (i+1) := by
  intro i hi
  exact h.mono (u.pos_strictMono.monotone (Nat.le_succ _))
    ((u.pos_strictMono.monotone (show i+1 ≤ u.count from hi)).trans u.last.le)

theorem SlotMap.cuts_last (h : SlotMap T n C f) (u : RunLayout n) :
    cuts u f u.count = T := by rw [cuts, u.last, h.last]

theorem SlotMap.cuts_gap (h : SlotMap T n C f) (u : RunLayout n) (hi : i ≤ u.count) :
    gap (cuts u f) i ≤ (C+1)*(1 + u.len i) := by
  have endi : u.pos i ≤ n := (u.pos_strictMono.monotone hi).trans u.last.le
  cases i with
  | zero =>
    have hv := h.diff (Nat.zero_le _) endi
    have hz : u.pos 0 = u.len 0 := by simp [RunLayout.pos]
    rw [Nat.sub_zero, hz] at hv
    rw [gap, ite_eq_left rfl, cuts, hz]
    have := h.start
    rw [add_mul, one_mul, mul_add, mul_one]
    omega
  | succ j =>
    have hh := h.diff (u.pos_strictMono.monotone (Nat.le_succ _)) endi
    have he : u.pos (j+1) - u.pos j = 1 + u.len (j+1) := by
      unfold RunLayout.pos
      rw [sum_range_succ _ (j+1)]
      omega
    rw [he] at hh
    rw [gap_succ, cuts, cuts, add_mul, one_mul]
    exact (Nat.sub_le_iff_le_add'.mpr hh).trans (Nat.le_add_right _ _)

theorem SlotMap.cuts_fee (h : SlotMap T n C f) (u : RunLayout n) (hi : i ≤ u.count) :
    logGap (cuts u f) i ≤ (C:ℝ)+1 + lg (u.len i) := by
  calc
    _ ≤ lg (C+1) + lg (u.len i) := by
      unfold logGap lg
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      have hgap := h.cuts_gap u hi
      exact_mod_cast (show 1 + gap (cuts u f) i ≤ (1 + (C+1))*(1 + u.len i) by
        rw [add_mul, one_mul]; omega)
    _ ≤ _ := add_le_add (by exact_mod_cast (lg_le (C+1))) le_rfl

theorem SlotMap.cost (h : SlotMap T n C f) (u : RunLayout n) :
    mergedCost T (slotSet (cuts u f) (u.count+1)) ≤ ((C:ℝ)+1)*u.count + u.gaps := by
  have he : u.omitIdx ∈ range (u.count+1) := mem_range.mpr (Nat.lt_succ_of_le u.omit_le)
  refine (mergedCost_drop (h.cuts_mono u) (h.cuts_last u) u.omit_le).trans ?_
  let R := (range (u.count+1)).erase u.omitIdx
  have count : R.card = u.count := by simp [R, card_erase_of_mem he]
  have fees : ∑ i ∈ R, lg (u.len i) = u.gaps := by
    unfold RunLayout.gaps
    rw [← sum_erase_add _ _ he]
    simp only [RunLayout.short, ite_true, Nat.cast_zero, add_zero, Real.log_one]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]; rfl
  have hsum := sum_le_sum (s := R) (fun i hi =>
    h.cuts_fee u (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)))
  rw [sum_add_distrib, fees, sum_const, nsmul_eq_mul, count, mul_comm] at hsum
  exact hsum

theorem SlotMap.cuts_bound (h : SlotMap T n C f) (u : RunLayout n)
    (hi : i ∈ slotSet (cuts u f) (u.count+1)) : i ≤ T := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  exact (upto_mono (h.cuts_mono u) (Nat.le_of_lt_succ (mem_range.mp hj)) le_rfl).trans
    (h.cuts_last u).le

theorem covers.mem {u : RunLayout n} (hc : covers u f i) :
    i ∈ slotSet (cuts u f) (u.count+1) := by
  obtain ⟨j, hj, he⟩ := hc
  exact mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_lt hj), he⟩

theorem terminal_strip (T C : ℕ) :
    mergedCost T (Icc (T-C) T) ≤ (C:ℝ) * (C + 1) := by
  have card : (Icc (T-C) T).card ≤ C+1 := by rw [Nat.card_Icc]; omega
  have h (t : ℕ) (ht : t ∈ Icc (T-C) T) : term T (Icc (T-C) T) t ≤ C := by
    have := (mem_Icc.mp ht).1
    exact (splitFee_le _ _).trans ((lg_mono (show T-t ≤ C by omega)).trans (lg_le C))
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, mul_comm] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card) (by positivity))

theorem merged_bound (path : Path x J T) (u : RunLayout n) (v : RunLayout m)
    (ha : SlotMap T n C a) (hb : SlotMap T n C b)
    (hc : SlotMap T m C c) (hd : SlotMap T m C d)
    (cov : ∀ i < J, covers u a (x i) ∨ covers u b (x i) ∨
        covers v c (x i) ∨ covers v d (x i) ∨ T - x i ≤ C) :
    mergedCost T (slotSet x J) + J ≤ (J:ℝ) + 2*(C+1)*((u.count:ℝ)+v.count) +
      2*(u.gaps+v.gaps) + (C:ℝ)*(C+1) := by
  let A := slotSet (cuts u a) (u.count+1)
  let B := slotSet (cuts u b) (u.count+1)
  let E := slotSet (cuts v c) (v.count+1)
  let F := slotSet (cuts v d) (v.count+1)
  let G := Icc (T-C) T
  let U := A ∪ B ∪ E ∪ F ∪ G
  have sub : slotSet x J ⊆ U := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    have hi' := mem_range.mp hi
    simp only [U, mem_union]
    rcases cov i hi' with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h.mem)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h.mem)))
    · exact Or.inl (Or.inl (Or.inr h.mem))
    · exact Or.inl (Or.inr h.mem)
    · exact Or.inr (mem_Icc.mpr ⟨by omega, (path.bound hi').le⟩)
  have bnd (t : ℕ) (ht : t ∈ U) : t ≤ T := by
    simp only [U, mem_union] at ht
    rcases ht with (((h | h) | h) | h) | h
    · exact ha.cuts_bound u h
    · exact hb.cuts_bound u h
    · exact hc.cuts_bound v h
    · exact hd.cuts_bound v h
    · exact (mem_Icc.mp h).2
  have h₁ : mergedCost T A + mergedCost T B ≤
      2*(((C:ℝ)+1)*u.count + u.gaps) := by
    rw [two_mul]; exact add_le_add (ha.cost u) (hb.cost u)
  have h₂ : mergedCost T E + mergedCost T F ≤
      2*(((C:ℝ)+1)*v.count + v.gaps) := by
    rw [two_mul]; exact add_le_add (hc.cost v) (hd.cost v)
  have h₃ : mergedCost T G ≤ (C:ℝ)*(C+1) := terminal_strip T C
  have hu := mergedCost_mono sub bnd
  unfold U at hu
  linarith only [hu, h₁, h₂, h₃, mergedCost_union T A B,
    mergedCost_union T (A ∪ B) E, mergedCost_union T (A ∪ B ∪ E) F,
    mergedCost_union T (A ∪ B ∪ E ∪ F) G]

end Erdos1110.LongWait

end
end LongWaitLayout

section CentresFixed

/-! Mapping the bad positions to slot coordinates controls the cost with
one long gap omitted. -/

namespace Erdos1110

open Finset Inverse LongWait
open scoped Classical
noncomputable section

theorem Drift.slotMap {n T C r : ℕ} (d : Drift n T C) (hr : r ≤ 1) :
    SlotMap T n (2*C+1) (d.endpoint r) :=
  ⟨(d.endpoint_start hr).trans (by omega), fun _ hi => d.endpoint_step hr hi, d.endpoint_top r⟩

namespace Inverse.GridPath

variable {w v : GridWing} {m B B' T C D E : ℕ}
variable {x : ZMod m × ZMod B} {x' : ZMod m × ZMod B'}
variable (p : GridPath w m B x) (q : GridPath v m B' x')
variable (d : Drift w.n T C) (e : Drift v.n T C)
variable (u : RunLayout w.n) (z : RunLayout v.n)
variable (hD : ∀ i < w.n, w.P i + w.Q ≤ D) (hE : ∀ i < v.n, v.P i + v.Q ≤ E)

theorem jump_covers (hp : p.Supported u) {t : ℕ}
    (h : ∃ i < w.n, p.corr i ≠ 0 ∧ d.slot i = t) :
    covers u (d.endpoint 0) t ∨ covers u (d.endpoint 1) t ∨ T - t ≤ 2*C+1 := by
  obtain ⟨i, hi, hne, rfl⟩ := h
  obtain ⟨j, hj, hh⟩ := hp i hi hne
  rcases hj.eq_or_lt with rfl | hj
  · rw [u.last] at hh
    exact Or.inr (Or.inr (d.terminal_slot (by omega)))
  rcases hh with he | he
  · exact Or.inl ⟨j, hj, by rw [he, Drift.endpoint, ite_eq_left hi, Nat.sub_zero]⟩
  · have hlt : i + 1 < w.n := by rw [← he]; exact u.pos_lt hj
    exact Or.inr (Or.inl ⟨j, hj, by rw [he, Drift.endpoint, ite_eq_left hlt, Nat.add_sub_cancel]⟩)

variable {Ω : Type*} (sym : Ω → ℕ → SlotLetter D × SlotLetter E) (a : Ω)

theorem slotCost_le (hp : p.Supported u) (hq : q.Supported z)
    (hs : sym a = p.pairWord q d e hD hE) :
    slotCost sym T a ≤ ((support sym T a).card : ℝ) +
      2*(((2*C+1 : ℕ) : ℝ)+1)*((u.count : ℝ)+z.count) +
      2*(u.gaps+z.gaps) + ((2*C+1 : ℕ) : ℝ)*(((2*C+1 : ℕ) : ℝ)+1) := by
  have enc := single_encoding sym T a
  refine merged_bound (enc.path a (mem_singleton_self _)) u z
    (d.slotMap (r := 0) (by decide)) (d.slotMap (r := 1) le_rfl)
    (e.slotMap (r := 0) (by decide)) (e.slotMap (r := 1) le_rfl) ?_
  intro i hi
  have hn := support_ne sym T a _ (positions_mem hi)
  rw [hs] at hn
  rcases (p.pairWord_ne_iff q d e hD hE).mp hn with h | h
  · rcases p.jump_covers d u hp h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (q.jump_covers e z hq h))

theorem cost_le {F D' : ℝ} (hF : 0 ≤ F) (hr : costRate C F ≤ D')
    (hp : p.Supported u) (hq : q.Supported z)
    (hs : sym a = p.pairWord q d e hD hE)
    (hb : (u.count : ℝ)+z.count ≤ F * (1 + (support sym T a).card)) :
    slotCost sym T a ≤ D' * (1 + (support sym T a).card + (u.gaps + z.gaps)) := by
  let M : ℝ := (2*C+1 : ℕ)
  let J : ℝ := (support sym T a).card
  let G := u.gaps + z.gaps
  have hM : 0 ≤ M := by unfold M; positivity
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  have hG : 0 ≤ G := add_nonneg u.gaps_nonneg z.gaps_nonneg
  refine (p.slotCost_le q d e u z hD hE sym a hp hq hs).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hr (by
      change 0 ≤ 1 + J + G
      positivity)))
  change J + 2*(M+1)*((u.count : ℝ)+z.count) + 2*G + M*(M+1) ≤
    (2 + 2*(M+1)*F + M*(M+1)) * (1 + J + G)
  change (u.count : ℝ)+z.count ≤ F * (1 + J) at hb
  have h₁ : 0 ≤ 2*(M+1)*F*G := by positivity
  have h₂ : 0 ≤ M*(M+1)*(J+G) := by positivity
  linarith only [h₁, h₂, hJ, mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(M+1))]

end Inverse.GridPath
end
end Erdos1110

/-!
# The deterministic estimate for two fixed schedules

The correction word is evaluated at the same frequency as the masks.
The only inputs involving both wings are the joint labels, the
two-start exclusion and the pressure estimates on candidate sets.
-/

namespace Erdos1110.PathScore.FixedWing

open Inverse Inverse.GridPath Finset LongWait Extraction
open scoped Classical
noncomputable section

variable {κ : Type} {w v : GridWing} {m B B' T C D E S S' : ℕ} {τ σ ρ R : ℝ}
variable (P : FixedWing κ w m B T C D S τ ρ)
variable (Q : FixedWing κ v m B' T C E S' σ ρ)

theorem wt_bounds (k : κ) (t : ℕ) (ht : t < T) :
    0 ≤ P.wt Q k t ∧ P.wt Q k t ≤ 1 := by
  obtain ⟨hp, hp'⟩ := P.weights k t ht
  obtain ⟨hq, hq'⟩ := Q.weights k t ht
  exact ⟨mul_nonneg hp hq, (mul_le_of_le_one_right hp hq').trans hp'⟩

theorem deleted_nonneg (k : κ) : 0 ≤ ∏ t ∈ range T, P.wt Q k t :=
  prod_nonneg (fun t ht => (P.wt_bounds Q k t (mem_range.mp ht)).1)

theorem paired_saving (hρ : 0 ≤ ρ) (k : κ) :
    P.raw Q k ^ 2 ≤ Real.exp (2*ρ) * Real.exp (-ρ * (support (P.sym Q) T k).card) *
      ∏ t ∈ range T, P.wt Q k t := by
  unfold wt
  rw [prod_mul_distrib]
  refine Mask.pair_compare hρ ?_ ?_ (P.saving k) (Q.saving k) ?_
  · exact prod_nonneg (fun t ht => (P.weights k t (mem_range.mp ht)).1)
  · exact prod_nonneg (fun t ht => (Q.weights k t (mem_range.mp ht)).1)
  · exact (P.p k).support_card (Q.p k) P.drift Q.drift (P.layout k) (Q.layout k)
      P.bound Q.bound (P.sym Q) k (P.supported k) (Q.supported k) rfl

theorem bad_control (k : κ) :
    P.bad Q k ≤ badRate w.Q v.Q τ σ * (1 + (support (P.sym Q) T k).card) :=
  (P.p k).bad_le (Q.p k) P.drift Q.drift (P.layout k) (Q.layout k)
    P.bound Q.bound (P.sym Q) k P.growth Q.growth (P.marks k) (Q.marks k)
    P.positive Q.positive rfl

theorem cost_control (hR : costRate C (badRate w.Q v.Q τ σ) ≤ R) (k : κ) :
    slotCost (P.sym Q) T k ≤ R * (1 + (support (P.sym Q) T k).card + P.gaps Q k) :=
  (P.p k).cost_le (Q.p k) P.drift Q.drift (P.layout k) (Q.layout k)
    P.bound Q.bound (P.sym Q) k (badRate_nonneg _ _ P.positive Q.positive) hR
    (P.supported k) (Q.supported k) rfl (P.bad_control Q k)

variable [Fintype κ] [NeZero m] [NeZero B] [NeZero B']

def fixedProfile {η t L : ℝ} {A : ℕ} {threshold : ℕ → ℕ}
    (inj : ∀ k l, P.labels k = P.labels l ∧ Q.labels k = Q.labels l → k = l)
    (hρ : 0 ≤ ρ) (hR : costRate C (badRate w.Q v.Q τ σ) ≤ R)
    (cap : Capped (SlotLetter D × SlotLetter E) (Tag w.A S × Tag v.A S')
      η (2*R) L t A threshold)
    (quiet : ∀ l, TwoStart.DirectExclusion
      (SlotAlternative (univ.filter fun k => P.tags Q k = l) (P.sym Q) T) A)
    (scales : ∀ l, SlotScales (P.sym Q) (P.wt Q)
      (active (univ.filter fun k => P.tags Q k = l) (P.wt Q) T) T η threshold) :
    FixedProfile (P.raw Q) (P.bad Q) (P.gaps Q) (Real.exp (2*ρ)) L R ρ t where
  deleted k := ∏ j ∈ range T, P.wt Q k j
  slots k := (support (P.sym Q) T k).card
  cost := slotCost (P.sym Q) T
  del_nonneg := P.deleted_nonneg Q
  bad_bound k := (P.bad_control Q k).trans (mul_le_mul_of_nonneg_right
    ((le_costRate C (badRate_nonneg _ _ P.positive Q.positive)).trans hR) (by positivity))
  cost_bound := P.cost_control Q hR
  saving := P.paired_saving Q hρ
  cap := cap (P.sym Q) (P.wt Q) (P.tags Q) (slotCost (P.sym Q) T) T
    (P.separate Q inj) (P.wt_bounds Q) (slotCost_budget (P.sym Q) T) quiet scales

end
end Erdos1110.PathScore.FixedWing

end CentresFixed

section TwoStartDirect

/-! # Long waits

The determinant identity for two quiet alternatives forces a base power
to divide a small nonzero integer. Only the separation of the starts
matters in the bounds for the numerator and denominator of their slope ratio.
-/

open Real Finset Erdos1110.LongWait

namespace Erdos1110.TwoStart

variable {p q j k t l s D D₀ A : ℕ} {H B : ℝ} {slope : ℕ → ℝ}

section Quiet

variable {Ω : Type*} {h σ σ' r : ℝ} {a b c d : Ω} {v : Block Ω h σ} {w : Block Ω h σ'}

theorem Block.quiet_nonzero (hh : 1 ≤ h) (hs : 4*h < r)
    (hv : v.QuietAlternative r a b) : v.left.num a b ≠ 0 ∧ v.right.num a b ≠ 0 := by
  apply v.both_nonzero hh hs hv.1
  by_contra! hz
  exact hv.2.2.2 ⟨v.left.match_of_quiet hh hs hz.1 hv.2.1,
    v.right.match_of_quiet hh hs hz.2 hv.2.2.1⟩

theorem quiet_incompatible (hc : Nat.Coprime p q) (hq : 0 < q)
    (hh : 1 ≤ h) (hs : 4*h < r) (hs' : 7*h+H < r)
    (hr : σ' = ((p:ℝ)^j/(q:ℝ)^k)*σ) (hp : exp (4*h) < (p:ℝ)^j)
    (hcap : (p:ℝ)^j ≤ exp H ∧ (q:ℝ)^k ≤ exp H)
    (hv : v.QuietAlternative r a b) (hw : w.QuietAlternative r c d) : False := by
  have he := v.cross (P:=p^j) (Q:=q^k) w hh hs'
    (by simpa using hcap.1) (by simpa using hcap.2)
    (by rw [hr,Nat.cast_pow,Nat.cast_pow]; field_simp) hv.1 hw.1
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hx := Int.natAbs_pos.mpr (v.X_ne (Block.quiet_nonzero hh hs hv).1)
  have hy := Int.natAbs_pos.mpr (w.Y_ne (Block.quiet_nonzero hh hs hw).2)
  refine no_resonance hc (Nat.mul_pos hy hx) ?_ hn
  have h₁ := mul_exp_twice (abs_nonneg _) (w.Y_le c d) (v.X_le a b)
  rw [show 2*(2*h) = 4*h by ring] at h₁
  have h₂ : (((w.Y c d).natAbs * (v.X a b).natAbs : ℕ):ℝ) < (p:ℝ)^j := by
    rw [Nat.cast_mul,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
    exact h₁.trans_lt hp
  exact_mod_cast h₂

end Quiet

/-- A single constant compares the three lengths. -/
def DirectSize (A D₀ : ℕ) (B : ℝ) : Prop :=
  D₀ ≤ A ∧ 1 ≤ A ∧ 4*B^2 < (A:ℝ) ∧ 11*B < (A:ℝ)

theorem direct_size (D₀ : ℕ) (B : ℝ) :
    ∃ A : ℕ, ∀ A' ≥ A, DirectSize A' D₀ B := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max (4*B^2) (11*B))
  refine ⟨A+D₀+1,?_⟩
  intro A' hA'
  have hi : (A:ℝ) ≤ A' := by exact_mod_cast (show A ≤ A' by omega)
  exact ⟨by omega,by omega,(max_lt_iff.mp (hA.trans_le hi)).1,(max_lt_iff.mp (hA.trans_le hi)).2⟩

theorem DirectSize.lengths (h : DirectSize A D₀ B) (hp : 0 < p) (hB : 1 ≤ B)
    (he : (D:ℝ) ≤ B * log ((p:ℝ)^j))
    (hD : A*(1+l) ≤ D) (hs : A*D ≤ s) :
    exp (4*height B l) < (p:ℝ)^j ∧
    4*height B l < (s:ℝ) ∧ 7*height B l + 2*height B D < (s:ℝ) := by
  have hBD : (A:ℝ)*(1+(l:ℝ)) ≤ D := by exact_mod_cast hD
  have hDs : (A:ℝ)*D ≤ s := by exact_mod_cast hs
  have hb : 0 < B := by linarith
  have hL : 1+l ≤ D :=
    (Nat.le_mul_of_pos_left _ h.2.1).trans hD
  have hL' : 1+(l:ℝ) ≤ D := by exact_mod_cast hL
  have h₁ : (1:ℝ) ≤ D := by linarith [Nat.cast_nonneg (α:=ℝ) l]
  have h₂ := mul_lt_mul_of_pos_right h.2.2.1 (show 0 < 1+(l:ℝ) by positivity)
  have h₃ := mul_lt_mul_of_pos_right h.2.2.2 (show (0:ℝ) < D by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hL' hb.le
  have h₅ := mul_le_mul_of_nonneg_left h₁ hb.le
  unfold height
  refine ⟨?_,by linarith,by linarith⟩
  apply (lt_log_iff_exp_lt (by positivity)).mp
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith

/-- Both numerator and denominator are bounded by a product of two
local heights. Clearing a large common factor is unnecessary. -/
theorem small_powers {a b : ℕ} (hc : Nat.Coprime p q) (ha : 0 < a) (hb : 0 < b)
    (ha' : (a:ℝ) ≤ exp H) (hb' : (b:ℝ) ≤ exp H)
    (he : (p:ℝ)^j*b = (q:ℝ)^k*a) :
    (p:ℝ)^j ≤ exp H ∧ (q:ℝ)^k ≤ exp H := by
  have h : p^j*b = q^k*a := by exact_mod_cast he
  have h₁ := ((hc.pow_left j).pow_right k).dvd_of_dvd_mul_left (show p^j ∣ q^k*a from ⟨_,h.symm⟩)
  have h₂ := ((hc.pow_left j).pow_right k).symm.dvd_of_dvd_mul_left (show q^k ∣ p^j*b from ⟨_,h⟩)
  exact ⟨le_trans (by exact_mod_cast Nat.le_of_dvd ha h₁) ha',
    le_trans (by exact_mod_cast Nat.le_of_dvd hb h₂) hb'⟩

namespace Tape

variable (v : Tape)

theorem cols_shift (t n : ℕ) :
    cols v.P (v.cut t+n) = cols (v.shift t) n * cols v.P (v.cut t) :=
  cols_concat v.P (v.cut t) n

theorem mult_pos (t : ℕ) : 0 < v.mult t := by
  have hp : 0 < cols v.P (v.cut t) := cols_pos fun _ _ => v.hp _
  have hq := v.hq
  unfold mult
  positivity

theorem mult_run (t l : ℕ) :
    v.mult (t+l) = (cols (v.shift t) (v.run t l):ℝ) / (v.Q:ℝ)^v.run t l * v.mult t := by
  unfold mult
  rw [← v.end_run t l,v.cols_shift,Nat.cast_mul,pow_add,div_mul_div_comm,
    mul_comm ((v.Q:ℝ)^(v.run t l))]

theorem cols_cap {T : ℕ} (hv : v.Admissible T B) (ht : t+l ≤ T) :
    (cols (v.shift t) (v.run t l):ℝ) ≤ exp (height B l) :=
  (le_add_of_nonneg_right (show 0 ≤ (v.Q:ℝ)^v.run t l by positivity)).trans (hv.cap t l ht)

theorem row_cap {T : ℕ} (hv : v.Admissible T B) (ht : t+l ≤ T) :
    (v.Q:ℝ)^v.run t l ≤ exp (height B l) :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hv.cap t l ht)

end Tape

namespace SlotModel

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C : Ω → ℕ → Α} {T : ℕ}
  (m : SlotModel W C T B slope)

include m in
theorem local_ratio (hc : Nat.Coprime p q) (hq : 0 < q)
    (h : slope (t+D) = ((p:ℝ)^j/(q:ℝ)^k)*slope t) (hu : t+D ≤ T) :
    (p:ℝ)^j ≤ exp (2*height B D) ∧ (q:ℝ)^k ≤ exp (2*height B D) := by
  let a := cols (m.R.shift t) (m.R.run t D)
  let b := cols (m.L.shift t) (m.L.run t D)
  have ha : 0 < a := cols_pos (fun _ _ => m.R.hp _)
  have hb : 0 < b := cols_pos (fun _ _ => m.L.hp _)
  have hR := m.R.hq
  have hL := m.L.hq
  apply small_powers (a:=a*m.L.Q^m.L.run t D) (b:=b*m.R.Q^m.R.run t D) hc
      (by positivity) (by positivity)
  · rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_exp_twice (by positivity) (m.R.cols_cap m.right_ok hu) (m.L.row_cap m.left_ok hu)
  · rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_exp_twice (by positivity) (m.L.cols_cap m.left_ok hu) (m.R.row_cap m.right_ok hu)
  · have hh := m.transported (t+D) hu
    rw [m.R.mult_run,m.L.mult_run,h,mul_assoc,m.transported t (by omega),
      ← mul_assoc,← mul_assoc] at hh
    have he := mul_right_cancel₀ (m.L.mult_pos t).ne' hh
    rw [mul_right_comm ((p:ℝ)^j/(q:ℝ)^k)] at he
    have hs := (exp_pos _).trans_le (m.bounded t (by omega)).1
    have he' := mul_right_cancel₀ hs.ne' he
    rw [div_mul_div_comm] at he'
    have he'' := (div_eq_div_iff (by positivity) (by positivity)).mp he'
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    unfold a b
    linarith only [he'']

include m in
theorem excludes_direct (hc : Nat.Coprime p q) (hp : 0 < p) (hq : 0 < q)
    (hg : Grid p q B D₀ slope) (hA : DirectSize A D₀ B) :
    DirectExclusion (SlotAlternative W C T) A := by
  intro t u l r ht hu htu hl hD hr
  obtain ⟨a,b,hv⟩ := m.witness hl ht (by have := ht.1; omega)
  obtain ⟨c,d,hw⟩ := m.witness hl hu (by have := hu.1; omega)
  obtain ⟨j,k,hjk,hp',_⟩ := hg t u htu
    (hA.1.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < 1+l)).trans hD))
  have he : t + (u-t) = u := Nat.add_sub_of_le htu.le
  have hcap := (m.local_ratio (j:=j) (k:=k) (t:=t) (D:=u-t) hc hq
    (by rw [he,hjk]) (by rw [he]; have := hu.1; omega))
  obtain ⟨hp'',hs,hs'⟩ := hA.lengths hp m.hB hp' hD hr
  have hh := height_ge_one m.hB l
  exact quiet_incompatible hc hq hh hs hs' hjk hp'' hcap hv hw

end SlotModel

end Erdos1110.TwoStart

end TwoStartDirect

section MajorArcsCoupled

/-!
# Uniform deterministic bound for the physical grid

A positive deletion gain is fixed before choosing the target rate.
Only the pressure threshold and the resulting prefactor may depend on
the target rate.
-/

namespace Erdos1110.GridAlphabet.Settings

open Finset Inverse GridPath Extraction
noncomputable section

variable {p q i j m S : ℕ} {G : GridAlphabet p q} {H : GridAlphabet q p}
    [NeZero p] [NeZero q]
variable (μ : Settings G) (ν : Settings H) {F : G.Flip} {L : H.Flip}

/-- Fixing the two tags gives a common initial slope on each fibre. -/
theorem quietBound (hc : Nat.Coprime p q)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2) : μ.QuietBound ν := by
  intro S _
  obtain ⟨A,hA⟩ := TwoStart.direct_size (2 * G.driftBound H S) (G.slotBound H S)
  refine ⟨A,0,?_⟩
  intro i j m inst _ _ _ g s l
  obtain ⟨slope,⟨P⟩,hg⟩ := μ.slotModel_grid ν hc hα hα' g s l
  exact P.excludes_direct hc.symm (NeZero.pos q) (NeZero.pos p) hg (hA A le_rfl)

def budget (S : ℕ) : ℝ :=
  costRate (G.driftBound H S) (badRate (q ^ G.w) (p ^ H.w) μ.τ ν.τ)

omit [NeZero p] [NeZero q] in
theorem budget_nonneg (S : ℕ) : 0 ≤ μ.budget ν S :=
  let h := badRate_nonneg (q ^ G.w) (p ^ H.w) μ.τ_pos ν.τ_pos
  h.trans (le_costRate _ h)

theorem fixed_of_slots [NeZero m] (hc : Nat.Coprime p q) {ρ η E t : ℝ}
    (hρ : 0 ≤ ρ) (hr : μ.pays ρ) (hr' : ν.pays ρ)
    (g : AtScale G H S i j m) (s : ProfilePair i j)
    {A : ℕ} {threshold : ℕ → ℕ}
    (cap : Capped (SlotLetter G.correctionBound × SlotLetter H.correctionBound)
      (Tag G.A S × Tag H.A S) η (2 * μ.budget ν S) E t A threshold)
    (quiet : ∀ l, TwoStart.DirectExclusion
      (LongWait.SlotAlternative (μ.fibre ν s S l) (μ.symbols ν s (g.left s) (g.right s))
        (gridHorizon m)) A)
    (scales : ∀ l, SlotScales (μ.symbols ν s (g.left s) (g.right s))
      (pairWeight F L s (g.left s) (g.right s))
      (active (μ.fibre ν s S l) (pairWeight F L s (g.left s) (g.right s)) (gridHorizon m))
      (gridHorizon m) η threshold) :
    Nonempty (μ.Fixed ν s m (Real.exp (2 * ρ)) E (μ.budget ν S) ρ t) := by
  let P := μ.fixedWing F hc hr g.fit s.1 (g.left s) (leftLabels G H i j m)
  let Q := ν.fixedWing L hc.symm hr' g.fit' s.2 (g.right s) (rightLabels G H i j m)
  exact ⟨P.fixedProfile Q (labels_joint hc) hρ
    (le_refl (μ.budget ν S)) cap quiet scales⟩

theorem profileBound (hc : Nat.Coprime p q)
    (fast : 3 * q ^ G.w ≤ p ^ G.h) (fast' : 3 * p ^ H.w ≤ q ^ H.h)
    (hμ : μ.interior) (hν : ν.interior)
    (quiet : μ.QuietBound ν) (pressure : μ.PressureBound ν F L) :
    μ.ProfileBound ν := by
  obtain ⟨ρ,hρ,hr,hr'⟩ := μ.common_rate ν hμ hν
  apply μ.profileBound_of_fixed ν
  intro S hS
  obtain ⟨A,N,hquiet⟩ := quiet S hS
  refine ⟨Real.exp (2 * ρ), μ.budget ν S, ρ, (Real.exp_pos _).le, μ.budget_nonneg ν S,
    hρ, fun t ht => ?_⟩
  let η := min 1 (t / 16)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1 := min_le_left _ _
  have hηt : 16 * η ≤ t := by linarith only [show η ≤ t / 16 from min_le_right _ _]
  obtain ⟨threshold,M,hscale⟩ := pressure S hS η hη hη'
  obtain ⟨E,hE,cap⟩ := capped_exists
    (SlotLetter G.correctionBound × SlotLetter H.correctionBound)
    (Tag G.A S × Tag H.A S) hη hη' hηt (2 * μ.budget ν S) A threshold
  refine ⟨E,hE,max N M,?_⟩
  intro i j m hm hi hj hmesh fit fit' s
  let g : AtScale G H S i j m := ⟨hS,fast,fast',fit,fit'⟩
  exact μ.fixed_of_slots ν hc hρ.le hr hr' g s cap
    (hquiet i j m (by omega) (by omega) (by omega) g s)
    (hscale i j m (by omega) (by omega) (by omega) g s)

theorem profileBound_of_pressure (hc : Nat.Coprime p q)
    (fast : 3 * q ^ G.w ≤ p ^ G.h) (fast' : 3 * p ^ H.w ≤ q ^ H.h)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (pressure : μ.PressureBound ν F L) :
    μ.ProfileBound ν :=
  μ.profileBound ν hc fast fast' (μ.interior_of_centered hα) (ν.interior_of_centered hα')
    (μ.quietBound ν hc hα hα') pressure

/-- Centred schedules leave only the two positive fibre estimates and the
pressure estimate as analytic inputs to matched localisation. -/
theorem matched_of_pressure {r s : ℕ}
    (hc : Nat.Coprime p q) (x : G.A ∣ q ^ s) (y : H.A ∣ p ^ r)
    (fast : 3 * q ^ G.w ≤ p ^ G.h) (fast' : 3 * p ^ H.w ≤ q ^ H.h)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (fx : μ.FibreBound) (fy : ν.FibreBound)
    (pressure : μ.PressureBound ν F L) :
    MatchedEstimates p q r s :=
  matched x y fx fy (μ.inverseBound hc) (ν.inverseBound hc.symm)
    (μ.profileBound_of_pressure ν hc fast fast' hα hα' pressure)

end
end Erdos1110.GridAlphabet.Settings

end MajorArcsCoupled
