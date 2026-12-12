module

public import Erdos1110.Coupling
public import Erdos1110.Energy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section TwoStartCore

/-!
The upper count begins with a separated pair of paths. A small-diameter
core admits only four words per root pair. Balance controls the sum over
root pairs and a uniform perturbation costs at most a quarter.
-/

open Finset Real Erdos1110.Packing Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

section Separation

variable {Ω Α Λ : Type*} [Fintype Λ]
    {W V : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
    {x : ℕ → ℕ} {m i j K M : ℕ} {κ δ h σ : ℝ}

/-- Each element of Λ denotes a pair of entire root labels.
The error allowance is summed once over labels. -/
structure CoreData (Λ : Type*) [Fintype Λ] (v : Block Ω h σ) (W : Finset Ω)
    (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (i j : ℕ) (κ : ℝ) where
  label : Ω → Λ
  cost : Ω → Λ → ℝ
  err : Λ → ℝ
  nonneg : ∀ a ∈ W, ∀ r, 0 ≤ cost a r
  mass : ∀ a ∈ W, ∑ r, cost a r ≤ 1
  err_nonneg : ∀ r, 0 ≤ err r
  err_sum : ∑ r, err r ≤ 1/4
  root : ∀ a ∈ W, ∀ b ∈ W, label a = label b →
    v.left.SameRoot a b ∧ v.right.SameRoot a b
  decode : ∀ a ∈ W, ∀ b ∈ W, v.Match a b → Agrees c i j a b
  budget : ∀ a ∈ W, (∏ u ∈ Ico i j, w a u) ≤ cost a (label a)
  stable : ∀ a ∈ W, ∀ b ∈ W, Agrees c 0 i a b → |v.left.dif a b 0| < κ →
    |(cols v.left.P v.left.n:ℝ)*v.left.dif a b 0| < 1/2 ∧
    |(cols v.right.P v.right.n:ℝ)*v.right.dif a b 0| < 1/2 ∧
    ∀ r, cost b r ≤ cost a r + err r

namespace CoreData

variable {v : Block Ω h σ}

theorem weight_le_five (D : CoreData Λ v W c w i j κ) (hsub : V ⊆ W)
    (hpast : ∀ a ∈ V, ∀ b ∈ V, Agrees c 0 i a b)
    (hsep : Separated c i j V)
    (hdiam : ∀ a ∈ V, ∀ b ∈ V, |v.left.dif a b 0| < κ) :
    (∑ a ∈ V, ∏ u ∈ Ico i j, w a u) ≤ 5 := by
  rcases V.eq_empty_or_nonempty with hv | ⟨a₀,ha₀⟩
  · simp [hv]
  let key : Ω → Λ × (Fin 2 × Fin 2) := fun a => (D.label a,v.tag a)
  let top : Λ × (Fin 2 × Fin 2) → ℝ := fun r => D.cost a₀ r.1 + D.err r.1
  have hinj : Set.InjOn key (↑V : Set Ω) := by
    intro a ha b hb he
    obtain ⟨h₁,h₂⟩ := D.root a (hsub ha) b (hsub hb) (congrArg Prod.fst he)
    obtain ⟨hc,hc',_⟩ := D.stable a (hsub ha) b (hsub hb) (hpast a ha b hb) (hdiam a ha b hb)
    have htt : v.tag a = v.tag b := congrArg Prod.snd he
    exact hsep a ha b hb (D.decode a (hsub ha) b (hsub hb)
      ⟨v.left.same_code h₁ hc (congrArg Prod.fst htt),
       v.right.same_code h₂ hc' (congrArg Prod.snd htt)⟩)
  calc
    _ ≤ ∑ a ∈ V, top (key a) := by
      refine sum_le_sum fun a ha => (D.budget a (hsub ha)).trans ?_
      exact (D.stable a₀ (hsub ha₀) a (hsub ha)
        (hpast a₀ ha₀ a ha) (hdiam a₀ ha₀ a ha)).2.2 (D.label a)
    _ = ∑ r ∈ V.image key, top r := (sum_image hinj).symm
    _ ≤ ∑ r, top r := sum_le_univ_sum_of_nonneg fun r =>
      add_nonneg (D.nonneg a₀ (hsub ha₀) _) (D.err_nonneg _)
    _ = 4 * ((∑ r, D.cost a₀ r) + ∑ r, D.err r) := by
      rw [Fintype.sum_prod_type, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp [top]
      ring
    _ ≤ _ := by linarith only [D.mass a₀ (hsub ha₀),D.err_sum]

/-- Large positive core pressure forces two starts with the same earlier
symbols to have appreciably different states. -/
theorem separated (D : CoreData Λ v W c w i (i+K+1) κ)
    (hi : GoodCore x (mark W c w) m K M δ i)
    (hK : log 5 < ((K:ℝ)+1)*δ) (hW : W.Nonempty)
    (hw : ∀ a ∈ W, ∀ u < m, 0 < w a u ∧ w a u ≤ 1) :
    ∃ a ∈ W, ∃ b ∈ W, Agrees c 0 i a b ∧ κ ≤ |v.left.dif a b 0| := by
  have him : i+K+1 ≤ m := hi.1
  have hs := hi.2.2 (i+K+1) (by omega) him
  rw [show i+K+1-i = K+1 by omega, Nat.cast_add, Nat.cast_one] at hs
  by_contra! hn
  apply (hK.trans_le hs).not_ge
  apply mark_le_of_weight hW (fun a ha u hu => hw a ha u (hu.trans_le him)) (by omega)
  intro V hsub hpast hsep
  rw [exp_log (by positivity)]
  exact D.weight_le_five hsub hpast hsep
    (fun a ha b hb => hn a (hsub ha) b (hsub hb) (hpast a ha b hb))

end CoreData

end Separation

/-!
Counting finite lists of slope approximations. A common multiplicative
factor is harmless. A residue tag handles the bounded number of adjacent
slots with no change in the multiplicative grid.
-/

section Slopes

variable {D₀ k : ℕ} {σ : ℕ → ℝ}
    {B C d u v a b κ ε : ℝ} {S : Finset ℕ} {U V : Finset ℝ}

/-- Lower bound on distinct slopes in a physical window. -/
noncomputable def pitch (B C : ℝ) (t : ℕ) : ℝ :=
  exp (-B) * exp (-(C * B * (2*((t:ℝ)+1))))

/-- No division by a possibly small numerator is used in the count. -/
def Approx (U V : Finset ℝ) (a κ ε : ℝ) : Prop :=
  ∃ x : ↥U, ∃ y : ↥V, κ ≤ |x.val| ∧ |y.val-a*x.val| ≤ ε

theorem approx_of_pair (hκ : κ ≤ |d|) (hσ : 0 ≤ a) (hσ' : 1+a ≤ exp B)
    (hsmall : exp (B-(k:ℝ)) ≤ κ/2)
    (hu : u ∈ U) (hv : v ∈ V)
    (h₁ : |d-u| ≤ exp (B-(k:ℝ))) (h₂ : |a*d-v| ≤ exp (B-(k:ℝ))) :
    Approx U V a (κ/2) (exp (2*B-(k:ℝ))) := by
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_,?_⟩
  · change κ/2 ≤ |u|
    have hle := abs_sub_abs_le_abs_sub d u
    linarith
  · change |v-a*u| ≤ _
    calc
      _ = |a*(d-u) - (a*d-v)| := by ring_nf
      _ ≤ |a*(d-u)| + |a*d-v| := abs_sub _ _
      _ ≤ a*exp (B-(k:ℝ)) + exp (B-(k:ℝ)) := by
        rw [abs_mul,abs_of_nonneg hσ]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ hσ) h₂
      _ = (1+a)*exp (B-(k:ℝ)) := by ring
      _ ≤ exp B * exp (B-(k:ℝ)) :=
        mul_le_mul_of_nonneg_right hσ' (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf

theorem approximations_incompatible (hp : d ≤ |b-a|) (hκ : 0 ≤ κ)
    (hs : 2*ε < d*κ) (hu : κ ≤ |u|) (ha : |v-a*u| ≤ ε) (hb : |v-b*u| ≤ ε) :
    False := by
  have h := mul_le_mul hp hu hκ (abs_nonneg _)
  rw [← abs_mul, show (b-a)*u = (v-a*u) - (v-b*u) by ring] at h
  exact hs.not_ge (h.trans ((abs_sub _ _).trans
    ((add_le_add ha hb).trans_eq (two_mul ε).symm)))

theorem count_approximations {x : ℕ → ℕ} (hx : StrictMono x)
    (hκ : 0 ≤ κ) (hs : 2*ε < d*κ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → D₀ ≤ x j - x i → d ≤ |σ (x j) - σ (x i)|)
    (hap : ∀ i ∈ S, Approx U V (σ (x i)) κ ε) :
    S.card ≤ (D₀+1) * (U.card * V.card) := by
  have hchoices : ∀ i : ↥S, ∃ u : ↥U, ∃ v : ↥V,
      κ ≤ |u.val| ∧ |v.val - σ (x i.val)*u.val| ≤ ε :=
    fun i => hap i.val i.property
  choose f g hh using hchoices
  let key : ↥S → Fin (D₀+1) × ↥U × ↥V :=
    fun i => (⟨x i.val % (D₀+1), Nat.mod_lt _ (Nat.succ_pos _)⟩,f i,g i)
  have hlt (i j : ↥S) (hij : i.val < j.val) (he : key i = key j) : False := by
    have hmod : x i.val % (D₀+1) = x j.val % (D₀+1) := congrArg (fun z => z.1.val) he
    have hd : D₀+1 ∣ x j.val - x i.val := (Nat.modEq_iff_dvd' (hx hij).le).mp hmod
    have hD := Nat.le_of_dvd (Nat.sub_pos_of_lt (hx hij)) hd
    have hp := hsep i.val i.property j.val j.property hij (by omega)
    have hf : f i = f j := congrArg (fun z => z.2.1) he
    have hg : g i = g j := congrArg (fun z => z.2.2) he
    have h1 := hh i
    rw [hf,hg] at h1
    exact approximations_incompatible hp hκ hs h1.1 h1.2 (hh j).2
  have hinj : Function.Injective key := by
    intro i j he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hlt i j h he).elim
    · exact Subtype.ext h
    · exact (hlt j i h he.symm).elim
  simpa using Fintype.card_le_of_injective key hinj

/-- Explicit linear choice of lookahead for all dyadic bands. -/
theorem choose_lookahead (M : ℕ) (B C : ℝ) (hκ : 0 < κ) :
    ∃ R : ℕ, M ≤ R ∧ ∀ t : ℕ, exp (B-((R*(t+1):ℕ):ℝ)) ≤ κ/2 ∧
      2*exp (2*B-((R*(t+1):ℕ):ℝ)) < pitch B C t*(κ/2) := by
  obtain ⟨R,h⟩ := exists_nat_gt
    (max (M:ℝ) (|B-log (κ/2)| + |3*B+log 2-log (κ/2)| + |2*C*B|))
  obtain ⟨hm,hR⟩ := max_lt_iff.mp h
  refine ⟨R,by exact_mod_cast hm.le,?_⟩
  intro t
  have h1 : 1 ≤ (t:ℝ)+1 := by simp
  have h₂ : 0 < κ/2 := by positivity
  have h₃ := mul_lt_mul_of_pos_right hR (show 0 < (t:ℝ)+1 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h1 (abs_nonneg (B-log (κ/2)))
  have h₅ := mul_le_mul_of_nonneg_left h1 (abs_nonneg (3*B+log 2-log (κ/2)))
  have h₆ := mul_le_mul_of_nonneg_right (le_abs_self (2*C*B)) (show 0 ≤ (t:ℝ)+1 by positivity)
  push_cast
  constructor
  · apply (le_log_iff_exp_le h₂).mp
    linarith [le_abs_self (B-log (κ/2)),abs_nonneg (3*B+log 2-log (κ/2)),
      abs_nonneg (2*C*B),mul_nonneg (abs_nonneg (2*C*B)) (Nat.cast_nonneg (α:=ℝ) t)]
  · unfold pitch
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp,
      log_mul (by positivity) h₂.ne',log_mul (by positivity) (by positivity),
      log_exp,log_exp]
    linarith [le_abs_self (3*B+log 2-log (κ/2)),abs_nonneg (B-log (κ/2))]

end Slopes

end Erdos1110.TwoStart

end TwoStartCore

section CentresLabels

/-!
# Local mask labels and the aggregated correction

A single root lift simultaneously specifies the local product and its
residue class. This is enough for both the root packing and the summed
mask estimate.
-/

namespace Erdos1110.TwoStart

open Finset
noncomputable section

variable {P : ℕ → ℕ} {Q n : ℕ} {a b : Trace P Q n}

/-- Clearing the root denominator in the final local phase. -/
def Trace.Lift (a : Trace P Q n) (r : ZMod (Q^n)) : Prop :=
  ∃ l : ℤ, (cols P n : ℝ) * (a.z 0 + r.val) = (Q : ℝ)^n * (a.z n + l)

/-- The same root label implies the same aggregate modulo the entire
row product, even for the empty block. -/
theorem Trace.Lift.residue {r : ZMod (Q^n)} (ha : a.Lift r) (hb : b.Lift r) :
    (Q : ℤ)^n ∣ agg P Q b.b n - agg P Q a.b n := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨j - i, ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub,
    ← a.expand le_rfl, ← b.expand le_rfl]
  linarith only [hi, hj]

namespace SlotModel

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C : Ω → ℕ → Α}
  {T : ℕ} {B : ℝ} {slope : ℕ → ℝ} (m : SlotModel W C T B slope)

/-- The two fixed masks on physical transitions realize the observed
weights on every subinterval, with a common pair of root labels. -/
def Labels (w : Ω → ℕ → ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ t k : ℕ, ∀ ht : t+k ≤ T,
    ∃ root : Ω → ZMod (m.L.Q ^ m.L.run t k) × ZMod (m.R.Q ^ m.R.run t k),
      (∀ a b, root a = root b →
        (m.block t k ht).left.SameRoot a b ∧ (m.block t k ht).right.SameRoot a b) ∧
      (∀ a, (∏ i ∈ Ico t (t+k), w a i) =
        (∏ i ∈ range (m.L.run t k), f (phase (m.L.shift t) m.L.Q
          ((m.left a).z (m.L.cut t)) (root a).1.val i)) *
        (∏ i ∈ range (m.R.run t k), g (phase (m.R.shift t) m.R.Q
          ((m.right a).z (m.R.cut t)) (root a).2.val i)))

theorem Labels.restrict {V : Finset Ω} {w : Ω → ℕ → ℝ} {f g : ℝ → ℝ}
    (h : m.Labels w f g) (hV : V ⊆ W) : (m.restrict hV).Labels w f g :=
  fun t k ht => h t k ht

/-- A lift for the observed product of one tape on every subinterval. -/
def TapeWeights (v : Tape) (z : Ω → v.Path T) (w : Ω → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t k : ℕ, ∀ ht : t+k ≤ T, ∀ a : Ω,
    ∃ r : ZMod (v.Q ^ v.run t k), (v.slice (z a) t k ht).Lift r ∧
      (∏ i ∈ Ico t (t+k), w a i) =
        ∏ i ∈ range (v.run t k), f (phase (v.shift t) v.Q
          ((z a).z (v.cut t)) r.val i)

theorem labels_of_wings {w w' : Ω → ℕ → ℝ} {f g : ℝ → ℝ}
    (hl : TapeWeights m.L m.left w f) (hr : TapeWeights m.R m.right w' g) :
    m.Labels (fun a t => w a t * w' a t) f g := by
  intro t k ht
  choose u hu wu using hl t k ht
  choose v hv wv using hr t k ht
  refine ⟨fun a => (u a, v a), ?_, ?_⟩
  · intro a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₃ := hu b
    have h₄ := hv b
    rw [← h₁] at h₃
    rw [← h₂] at h₄
    exact ⟨(hu a).residue h₃, (hv a).residue h₄⟩
  · intro a
    rw [prod_mul_distrib, wu a, wv a]

end SlotModel
end
end Erdos1110.TwoStart

end CentresLabels

section MaskBlock

/-! A physical block determines one normalised root, with no multiplicity
at intermediate steps. The same root gives the total mask and the
congruence at the right endpoint. -/

namespace Erdos1110
open Finset ZMod
noncomputable section

namespace Mask

/-- One representative works simultaneously at every smaller precision. -/
theorem root_lift (Q n : ℕ) [NeZero Q] {v z : ℝ}
    (h : ∃ a : ℤ, v = z + a) :
    ∃ r : ZMod (Q^n), ∀ j ≤ n, ∀ (u : ℕ) (x : ℝ), v * u = (Q:ℝ)^j * x →
      ∃ b : ℤ, (z + r.val) * u = (Q:ℝ)^j * (x + b) := by
  obtain ⟨a,rfl⟩ := h
  let r : ZMod (Q^n) := a
  have hz : (((r.val:ℤ)-a:ℤ) : ZMod (Q^n)) = 0 := by
    rw [Int.cast_sub,Int.cast_natCast,natCast_zmod_val]
    exact sub_self _
  obtain ⟨d,hd⟩ := (CharP.intCast_eq_zero_iff (ZMod (Q^n)) (Q^n) _).mp hz
  have he : (r.val:ℝ) - a = (Q:ℝ)^n * d := by exact_mod_cast hd
  refine ⟨r,?_⟩
  intro j hj u x hx
  refine ⟨(Q:ℤ)^(n-j) * d * u,?_⟩
  push_cast
  rw [mul_add,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hj,← hx,← he]
  ring

end Mask

namespace GridAlphabet

variable {p q m n k ℓ T C : ℕ} (G : GridAlphabet p q)

def rawState (n : ℕ) (t : Finset ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  ((G.expanding n t).mult i : ℝ) * ((q^G.w:ℕ):ℝ)^(2*n-i) * x

theorem rawState_phase (t : Finset ℕ) (x : ℝ) {i : ℕ} (hi : i < 2*n) :
    G.rawState n t x i = ((q^G.w:ℕ):ℝ) * (G.A * G.phase n t x i) := by
  change ((G.A * G.R t i:ℕ):ℝ) * ((q^G.w:ℕ):ℝ)^(2*n-i) * x = _
  rw [phase,Nat.cast_mul,show 2*n-i = (2*n-1-i)+1 by omega,pow_succ]
  ring

theorem rawState_step (t : Finset ℕ) (x : ℝ) {i : ℕ} (hi : i < 2*n) :
    G.rawState n t x i * (G.expanding n t).P i =
      ((q^G.w:ℕ):ℝ) * G.rawState n t x (i+1) := by
  rw [rawState,rawState,GridWing.mult,GridWing.mult,(G.expanding n t).step i hi]
  rw [show 2*n-i = (2*n-(i+1))+1 by omega,pow_succ]
  simp only [Nat.cast_mul]
  ring

theorem rawState_shift (t : Finset ℕ) (x : ℝ) (hk : k+ℓ ≤ 2*n)
    (P : ℕ → ℕ) (hP : ∀ i < ℓ, P i = (G.expanding n t).P (k+i))
    (i : ℕ) (hi : i ≤ ℓ) :
    G.rawState n t x k * TwoStart.cols P i =
      ((q^G.w:ℕ):ℝ)^i * G.rawState n t x (k+i) := by
  induction i with
  | zero => simp [TwoStart.cols]
  | succ i ih =>
    rw [TwoStart.cols,Nat.cast_mul,mul_comm (P i:ℝ),← mul_assoc,
      ih (by omega),mul_assoc,hP i hi,G.rawState_step t x (by omega),
      ← mul_assoc,← pow_succ,Nat.add_assoc k i 1]

namespace Settings

variable {G} (μ : Settings G)

theorem rawState_eq (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) (i : ℕ) :
    ∃ b : ℤ, G.rawState n t (angle j u) i = μ.state j u t i + b := rep_eq

theorem slotWeight_lift (F : G.Flip) (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ)
    (d : Drift (2*n) T C) {a b : ℕ} (hab : a ≤ b)
    (P : ℕ → ℕ)
    (hP : ∀ i < d.cut b - d.cut a, P i = (G.expanding n t).P (d.cut a + i)) :
    ∃ r : ZMod ((q^G.w)^(d.cut b - d.cut a)),
      (∏ l ∈ Ico a b, G.slotWeight F t (angle j u) d l) =
        (∏ i ∈ range (d.cut b - d.cut a), (G.labelFlip F).star
          (TwoStart.phase P (q^G.w) (μ.state j u t (d.cut a)) r.val i)) ∧
      ∃ l : ℤ, (TwoStart.cols P (d.cut b - d.cut a) : ℝ) *
          (μ.state j u t (d.cut a) + r.val) =
        ((q^G.w:ℕ):ℝ)^(d.cut b - d.cut a) * (μ.state j u t (d.cut b) + l) := by

  let ℓ := d.cut b - d.cut a
  have hq : 0 < q^G.w := Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  let : NeZero (q^G.w) := ⟨hq.ne'⟩
  have he : d.cut a + ℓ = d.cut b := Nat.add_sub_of_le (d.cut_mono hab)
  have hℓ : d.cut a + ℓ ≤ 2*n := he.trans_le (d.cut_le b)
  have shift := G.rawState_shift t (angle j u) hℓ P hP
  obtain ⟨r,hr⟩ := Mask.root_lift (q^G.w) ℓ (μ.rawState_eq j u t (d.cut a))
  refine ⟨r,?_,?_⟩
  · rw [G.slotWeight_Ico,prod_Ico_eq_prod_range]
    refine prod_congr rfl fun i hi => ?_
    have hi' : i < ℓ := mem_range.mp hi
    have h₀ := shift i hi'.le
    rw [G.rawState_phase t (angle j u) (i := d.cut a+i) (by omega),
      ← mul_assoc,← pow_succ] at h₀
    obtain ⟨l,hl⟩ := hr (i+1) hi' (TwoStart.cols P i) _ h₀
    have ht : TwoStart.phase P (q^G.w) (μ.state j u t (d.cut a)) r.val i =
        G.A * G.phase n t (angle j u) (d.cut a + i) + l := by
      rw [TwoStart.phase,hl,mul_div_cancel_left₀ _ (by positivity)]
    rw [G.normal_star,ht,GridLaw.Switch.star_period]

  · obtain ⟨l,hl⟩ := hr ℓ le_rfl (TwoStart.cols P ℓ) _ (shift ℓ le_rfl)
    obtain ⟨v,hv⟩ := μ.rawState_eq j u t (d.cut b)
    refine ⟨v+l,?_⟩
    rw [he,hv] at hl
    rw [mul_comm (TwoStart.cols P (d.cut b - d.cut a) : ℝ),Int.cast_add,← add_assoc]
    exact hl

end Settings
end GridAlphabet
end
end Erdos1110

end MaskBlock

section CentresRoot

/-!
# Root labels for every subinterval of the physical slot model

The point of the tape identities is that the same local lift accounts
for the physical mask product and for the aggregate of the corrections.
No independent root choice is made in the two estimates.
-/

namespace Erdos1110.GridAlphabet.Settings

open Inverse TwoStart Finset
noncomputable section

variable {p q m n i j T C S : ℕ} {G : GridAlphabet p q} {H : GridAlphabet q p}
variable (μ : Settings G)

/-- Transport the root lift through the row and length identifications
of one tape segment. -/
private theorem trace_lift (F : G.Flip) (a : ZMod m) (b : ZMod (G.B n)) (s : Finset ℕ)
    (d : Drift (2*n) T C) {t u : ℕ} (htu : t ≤ u)
    {Q r : ℕ} {P : ℕ → ℕ} (z : Trace P Q r) (hQ : Q = q ^ G.w)
    (hr : r = d.cut u - d.cut t)
    (hP : ∀ j < r, P j = (G.expanding n s).P (d.cut t + j))
    (hz : z.z 0 = μ.state a b s (d.cut t))
    (hz' : z.z r = μ.state a b s (d.cut u)) :
    ∃ l : ZMod (Q^r), z.Lift l ∧
      (∏ v ∈ Ico t u, G.slotWeight F s (angle a b) d v) =
        ∏ j ∈ range r, (G.flipAs F hQ).star (TwoStart.phase P Q (z.z 0) l.val j) := by
  subst Q r
  obtain ⟨l, hw, hl⟩ := μ.slotWeight_lift F a b s d htu _ hP
  refine ⟨l, ?_, ?_⟩
  · rw [Trace.Lift, hz, hz']
    exact hl
  · simpa only [star_flipAs, hz] using hw

private theorem tape_weights {Ω : Type*} (F : G.Flip) (s : Finset ℕ)
    (d : Drift (2*n) T C) (x : Ω → ZMod m × ZMod (G.B n))
    (v : Tape) (z : Ω → v.Path T) (hQ : v.Q = q^G.w)
    (hc : v.cut = d.cut) (hP : ∀ j < 2*n, v.P j = (G.expanding n s).P j)
    (hz : ∀ a j, j ≤ 2*n → (z a).z j = μ.state (x a).1 (x a).2 s j) :
    SlotModel.TapeWeights v z
      (fun a => G.slotWeight F s (angle (x a).1 (x a).2) d) (G.flipAs F hQ).star := by
  intro t k ht a
  have hr : v.run t k = d.cut (t+k) - d.cut t := by rw [Tape.run, hc]
  have hcol (j : ℕ) (hj : j < v.run t k) :
      v.shift t j = (G.expanding n s).P (d.cut t + j) := by
    rw [Tape.shift, hc]
    apply hP
    rw [hr] at hj
    have := d.cut_le (t+k)
    omega
  have h0 : (v.slice (z a) t k ht).z 0 = μ.state (x a).1 (x a).2 s (d.cut t) := by
    rw [v.slice_start, congrFun hc t]
    exact hz a _ (d.cut_le _)
  have hend : (v.slice (z a) t k ht).z (v.run t k) =
      μ.state (x a).1 (x a).2 s (d.cut (t+k)) := by
    change (z a).z (v.cut t + v.run t k) = _
    rw [v.end_run, congrFun hc (t+k)]
    exact hz a _ (d.cut_le _)
  obtain ⟨r, hl, hw⟩ := μ.trace_lift F (x a).1 (x a).2 s d (Nat.le_add_right t k)
    (v.slice (z a) t k ht) hQ hr hcol h0 hend
  rw [v.slice_start] at hw
  exact ⟨r, hl, hw⟩

variable {μ} {ν : Settings H} [NeZero p] [NeZero q] [NeZero m]
variable {g : AtScale G H S i j m} {s : ProfilePair i j}
  {l : GridPath.Tag G.A S × GridPath.Tag H.A S}

namespace PhysicalModel

variable (M : μ.PhysicalModel ν g s l)

theorem labels (F : G.Flip) (L : H.Flip) :
    M.model.Labels (pairWeight F L s (g.left s) (g.right s))
      (G.flipAs F M.left_base).star (H.flipAs L M.right_base).star :=
  M.model.labels_of_wings
    (μ.tape_weights F s.1 (g.left s) (leftLabels G H i j m) M.model.L M.model.left
      M.left_base M.left_cut M.left_column M.left_z)
    (ν.tape_weights L s.2 (g.right s) (rightLabels G H i j m) M.model.R M.model.right
      M.right_base M.right_cut M.right_column M.right_z)

theorem coprime (hc : Nat.Coprime p q) : Nat.Coprime M.model.L.Q M.model.R.Q := by
  rw [M.left_base, M.right_base]
  exact hc.symm.pow _ _

theorem left_balanced : G.normal.Balanced 1 M.model.L.Q := by
  rw [M.left_base]
  exact G.normal_balanced

theorem right_balanced : H.normal.Balanced 1 M.model.R.Q := by
  rw [M.right_base]
  exact H.normal_balanced

theorem left_large (u : ℕ) (hu : u < M.model.L.cut (gridHorizon m)) :
    M.model.L.Q < M.model.L.P u := by
  rw [M.left_cut, Drift.cut_top] at hu
  rw [M.left_base, M.left_column u hu]
  exact G.columns_expand s.1 _ hu

theorem right_large (u : ℕ) (hu : u < M.model.R.cut (gridHorizon m)) :
    M.model.R.Q < M.model.R.P u := by
  rw [M.right_cut, Drift.cut_top] at hu
  rw [M.right_base, M.right_column u hu]
  exact H.columns_expand s.2 _ hu

theorem left_fast (u : ℕ) (hu : u < M.model.L.cut (gridHorizon m)) :
    2 * M.model.L.Q ≤ M.model.L.P u := by
  rw [M.left_cut, Drift.cut_top] at hu
  rw [M.left_base, M.left_column u hu]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide)).trans
    (g.fast.trans (Nat.pow_le_pow_right G.hp.le (G.small_height s.1 u)))

theorem right_fast (u : ℕ) (hu : u < M.model.R.cut (gridHorizon m)) :
    2 * M.model.R.Q ≤ M.model.R.P u := by
  rw [M.right_cut, Drift.cut_top] at hu
  rw [M.right_base, M.right_column u hu]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide)).trans
    (g.fast'.trans (Nat.pow_le_pow_right H.hp.le (H.small_height s.2 u)))

theorem left_digits (u : ℕ) (hu : u < M.model.L.cut (gridHorizon m))
    (d : ℕ) (hd : d ∈ G.normal.outcomes) : d ≤ M.model.L.P u := by
  rw [M.left_cut, Drift.cut_top] at hu
  rw [M.left_column u hu]
  exact (G.normal_digit_bound d hd).trans (Nat.pow_le_pow_right G.hp.le (G.small_height s.1 u))

theorem right_digits (u : ℕ) (hu : u < M.model.R.cut (gridHorizon m))
    (d : ℕ) (hd : d ∈ H.normal.outcomes) : d ≤ M.model.R.P u := by
  rw [M.right_cut, Drift.cut_top] at hu
  rw [M.right_column u hu]
  exact (H.normal_digit_bound d hd).trans (Nat.pow_le_pow_right H.hp.le (H.small_height s.2 u))

end PhysicalModel

theorem pairWeight_bounds (F : G.Flip) (L : H.Flip) (k : G.pairedGrid H i j m) (t : ℕ) :
    0 ≤ pairWeight F L s (g.left s) (g.right s) k t ∧
      pairWeight F L s (g.left s) (g.right s) k t ≤ 1 := by
  let x := gridLabels m (G.B i) (H.B j) k
  have h₁ := G.slotWeight_nonneg F s.1 (angle x.1 x.2.1) (g.left s) t
  have h₂ := H.slotWeight_nonneg L s.2 (angle x.1 x.2.2) (g.right s) t
  have h₃ := G.slotWeight_le_one F s.1 (angle x.1 x.2.1) (g.left s) t
  have h₄ := H.slotWeight_le_one L s.2 (angle x.1 x.2.2) (g.right s) t
  exact ⟨mul_nonneg h₁ h₂, (mul_le_of_le_one_right h₁ h₄).trans h₃⟩

end
end Erdos1110.GridAlphabet.Settings

end CentresRoot

section CentresTrial

/-!
# A common population of physical candidate lists

The schedules, horizon, filter, candidate ranks and prefix may vary.
Holding only the two menus and the scale factor fixed lets us select
a single pair of admissible scales for all these finite tests.
-/

namespace Erdos1110.GridAlphabet.Settings

open Finset Inverse TwoStart Extraction Packing
noncomputable section

variable {p q i j m S : ℕ} [NeZero p] [NeZero q]
  {G : GridAlphabet p q} {H : GridAlphabet q p}

abbrev Letters (G : GridAlphabet p q) (H : GridAlphabet q p) :=
  SlotLetter G.correctionBound × SlotLetter H.correctionBound

structure Trial (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip)
    (S i j m : ℕ) [NeZero m] where
  g : AtScale G H S i j m
  s : ProfilePair i j
  l : GridPath.Tag G.A S × GridPath.Tag H.A S
  M : μ.PhysicalModel ν g s l
  V : Finset (G.pairedGrid H i j m)
  subset : V ⊆ active (μ.fibre ν s S l)
    (pairWeight F L s (g.left s) (g.right s)) (gridHorizon m)
  nonempty : V.Nonempty
  X : Finset ℕ
  lo : ℕ
  frame : Extraction.Framed V (flag (μ.symbols ν s (g.left s) (g.right s))) X lo (gridHorizon m)

variable {μ : Settings G} {ν : Settings H} {F : G.Flip} {L : H.Flip}

namespace Trial

variable [NeZero m] (d : Trial μ ν F L S i j m)

def sym : G.pairedGrid H i j m → ℕ → Letters G H :=
  μ.symbols ν d.s (d.g.left d.s) (d.g.right d.s)

def wt : G.pairedGrid H i j m → ℕ → ℝ :=
  pairWeight F L d.s (d.g.left d.s) (d.g.right d.s)

def code := candidateCode (flag d.sym) d.X

def mass := candidateWeight d.wt d.X

def x := sortedPositions d.X

theorem inside (u : ℕ) (hu : u < d.X.card) : d.x u ≤ gridHorizon m :=
  (d.frame.inside _ (sortedPositions_mem hu)).2.le

theorem positive (a : G.pairedGrid H i j m) (ha : a ∈ d.V) (t : ℕ) (ht : t < gridHorizon m) :
    0 < d.wt a t ∧ d.wt a t ≤ 1 :=
  ⟨(mem_filter.mp (d.subset ha)).2 t ht,
    (pairWeight_bounds (g := d.g) (s := d.s) F L a t).2⟩

theorem mass_bounds (a : G.pairedGrid H i j m) (ha : a ∈ d.V) (r : ℕ) (hr : r < d.X.card) :
    0 < d.mass a r ∧ d.mass a r ≤ 1 :=
  candidateWeight_valid (d.positive a ha) (fun t ht => (d.frame.inside t ht).2) hr

theorem sub : d.V ⊆ μ.fibre ν d.s S d.l :=
  d.subset.trans (active_subset _ _ _)

def tape : SlotModel d.V d.sym (gridHorizon m) (G.slotBound H S) d.M.slope :=
  d.M.model.restrict d.sub

theorem labels : d.tape.Labels d.wt
    (G.flipAs F d.M.left_base).star (H.flipAs L d.M.right_base).star :=
  SlotModel.Labels.restrict d.M.model (d.M.labels F L) d.sub

end Trial

/-- The sparse alternative is supplied uniformly at all trials. -/
def Frames (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip)
    (S C : ℕ) (η δ : ℝ) : Prop :=
  ∀ i j m, ∀ [NeZero m], ∀ d : Trial μ ν F L S i j m,
    Island.Framed d.V d.code d.x d.X.card C η δ

/-- A fixed pair of scale and threshold works on every dense subinterval
of every trial in this family. -/
def DenseTests (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip)
    (S : ℕ) (δ K' : ℝ) (r U : ℕ) : Prop :=
  ∀ i j m, ∀ [NeZero m], ∀ d : Trial μ ν F L S i j m,
    Island.DenseAt d.V d.code d.mass d.x d.X.card r U δ K'

/-- A uniform raw pressure bound on slot intervals of fixed length. -/
def LocalTests (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip)
    (S H₀ : ℕ) (η : ℝ) : Prop :=
  ∀ i j m, ∀ [NeZero m], ∀ d : Trial μ ν F L S i j m,
    ∀ t, t + H₀ ≤ gridHorizon m →
      LocalBound d.V d.sym d.wt t (t+H₀) (Real.exp (η*H₀))

/-- At each fixed rate a single threshold works for all physical grids. -/
def SinglePressure (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip) : Prop :=
  ∀ S : ℕ, 0 < S → ∀ κ R : ℝ, 0 < κ → 0 ≤ R → ∃ B : ℕ,
    ∀ i j m : ℕ, ∀ [NeZero m], ∀ (g : AtScale G H S i j m) (s : ProfilePair i j) l,
    SlotPressure (μ.symbols ν s (g.left s) (g.right s))
      (pairWeight F L s (g.left s) (g.right s))
      (active (μ.fibre ν s S l) (pairWeight F L s (g.left s) (g.right s)) (gridHorizon m))
      (gridHorizon m) κ R B

theorem SinglePressure.pressureBound (h : μ.SinglePressure ν F L) : μ.PressureBound ν F L := by
  intro S hS η hη _
  have test (M : ℕ) (hm : 0 < M) :=
    h S hS (η / ↑(M*M : ℕ)) (Real.log (1 + ↑(M*M : ℕ)) + alphabet (Letters G H))
      (by positivity)
      (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
        (alphabet_nonneg _))
  refine ⟨fun M => if h : 0 < M then (test M h).choose else 0, 0, ?_⟩
  intro i j m _ _ _ _ g s l M hM
  simp only [dite_eq_left hM]
  exact (test M hM).choose_spec i j m g s l

end
end Erdos1110.GridAlphabet.Settings

end CentresTrial

section PackingSamplesRate

/-!
All constants in the local pressure estimate can be taken uniformly over
blocks with the same elementary size bounds. The polynomial losses from
the mesh count and the dyadic decomposition are quadratic in the length.
-/

open Real

namespace Erdos1110.Packing

noncomputable section

def meshFactor (A : ℝ) := (A*A+1) * (1 + 4*(1+(2*A)^2)*(A+4)*8*A*A)

variable {A E L V h x : ℝ} {m D K M n₁ n₂ : ℕ}

theorem meshFactor_pos (hA : 0 ≤ A) : 0 < meshFactor A := by
  unfold meshFactor
  positivity

/-- The mesh count and the dyadic decomposition each contribute one
linear factor to the cost. E is an upper bound on the averaged energy. -/
theorem mesh_bound_quadratic (hA : 0 ≤ A) (hE : 1 ≤ E) (hx : 1 ≤ x)
    (hL : 0 < L) (hV : 0 ≤ V) (hh : 0 ≤ h)
    (hm : (m:ℝ) ≤ A*L) (hv : V ≤ A*L)
    (hD : L*(D*h) ≤ A) (hK : (K:ℝ) ≤ A)
    (hn : (n₁:ℝ) + n₂ ≤ A*x) (hM : (M:ℝ)+1 ≤ A*x) :
    ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) * (1 + 4*(1+(2*V/L)^2)*(m+4*L)*
      (8*(D*h)*((M:ℝ)+1)*E)) ≤ meshFactor A * x^2 * E := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hn' : ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) ≤ (A*A+1)*x := by
    push_cast
    linarith only [mul_le_mul hK hn (by positivity) hA,hx]
  have hv' : 2*V/L ≤ 2*A := (div_le_iff₀ hL).mpr (by linarith only [hv])
  have hi : 4*(1+(2*V/L)^2) ≤ 4*(1+(2*A)^2) := by
    linarith only [pow_le_pow_left₀ (by positivity) hv' 2]
  have hm' : (m:ℝ)+4*L ≤ (A+4)*L := by linarith only [hm]
  have hL' : (m+4*L)*(D*h) ≤ (A+4)*A := by
    calc
      _ ≤ (A+4)*L*(D*h) := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by positivity)
  have hd : 4*(1+(2*V/L)^2)*(m+4*L)*(8*(D*h)*((M:ℝ)+1)*E) ≤
      4*(1+(2*A)^2)*(A+4)*8*A*A*x*E := by
    calc
      _ = 4*(1+(2*V/L)^2)*((m+4*L)*(D*h))*8*((M:ℝ)+1)*E := by ring
      _ ≤ 4*(1+(2*A)^2)*((A+4)*A)*8*(A*x)*E := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hi hL' (by positivity)
            (by positivity)) (by positivity)) hM (by positivity) (by positivity))
          (by positivity)
      _ = _ := by ring
  have hb := add_le_add (one_le_mul_of_one_le_of_one_le hx hE) hd
  refine (mul_le_mul hn' hb (by positivity) (by positivity)).trans_eq ?_
  unfold meshFactor
  ring

end

end Erdos1110.Packing

end PackingSamplesRate

section PackingSamplesSublinear

/-!
For the island argument it suffices that the logarithm of the averaged
energy is at most an arbitrarily small multiple of the length H. The
constant A may depend on that multiple.
-/

open Real Filter

namespace Erdos1110.Packing

/-- The fixed mesh losses are sublinear in the logarithm. -/
theorem mesh_bound_sublinear {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ {m D K M n₁ n₂ : ℕ} {L V h : ℝ},
      0 < L → 0 ≤ V → 0 ≤ h → (m:ℝ) ≤ A*L → V ≤ A*L →
      L*(D*h) ≤ A → (K:ℝ) ≤ A → (n₁:ℝ)+n₂ ≤ A*(1+(H:ℝ)) →
      (M:ℝ)+1 ≤ A*(1+(H:ℝ)) →
      ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) * (1 + 4*(1+(2*V/L)^2)*(m+4*L)*
        (8*(D*h)*((M:ℝ)+1)*exp (η/2*H))) ≤ exp (η*H) := by
  have hF := meshFactor_pos hA
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (24 * meshFactor A / (η/2)^3), tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)]
    with H hlarge hH
  intro m D K M n₁ n₂ L V h hL hV hh hm hv hD hK hn hM
  have hE := Real.one_le_exp (show 0 ≤ η/2*H by positivity)
  refine (mesh_bound_quadratic hA hE (by simp : 1 ≤ 1+(H:ℝ))
    hL hV hh hm hv hD hK hn hM).trans ?_
  have habs : meshFactor A * (1+(H:ℝ))^2 ≤ exp (η/2*H) := by
    have cubic := Real.pow_div_factorial_le_exp (η/2*H) (by positivity) 3
    norm_num [Nat.factorial] at cubic
    have hs : 1+(H:ℝ) ≤ 2*H := by linarith only [hH]
    have ht := (div_le_iff₀ (by positivity)).mp hlarge
    linarith only [cubic,mul_le_mul_of_nonneg_right ht (sq_nonneg (H:ℝ)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hF.le]
  refine (mul_le_mul_of_nonneg_right habs (exp_pos _).le).trans_eq ?_
  rw [← exp_add, show η/2*H + η/2*H = η*H by ring]

end Erdos1110.Packing

end PackingSamplesSublinear

section PackingSlotScale

/-!
Uniform mesh choices from the physical slot profile. The two factors
of expansion at the end of the block determine the final slope.
-/

open Real Finset Filter

namespace Erdos1110.TwoStart

noncomputable section

variable {T t H : ℕ} {B : ℝ}

namespace Tape

variable (v : Tape)

def gain (t H : ℕ) := (cols (v.shift t) (v.run t H):ℝ) / (v.Q:ℝ)^v.run t H

theorem gain_pos (t H : ℕ) : 0 < v.gain t H := by
  have hq := v.hq
  have hp : 0 < cols (v.shift t) (v.run t H) := cols_pos (fun _ _ => v.hp _)
  unfold gain
  positivity

theorem gain_bounds (a : v.Admissible T B) (e : v.Expansion T B) (ht : t+H ≤ T) :
    exp ((H:ℝ)-B) ≤ v.gain t H ∧ v.gain t H ≤ exp (B+H) := by
  have hq := v.hq
  refine ⟨?_,by rw [gain,div_le_iff₀ (by positivity)]; exact e t H ht⟩
  have h : (v.gain t H)⁻¹ ≤ exp (B-(H:ℝ)) := by
    rw [gain,inv_div]
    exact a.drift t H ht
  rw [show (H:ℝ)-B = -(B-(H:ℝ)) by ring,exp_neg]
  have hl := (inv_le_inv₀ (exp_pos (B-H)) (inv_pos.mpr (v.gain_pos t H))).mpr h
  rwa [inv_inv] at hl

theorem local_index (ht : t+H ≤ T) {i : ℕ} (hi : i < v.run t H) :
    v.cut t + i < v.cut T := by
  have h := v.mono ht
  rw [← v.end_run] at h
  omega

theorem run_le_length {p A : ℕ} (h : v.Budget T p A 1) (ht : t+H ≤ T) :
    v.run t H ≤ H := by
  induction H with
  | zero => simp [run]
  | succ H ih =>
    have hi := ih (by omega)
    have hs := h.steps (t+H) (by omega)
    unfold run at *
    rw [Nat.add_assoc] at hs
    omega

end Tape

namespace SlotModel

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C : Ω → ℕ → Α}
    {slope : ℕ → ℝ} (m : SlotModel W C T B slope)

def finalSlope (t H : ℕ) := slope t * m.R.gain t H / m.L.gain t H

theorem finalSlope_bounds (eL : m.L.Expansion T B) (eR : m.R.Expansion T B)
    (ht : t+H ≤ T) :
    0 ≤ m.finalSlope t H ∧ m.finalSlope t H ≤ exp (3*B) := by
  obtain ⟨_,_,hl,hr⟩ := m.speed_bounds (show t ≤ T by omega)
  have hs := (exp_pos _).trans_le hl
  have hL := m.L.gain_pos t H
  have hR := m.R.gain_pos t H
  unfold finalSlope
  refine ⟨by positivity, (div_le_iff₀ hL).mpr ?_⟩
  calc
    _ ≤ exp B * exp (B+H) :=
      mul_le_mul hr (m.R.gain_bounds m.right_ok eR ht).2 hR.le (exp_pos _).le
    _ = exp (3*B) * exp ((H:ℝ)-B) := by rw [← exp_add,← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (m.L.gain_bounds m.left_ok eL ht).1 (exp_pos _).le

end SlotModel

end

end Erdos1110.TwoStart

namespace Erdos1110.Packing

private theorem dyadic_majorant (x : ℝ) : ∃ n : ℕ, x ≤ (2:ℝ)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact ⟨n,hn.le.trans (by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le)⟩

/-- A linear number of dyadic bands covers a frequency cap of order
the exponential of the length. -/
theorem mesh_bands (Z : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H : ℕ, ∃ M : ℕ,
      2*(1+2*(Z*exp H)) ≤ (2:ℝ)^M ∧ (M:ℝ)+1 ≤ D*(1+(H:ℝ)) := by
  obtain ⟨a,ha⟩ := dyadic_majorant (2*(1+2*Z))
  obtain ⟨b,hb⟩ := dyadic_majorant (exp 1)
  refine ⟨(a:ℝ)+b+1,by positivity,fun H => ⟨a+b*H,?_,?_⟩⟩
  · have h₁ : 1 ≤ exp H := one_le_exp_iff.mpr (Nat.cast_nonneg _)
    have h₂ : exp H ≤ ((2:ℝ)^b)^H := by
      rw [show exp H = (exp 1)^H by rw [← exp_nat_mul,mul_one]]
      exact pow_le_pow_left₀ (exp_pos _).le hb H
    rw [pow_add,pow_mul]
    exact (show 2*(1+2*(Z*exp H)) ≤ 2*(1+2*Z)*exp H by
      linarith only [h₁]).trans (mul_le_mul ha h₂ (exp_pos _).le (by positivity))
  · push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) b,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg H)]

/-- Choose the mesh multiplicity K independently of the cut and the
number of dyadic bands M independently of both wing lengths. -/
theorem physical_mesh {Z η : ℝ} (hZ : 0 ≤ Z) (hη : 0 < η) (B A : ℝ) :
    ∃ K : ℕ, exp (B+B) ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∃ M : ℕ,
      2*(1+2*(Z*exp H)) ≤ (2:ℝ)^M ∧
      ∀ {n₁ n₂ : ℕ} {h : ℝ}, 0 < h → exp H*h ≤ A →
      n₁ ≤ H → n₂ ≤ H →
      ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) *
        (1 + 4*(1+(2*(Z*exp H)/exp H)^2)*(⌈exp H⌉₊+4*exp H)*
          (8*((1:ℕ)*h)*((M:ℝ)+1)*exp (η/2*H))) ≤ exp (η*H) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (exp (B+B))
  obtain ⟨D,_,hD⟩ := mesh_bands Z
  let Y := max 2 (max Z (max A (max (K:ℝ) D)))
  have cap : Y ≤ Y := le_rfl
  simp only [Y,max_le_iff] at cap
  obtain ⟨h₂,hZY,hAY,hKY,hDY⟩ := cap
  refine ⟨K,hK.le,?_⟩
  filter_upwards [mesh_bound_sublinear (show 0 ≤ Y from hZ.trans hZY) hη] with H est
  obtain ⟨M,hM,hM'⟩ := hD H
  refine ⟨M,hM,?_⟩
  intro n₁ n₂ h hh hhi hn₁ hn₂
  have hYH : 0 ≤ 1+(H:ℝ) := by positivity
  refine est (exp_pos _) (by positivity : 0 ≤ Z*exp H) hh.le ?_
    (mul_le_mul_of_nonneg_right hZY (exp_pos _).le) ?_ hKY ?_
    (hM'.trans (mul_le_mul_of_nonneg_right hDY hYH))
  · have hL : 1 ≤ exp H := one_le_exp_iff.mpr (Nat.cast_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
    linarith only [Nat.ceil_lt_add_one (exp_pos (H:ℝ)).le,hL]
  · rw [Nat.cast_one,one_mul]
    exact hhi.trans hAY
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hYH)
    linarith only [(Nat.cast_le (α:=ℝ)).mpr hn₁,(Nat.cast_le (α:=ℝ)).mpr hn₂]

end Erdos1110.Packing

end PackingSlotScale

section PackingSlotDefs

/-!
Raw pressure for each conditioned physical interval. The only analytic
input is a bound for the finite, common-tape energy of the two readings
at the final slope. All constants may depend on the requested rate.
-/

open Finset Real
open Erdos1110.GridLaw.Switch

namespace Erdos1110.TwoStart.SlotModel

noncomputable section

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C : Ω → ℕ → Α}
    {slope : ℕ → ℝ} {T : ℕ} {B : ℝ}
    {P P' : GridLaw ℕ} (m : SlotModel W C T B slope)

def finalProjection (t H : ℕ)
    (d : (Fin (m.L.run t H) → ℕ) × (Fin (m.R.run t H) → ℕ)) : ℝ :=
  wordProjection m.L.Q m.R.Q (cols (m.L.shift t)) (cols (m.R.shift t))
    (m.finalSlope t H) d

/-- The finite energy hypothesis at a width within a fixed multiple of
the physical scale. It is independent of the intercepts and earlier word. -/
def BlockEnergy (F : GridLaw.Switch P m.L.Q) (G : GridLaw.Switch P' m.R.Q)
    (t H : ℕ) (A η : ℝ) : Prop := by
  let : NeZero m.L.Q := ⟨m.L.hq.ne'⟩
  let : NeZero m.R.Q := ⟨m.R.hq.ne'⟩
  exact ∃ h : ℝ, 0 < h ∧ 1 ≤ h*m.L.gain t H ∧ exp H*h ≤ A ∧
    wordEnergy F G (cols (m.L.shift t)) (cols (m.R.shift t))
      (m.finalProjection t H) h ≤ exp (η*H)

end

end Erdos1110.TwoStart.SlotModel

end PackingSlotDefs

section PackingSlotEnergy

/-!
Transfer the energy bound for reversed profiles to any pair of physical
tapes. The omitted number of terminal steps is fixed first. The drift
error then gives a common bound on the smoothing width times exp N.
-/

open Real Finset Filter Erdos1110.Local Erdos1110.TwoStart Erdos1110.GridLaw.Switch

namespace Erdos1110.GridAlphabet

variable {p q : ℕ} [NeZero p] [NeZero q] {G : GridAlphabet p q} {H : GridAlphabet q p}

private theorem energy_flipAs {Q Q' n m : ℕ} [NeZero Q] [NeZero Q']
    (hQ : Q = q^G.w) (hQ' : Q' = p^H.w)
    (F : G.Flip) (F' : H.Flip) (r r' : ℕ → ℕ) (S h : ℝ) :
    wordEnergy (G.flipAs F hQ) (H.flipAs F' hQ') r r'
      (wordProjection (n:=n) (m:=m) Q Q' r r' S) h =
    wordEnergy (G.labelFlip F) (H.labelFlip F') r r'
      (wordProjection (n:=n) (m:=m) (q^G.w) (p^H.w) r r' S) h := by
  subst Q Q'
  rfl

/-- The quantitative dependence on the omitted steps is confined to
the constant A and the starting threshold for the physical length N. -/
theorem LocalEnergy.to_blocks {ε B : ℝ}
    (h : G.LocalEnergy H ε (B+B) (exp (-(3*B))) (exp (3*B))) :
    ∃ A : ℝ, ∀ᶠ N : ℕ in atTop, ∀ {Ω Α : Type*} [Zero Α] {W : Finset Ω}
      {C : Ω → ℕ → Α} {T : ℕ} {slope : ℕ → ℝ} (m : SlotModel W C T B slope)
      {D D' : ℕ}, m.L.Budget T p D 1 → m.R.Budget T q D' 1 →
      m.L.Expansion T B → m.R.Expansion T B →
      ∀ (hQ : m.L.Q = q^G.w) (hQ' : m.R.Q = p^H.w) (t : ℕ), t+N ≤ T →
      ∀ (L : Rise p q) (R : Rise q p), L.w = G.w → R.w = H.w →
      (∀ i, L.h i = G.h ∨ L.h i = G.h+G.step) →
      (∀ i, R.h i = H.h ∨ R.h i = H.h+H.step) →
      L.Reverses (m.L.shift t) (q^G.w) (m.L.run t N) →
      R.Reverses (m.R.shift t) (p^H.w) (m.R.run t N) →
      ∀ (F : G.Flip) (F' : H.Flip),
        m.BlockEnergy (G.flipAs F hQ) (H.flipAs F' hQ') t N A ε := by
  obtain ⟨k,b,N₀,hk,hroom,energy⟩ := h
  let v := ((G.h+G.step:ℕ):ℝ)*log p - G.w*log q
  refine ⟨exp (B+(b:ℝ)*v),?_⟩
  filter_upwards [eventually_ge_atTop N₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B+(b:ℝ)*|v|))]
    with N hN hbig
  change B+(b:ℝ)*|v| < (N:ℝ) at hbig
  intro Ω Α inst W C T slope m D D' bl br eL eR hQ hQ' t ht L R hw hw' hl hr hL hR F F'
  let n := m.L.run t N
  let n' := m.R.run t N
  have rev : L.Reverses (m.L.shift t) m.L.Q n := by rw [hQ]; exact hL
  have rev' : R.Reverses (m.R.shift t) m.R.Q n' := by rw [hQ']; exact hR
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  have h₁ : |L.U n - (N:ℝ)| ≤ B := rev.drift hp hq ht m.left_ok eL
  have h₂ : |R.U n' - (N:ℝ)| ≤ B := rev'.drift hq hp ht m.right_ok eR
  have hm : L.U n ≤ R.U n' + (B+B) := by
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  have step : ∀ i < n, L.U i + G.u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + v := by
    have hs := L.binary_steps (a:=G.h) (e:=G.step) (n:=n) G.hp (fun i _ => hl i)
    rw [hw] at hs
    exact hs
  have hb : b ≤ n := by
    by_contra! hn
    have hs := (L.suffix_bounds (Nat.zero_le n) step).2
    rw [Nat.sub_zero,L.U_zero,sub_zero] at hs
    have hv : (n:ℝ)*v ≤ (b:ℝ)*|v| :=
      (mul_le_mul_of_nonneg_left (le_abs_self v) (Nat.cast_nonneg n)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (abs_nonneg _))
    linarith only [hs,hv,hbig,(abs_le.mp h₁).1]
  have hA : exp N * L.width n b k ≤ exp (B+(b:ℝ)*v) :=
    (L.width_mesh hb hk hroom step h₁).2
  have gainL : exp (L.U n) = m.L.gain t N := rev.exp_eq hp hq
  have gainR : exp (R.U n') = m.R.gain t N := rev'.exp_eq hq hp
  have low : 1 ≤ L.width n b k * m.L.gain t N := by
    rw [← gainL]
    refine le_trans (le_of_eq (show 1 = exp (-L.U n) * exp (L.U n) by
      rw [← exp_add,neg_add_cancel,exp_zero])) ?_
    exact mul_le_mul_of_nonneg_right (L.width_bounds hb hk hroom step).1 (exp_pos _).le
  have hs := m.terminal_speed (show t ≤ T by omega) h₁ h₂
  rw [gainL,gainR] at hs
  have bound := energy N hN n n' (m.L.run_le_length bl ht) (m.R.run_le_length br ht)
    hb L R hw hw' hl hr hm _ _ hL hR (m.finalSlope t N) hs.1 hs.2 F F'
  let : NeZero m.L.Q := ⟨m.L.hq.ne'⟩
  let : NeZero m.R.Q := ⟨m.R.hq.ne'⟩
  refine ⟨L.width n b k,by unfold Rise.width; positivity,low,hA,?_⟩
  unfold SlotModel.finalProjection
  rw [energy_flipAs hQ hQ']
  exact bound

end Erdos1110.GridAlphabet

end PackingSlotEnergy

section PackingCell

/-!
Local pressure, final counting step. With a common root on one mesh cell,
the integer part of each normalised aggregate is nondecreasing in the real
parameter, with bounded variation. The sum of these integers across both
wings separates distinct correction lists. This avoids counting simultaneous
crossings of representative endpoints.
-/

open Finset Erdos1110.TwoStart

namespace Erdos1110.Packing

variable {Ω : Type*} {W : Finset Ω} {t : Ω → ℝ}
  {P : ℕ → ℕ} {Q n j K : ℕ} {v : Ω → Trace P Q n} {a b : Ω}

/-- One expanding wing for a fixed label on a cell. -/
structure CellWing (W : Finset Ω) (t : Ω → ℝ) (v : Ω → Trace P Q n) (K : ℕ) : Prop where
  pos : 0 < Q
  cop : ∀ i < n, Nat.Coprime Q (P i)
  root : ∀ a ∈ W, ∀ b ∈ W, (Q:ℤ)^n ∣ agg P Q (v b).b n - agg P Q (v a).b n
  spread : ∀ a ∈ W, ∀ b ∈ W, t a ≤ t b → ∀ j ≤ n,
    0 ≤ (cols P j:ℝ) * ((v b).z 0 - (v a).z 0) ∧
    (cols P j:ℝ) * ((v b).z 0 - (v a).z 0) ≤ K * (Q:ℝ)^j

private theorem scale_prefix {s L : ℝ} (hs : 0 ≤ s) (hq : 0 < Q) (hj : j ≤ n)
    (hp : ∀ i < n, Q ≤ P i)
    (hscale : s * (cols P n:ℝ) ≤ K * L * (Q:ℝ)^n) :
    s * (cols P j:ℝ) ≤ K * L * (Q:ℝ)^j := by
  induction n, hj using Nat.le_induction with
  | base => exact hscale
  | succ n _ ih =>
    apply ih (fun i hi => hp i (by omega))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Q by positivity)
    have hn : (Q:ℝ) ≤ P n := Nat.cast_le.mpr (hp n (by omega))
    rw [cols, Nat.cast_mul, pow_succ] at hscale
    linarith only [hscale, mul_le_mul_of_nonneg_right hn (mul_nonneg hs (Nat.cast_nonneg (cols P n)))]

/-- A closed mesh cell is sufficient. Both endpoints may be used. -/
theorem CellWing.of_mesh {s c L d : ℝ}
    (hq : 0 < Q) (hp : ∀ i < n, Q ≤ P i) (hc : ∀ i < n, Nat.Coprime Q (P i))
    (hr : ∀ a ∈ W, ∀ b ∈ W, (Q:ℤ)^n ∣ agg P Q (v b).b n - agg P Q (v a).b n)
    (hs : 0 ≤ s)
    (mesh : ∀ a ∈ W, d ≤ L * t a ∧ L * t a ≤ d + 1)
    (aff : ∀ a ∈ W, (v a).z 0 = s * t a + c)
    (hscale : s * (cols P n:ℝ) ≤ K * L * (Q:ℝ)^n) : CellWing W t v K := by
  refine ⟨hq,hc,hr,?_⟩
  intro a ha b hb ht j hj
  have hpm := scale_prefix hs hq hj hp hscale
  have hm : L * (t b - t a) ≤ 1 := by linarith only [(mesh a ha).1, (mesh b hb).2]
  rw [aff a ha, aff b hb, add_sub_add_right_eq_sub, ← mul_sub]
  have hd : 0 ≤ t b - t a := sub_nonneg.mpr ht
  refine ⟨by positivity, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hpm hd,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (K:ℝ) * (Q:ℝ)^j by positivity)]

/-- The common residues make the differences of these integer parts exact. -/
def turns (w : Trace P Q n) (j : ℕ) : ℤ := agg P Q w.b j / (Q:ℤ)^j

def score (w : Trace P Q n) : ℤ := ∑ i ∈ range n, turns w (i+1)

theorem CellWing.turns_eq (h : CellWing W t v K) (ha : a ∈ W) (hb : b ∈ W) (hj : j ≤ n) :
    agg P Q (v b).b j - agg P Q (v a).b j =
      (Q:ℤ)^j * (turns (v b) j - turns (v a) j) := by
  obtain ⟨k,hk⟩ := agg_dvd_prefix h.cop (h.root a ha b hb) hj
  have hq := h.pos
  have he : agg P Q (v b).b j = agg P Q (v a).b j + (Q:ℤ)^j * k := by omega
  unfold turns
  rw [hk, he, Int.add_mul_ediv_left _ _ (by positivity), add_sub_cancel_left]

theorem CellWing.turns_bound (h : CellWing W t v K) (ha : a ∈ W) (hb : b ∈ W)
    (ht : t a ≤ t b) (hj : j ≤ n) :
    0 ≤ turns (v b) j - turns (v a) j ∧ turns (v b) j - turns (v a) j ≤ K := by
  let k := turns (v b) j - turns (v a) j
  have eq : (agg P Q (v b).b j:ℝ) - (agg P Q (v a).b j:ℝ) = (Q:ℝ)^j * (k:ℝ) := by
    exact_mod_cast h.turns_eq ha hb hj
  rw [← (v b).expand hj, ← (v a).expand hj] at eq
  have hq := h.pos
  have hp : (0:ℝ) < (Q:ℝ)^j := by positivity
  have hlo : -1 < (v b).z j - (v a).z j := by
    linarith only [((v a).cent j hj).2, ((v b).cent j hj).1]
  have hhi : (v b).z j - (v a).z j < 1 := by
    linarith only [((v b).cent j hj).2, ((v a).cent j hj).1]
  obtain ⟨left,right⟩ := h.spread a ha b hb ht j hj
  have hk₁ : (-1:ℝ) < k := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [eq, left, mul_lt_mul_of_pos_left hhi hp]
  have hk₂ : (k:ℝ) < K + 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [eq, right, mul_lt_mul_of_pos_left hlo hp]
  have he₁ : (-1:ℤ) < k := by exact_mod_cast hk₁
  have he₂ : k < (K:ℤ) + 1 := by exact_mod_cast hk₂
  change 0 ≤ k ∧ k ≤ (K:ℤ)
  omega

theorem CellWing.score_bound (h : CellWing W t v K) (ha : a ∈ W) (hb : b ∈ W)
    (ht : t a ≤ t b) :
    0 ≤ score (v b) - score (v a) ∧ score (v b) - score (v a) ≤ (K:ℤ) * n := by
  unfold score
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun i hi => (h.turns_bound ha hb ht (mem_range.mp hi)).1
  · calc
      _ ≤ ∑ _i ∈ range n, (K:ℤ) := sum_le_sum fun i hi =>
        (h.turns_bound ha hb ht (mem_range.mp hi)).2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem CellWing.code_of_score (h : CellWing W t v K) (ha : a ∈ W) (hb : b ∈ W)
    (ht : t a ≤ t b) (hs : score (v b) - score (v a) = 0) :
    ∀ i < n, (v a).b i = (v b).b i := by
  unfold score at hs
  rw [← sum_sub_distrib] at hs
  have he := (sum_eq_zero_iff_of_nonneg
    (fun i hi => (h.turns_bound ha hb ht (mem_range.mp hi)).1)).mp hs
  have equal (j : ℕ) (hj : j ≤ n) : agg P Q (v a).b j = agg P Q (v b).b j := by
    cases j with
    | zero => rfl
    | succ j =>
      have hx := h.turns_eq ha hb hj
      rw [he j (mem_range.mpr hj), mul_zero] at hx
      exact (sub_eq_zero.mp hx).symm
  intro i hi
  have e := equal (i+1) hi
  rw [agg, agg, equal i hi.le] at e
  have hq := h.pos
  exact mul_left_cancel₀ (show (Q:ℤ)^i ≠ 0 by positivity) (add_left_cancel e)

variable {P₁ P₂ : ℕ → ℕ} {Q₁ Q₂ n₁ n₂ : ℕ}
  {v₁ : Ω → Trace P₁ Q₁ n₁} {v₂ : Ω → Trace P₂ Q₂ n₂}

/-- For fixed root labels the sum of both scores is an injective integer
index on the lists. The upper bound is linear in the number of sites. -/
theorem cell_card (h₁ : CellWing W t v₁ K) (h₂ : CellWing W t v₂ K)
    (sep : ∀ a ∈ W, ∀ b ∈ W, (∀ i < n₁, (v₁ a).b i = (v₁ b).b i) →
      (∀ i < n₂, (v₂ a).b i = (v₂ b).b i) → a = b) :
    W.card ≤ K * (n₁ + n₂) + 1 := by
  let f (a : Ω) := score (v₁ a) + score (v₂ a)
  have ordered (a : Ω) (ha : a ∈ W) (b : Ω) (hb : b ∈ W)
      (ht : t a ≤ t b) (he : f a = f b) : a = b := by
    have h₁' := (h₁.score_bound ha hb ht).1
    have h₂' := (h₂.score_bound ha hb ht).1
    unfold f at he
    exact sep a ha b hb (h₁.code_of_score ha hb ht (by omega))
      (h₂.code_of_score ha hb ht (by omega))
  have inj : Set.InjOn f (↑W : Set Ω) := by
    intro a ha b hb he
    rcases le_total (t a) (t b) with ht | ht
    · exact ordered a ha b hb ht he
    · exact (ordered b hb a ha ht he.symm).symm
  rcases W.eq_empty_or_nonempty with he | ne
  · simp [he]
  obtain ⟨a,ha,least⟩ := exists_min_image W t ne
  have sub : W.image f ⊆ Icc (f a) (f a + (K:ℤ) * (n₁ + n₂)) := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨l₁,r₁⟩ := h₁.score_bound ha hb (least b hb)
    obtain ⟨l₂,r₂⟩ := h₂.score_bound ha hb (least b hb)
    rw [mem_Icc, mul_add]
    unfold f
    omega
  have hcard := card_le_card sub
  rw [card_image_of_injOn inj, Int.card_Icc] at hcard
  rw [show f a + (K:ℤ) * (n₁ + n₂) + 1 - f a = ((K * (n₁ + n₂) + 1 : ℕ) : ℤ) by
    push_cast
    ring, Int.toNat_natCast] at hcard
  exact hcard

end Erdos1110.Packing

end PackingCell

section PackingSamples

/-!
Pass from a local Fourier estimate at one sample per root and mesh cell
to a sum over arbitrary observations with distinct correction lists.
The sampling predicate may describe a closed cell or any other nonempty
set. The mask may already have been averaged over deletion environments.
-/

open Finset Erdos1110.TwoStart
open scoped Classical

namespace Erdos1110.Packing

variable {Ω R : Type*} [Fintype R] {W : Finset Ω} {t w : Ω → ℝ} {root : Ω → R}
  {cell : Ω → ℕ} {mask : R → ℝ → ℝ} {ok : ℕ → ℝ → Prop} {m D K : ℕ}

noncomputable def fibre (W : Finset Ω) (root : Ω → R) (cell : Ω → ℕ)
    (a : R) (i : ℕ) : Finset Ω :=
  W.filter fun ω => (root ω, cell ω) = (a,i)

omit [Fintype R] in
@[simp] theorem mem_fibre {a : R} {i : ℕ} {ω : Ω} :
    ω ∈ fibre W root cell a i ↔ ω ∈ W ∧ root ω = a ∧ cell ω = i := by
  simp [fibre]

/-- Choose a maximum sample in each occupied box, filling empty ones by
arbitrary admissible points. -/
theorem sum_le_samples
    (fallback : ∀ i : ℕ, ∃ u, ok i u)
    (covered : ∀ ω ∈ W, cell ω ∈ range m ∧ ok (cell ω) (t ω))
    (nonneg : ∀ a u, 0 ≤ mask a u)
    (dom : ∀ ω ∈ W, w ω ≤ mask (root ω) (t ω))
    (count : ∀ a, ∀ i ∈ range m, (fibre W root cell a i).card ≤ D) :
    ∃ z : R → ℕ → ℝ, (∀ a, ∀ i ∈ range m, ok i (z a i)) ∧
      (∑ ω ∈ W, w ω) ≤ (D:ℝ) * (∑ a, ∑ i ∈ range m, mask a (z a i)) := by
  have pick (a : R) (i : ℕ) : ∃ u, ok i u ∧ ∀ ω ∈ fibre W root cell a i, w ω ≤ mask a u := by
    rcases (fibre W root cell a i).eq_empty_or_nonempty with he | ne
    · obtain ⟨u,hu⟩ := fallback i
      exact ⟨u,hu,by simp [he]⟩
    obtain ⟨ω,hω,largest⟩ := exists_max_image _ w ne
    obtain ⟨hw,hr,hi⟩ := mem_fibre.mp hω
    refine ⟨t ω, hi ▸ (covered ω hw).2, ?_⟩
    intro y hy
    exact (largest y hy).trans (hr ▸ dom ω hw)
  choose z hz hz' using pick
  refine ⟨z, fun a i _ => hz a i, ?_⟩
  have maps : ∀ ω ∈ W, (root ω,cell ω) ∈ (univ : Finset R) ×ˢ range m :=
    fun ω hω => mem_product.mpr ⟨mem_univ _, (covered ω hω).1⟩
  rw [← sum_fiberwise_of_maps_to (g := fun ω => (root ω,cell ω)) maps, sum_product, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ _ω ∈ fibre W root cell a i, mask a (z a i) := sum_le_sum (hz' a i)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count a i hi)) (nonneg a _)

variable {P₁ P₂ : ℕ → ℕ} {Q₁ Q₂ n₁ n₂ : ℕ}
  {v₁ : Ω → Trace P₁ Q₁ n₁} {v₂ : Ω → Trace P₂ Q₂ n₂}

/-- A mask estimate for one sample per root and cell applies to any set
of observations with pairwise distinct lists. -/
theorem cell_sum_le {B : ℝ}
    (fallback : ∀ i : ℕ, ∃ u, ok i u)
    (covered : ∀ ω ∈ W, cell ω ∈ range m ∧ ok (cell ω) (t ω))
    (nonneg : ∀ a u, 0 ≤ mask a u)
    (dom : ∀ ω ∈ W, w ω ≤ mask (root ω) (t ω))
    (wings : ∀ a, ∀ i ∈ range m,
      CellWing (fibre W root cell a i) t v₁ K ∧ CellWing (fibre W root cell a i) t v₂ K)
    (sep : ∀ a ∈ W, ∀ b ∈ W, (∀ i < n₁, (v₁ a).b i = (v₁ b).b i) →
      (∀ i < n₂, (v₂ a).b i = (v₂ b).b i) → a = b)
    (sample : ∀ z : R → ℕ → ℝ, (∀ a, ∀ i ∈ range m, ok i (z a i)) →
      (∑ a, ∑ i ∈ range m, mask a (z a i)) ≤ B) :
    (∑ ω ∈ W, w ω) ≤ ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) * B := by
  have count (a : R) (i : ℕ) (hi : i ∈ range m) :
      (fibre W root cell a i).card ≤ K * (n₁ + n₂) + 1 := by
    obtain ⟨h₁,h₂⟩ := wings a i hi
    exact cell_card h₁ h₂ (fun x hx y hy => sep x (mem_fibre.mp hx).1 y (mem_fibre.mp hy).1)
  obtain ⟨z, hz, hs⟩ := sum_le_samples fallback covered nonneg dom count
  exact hs.trans (mul_le_mul_of_nonneg_left (sample z hz) (Nat.cast_nonneg _))

end Erdos1110.Packing

end PackingSamples

section PackingSamplesMesh

/-!
Observation bounds on a closed mesh. The endpoint at m/L belongs to the
last cell. Each wing may use an arbitrary affine shift and positive speed.
-/

open Finset Erdos1110.TwoStart
open scoped Classical

namespace Erdos1110.Packing

variable {Ω R : Type*} {W : Finset Ω} {t w : Ω → ℝ} {root : Ω → R}
  {mask : R → ℝ → ℝ} {m K : ℕ} {L : ℝ} {P : ℕ → ℕ} {Q n : ℕ} {v : Ω → Trace P Q n}

structure MeshWing (W : Finset Ω) (t : Ω → ℝ) (root : Ω → R)
    (v : Ω → Trace P Q n) (K : ℕ) (L : ℝ) : Prop where
  pos : 0 < Q
  large : ∀ i < n, Q ≤ P i
  cop : ∀ i < n, Nat.Coprime Q (P i)
  residue : ∀ a ∈ W, ∀ b ∈ W, root a = root b →
    (Q:ℤ)^n ∣ agg P Q (v b).b n - agg P Q (v a).b n
  affine : ∃ s c : ℝ, 0 ≤ s ∧ (∀ a ∈ W, (v a).z 0 = s*t a+c) ∧
    s * (cols P n:ℝ) ≤ K*L*(Q:ℝ)^n

noncomputable def meshIndex (m : ℕ) (L u : ℝ) := min ⌊L*u⌋₊ (m-1)

theorem meshIndex_spec {u : ℝ} (hm : 0 < m) (hu : 0 ≤ L*u ∧ L*u ≤ m) :
    meshIndex m L u ∈ range m ∧ (meshIndex m L u:ℝ) ≤ L*u ∧
      L*u ≤ (meshIndex m L u:ℝ) + 1 := by
  unfold meshIndex
  refine ⟨mem_range.mpr (by omega),
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hu.1), ?_⟩
  rcases le_total ⌊L*u⌋₊ (m-1) with h | h
  · rw [min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [min_eq_right h, Nat.cast_sub (show 1 ≤ m from hm), Nat.cast_one]
    linarith only [hu.2]

theorem MeshWing.on_fibre (h : MeshWing W t root v K L)
    (hm : 0 < m) (ht : ∀ a ∈ W, 0 ≤ L*t a ∧ L*t a ≤ m) (r : R) (i : ℕ) :
    CellWing (fibre W root (fun a => meshIndex m L (t a)) r i) t v K := by
  obtain ⟨s,c,hs,aff,scale⟩ := h.affine
  refine CellWing.of_mesh (L:=L) (d:=(i:ℝ)) (c:=c) h.pos h.large h.cop ?_ hs ?_ ?_ scale
  · intro a ha b hb
    obtain ⟨ha,ha',_⟩ := mem_fibre.mp ha
    obtain ⟨hb,hb',_⟩ := mem_fibre.mp hb
    exact h.residue a ha b hb (ha'.trans hb'.symm)
  · intro a ha
    obtain ⟨ha,_,hi⟩ := mem_fibre.mp ha
    exact hi ▸ (meshIndex_spec hm (ht a ha)).2
  · exact fun a ha => aff a (mem_fibre.mp ha).1

variable [Fintype R] {P₁ P₂ : ℕ → ℕ} {Q₁ Q₂ n₁ n₂ : ℕ}
  {v₁ : Ω → Trace P₁ Q₁ n₁} {v₂ : Ω → Trace P₂ Q₂ n₂}

/-- Pass from a single mask per root and cell to a sum over observations. -/
theorem mesh_sum_le {B : ℝ} (hm : 0 < m) (hL : 0 < L)
    (ht : ∀ a ∈ W, 0 ≤ L*t a ∧ L*t a ≤ m)
    (h₁ : MeshWing W t root v₁ K L) (h₂ : MeshWing W t root v₂ K L)
    (sep : ∀ a ∈ W, ∀ b ∈ W, (∀ i < n₁, (v₁ a).b i = (v₁ b).b i) →
      (∀ i < n₂, (v₂ a).b i = (v₂ b).b i) → a = b)
    (nonneg : ∀ a u, 0 ≤ mask a u)
    (dom : ∀ ω ∈ W, w ω ≤ mask (root ω) (t ω))
    (sample : ∀ z : R → ℕ → ℝ, (∀ a, ∀ i ∈ range m,
      (i:ℝ) ≤ L*z a i ∧ L*z a i ≤ i+1) →
      (∑ a, ∑ i ∈ range m, mask a (z a i)) ≤ B) :
    (∑ ω ∈ W, w ω) ≤ ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) * B := by
  refine cell_sum_le (cell := fun a => meshIndex m L (t a))
    (ok := fun i u => (i:ℝ) ≤ L*u ∧ L*u ≤ i+1)
    ?_ (fun a ha => meshIndex_spec hm (ht a ha)) nonneg dom
    (fun r i _ => ⟨h₁.on_fibre hm ht r i,h₂.on_fibre hm ht r i⟩) sep sample
  intro i
  exact ⟨i/L, by rw [mul_div_cancel₀ _ hL.ne']; constructor <;> linarith⟩

/-- Different deletion environments may use different one-point bounds,
provided each of them holds for arbitrary points in the same mesh. -/
theorem mesh_average_le {ε : Type*} {E : Finset ε} {ρ : ε → ℝ}
    {A : ε → R → ℝ → ℝ} {B : ε → ℝ}
    (hm : 0 < m) (hL : 0 < L)
    (ht : ∀ a ∈ W, 0 ≤ L*t a ∧ L*t a ≤ m)
    (h₁ : MeshWing W t root v₁ K L) (h₂ : MeshWing W t root v₂ K L)
    (sep : ∀ a ∈ W, ∀ b ∈ W, (∀ i < n₁, (v₁ a).b i = (v₁ b).b i) →
      (∀ i < n₂, (v₂ a).b i = (v₂ b).b i) → a = b)
    (hr : ∀ e ∈ E, 0 ≤ ρ e)
    (nonneg : ∀ e ∈ E, ∀ a u, 0 ≤ A e a u)
    (dom : ∀ ω ∈ W, w ω ≤ ∑ e ∈ E, ρ e * A e (root ω) (t ω))
    (sample : ∀ e ∈ E, ∀ z : R → ℕ → ℝ, (∀ a, ∀ i ∈ range m,
      (i:ℝ) ≤ L*z a i ∧ L*z a i ≤ i+1) →
      (∑ a, ∑ i ∈ range m, A e a (z a i)) ≤ B e) :
    (∑ ω ∈ W, w ω) ≤ ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) * (∑ e ∈ E, ρ e * B e) := by
  refine mesh_sum_le (mask := fun a u => ∑ e ∈ E, ρ e * A e a u) hm hL ht h₁ h₂ sep
    (fun a u => sum_nonneg fun e he => mul_nonneg (hr e he) (nonneg e he a u)) dom ?_
  intro z hz
  refine le_trans ?_ (sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_left (sample e he z hz) (hr e he))
  simp only [mul_sum]
  rw [sum_comm (s := E)]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

end Erdos1110.Packing

end PackingSamplesMesh

section LocalAnti

/-! From arbitrary cell samples to a single smoothed collision energy. -/

noncomputable section
open Finset
namespace Erdos1110.Local

variable {ι : Type*} {R : ℕ} [NeZero R]

/-- Choose a fine grid once. Its approximation errors sum to at most one,
independently of the number of roots. -/
theorem sample_bound (s : Finset ι) (v w : ZMod R → ι → ℝ) (c : ZMod R → ι → ℂ)
    (m : ℕ) {L V : ℝ} (hL : 0 < L) (hV : 0 ≤ V)
    (hv : ∀ l, ∀ i ∈ s, |v l i| ≤ V)
    (hc : ∀ l, ∀ i ∈ s, ‖c l i‖ ≤ w l i)
    (hw : ∀ l, ∑ i ∈ s, w l i = 1)
    (t : ZMod R → ℕ → ℝ)
    (ht : ∀ a, ∀ b ∈ range m,
      (b:ℝ) ≤ L*t a b ∧ L*t a b ≤ b+1) :
    (∑ a : ZMod R, ∑ b ∈ range m, ‖sampledMask s v c a (t a b)‖^2) ≤
      1 + 4*(1+(2*V/L)^2)*(m+4*L)*((∑ l, sampledWeight s (w l) (v l))/R) := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne R))
  let A := 2*V/L
  let E := (R:ℝ)*m * (2*A^2)
  obtain ⟨n,hn⟩ := exists_nat_gt (1+4*V/L+E)
  have hA : 0 ≤ 4*V/L := by positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hn' : (1:ℝ) < n := by linarith
  have hn₀ : (0:ℝ) < n := by linarith
  let N := (n:ℝ)*L
  have hN : 0 < N := mul_pos hn₀ hL
  have hcap : 4*V ≤ N := (div_le_iff₀ hL).mp (by linarith)
  have hg (a : ZMod R) (b : ℕ) (hb : b ∈ range m) :
      ((b*n:ℕ):ℝ) ≤ N*t a b ∧ N*t a b ≤ ((b*n+n:ℕ):ℝ) := by
    obtain ⟨h₁,h₂⟩ := ht a b hb
    unfold N
    push_cast
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hn₀.le,
      mul_le_mul_of_nonneg_left h₂ hn₀.le]
  have hs := sample_cells s v w c m n hN hcap hv hc hw t hg
  have hratio : 2*(V/N) = A/n := by unfold A N; field_simp
  have hε : (R:ℝ)*m * (2*(2*(V/N))^2) ≤ 1 := by
    rw [hratio,div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    change E ≤ (n:ℝ)^2
    nlinarith
  have hcoef : (n:ℝ)*(2*(V/N)) = A := by rw [hratio,mul_div_cancel₀ _ hn₀.ne']
  refine le_of_mul_le_mul_left (hs.trans ?_) (mul_pos hR hn₀)
  rw [mul_add (R*n:ℝ) 1,add_comm ((R*n:ℝ)*1),mul_one]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [hcoef,Nat.cast_mul]
    unfold N A
    field_simp
  rw [mul_assoc (R*n:ℝ)]
  exact mul_le_of_le_one_right (by positivity) hε

private theorem dyadic_tent {q B y : ℝ} (hq : 1 ≤ q) (hB : 0 < B)
    (hy : |y| ≤ B*q) {M : ℕ} (hfit : 2*q ≤ 2^M) :
    1/q ≤ 8*B * ∑ j ∈ range (M+1), triangle (2^j*B) y := by
  induction M with
  | zero => rw [pow_zero] at hfit; linarith
  | succ M ih =>
    rw [sum_range_succ, mul_add]
    by_cases h : 2*q ≤ 2^M
    · exact (ih h).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (triangle_nonneg _ _)))
    have hq0 : 0 < q := by linarith
    have hne : |y| ≤ 2^(M+1)*B/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hfit hB.le]
    refine le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => triangle_nonneg _ _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (triangle_near (by positivity) hne) (by positivity))
    rw [pow_succ]
    field_simp
    linarith

/-- An inverse-frequency weight is bounded by a sum of dyadic tents,
all controlled by a single fine energy. The parameter K rounds the
natural comparison length up to a multiple of h. -/
theorem sampledWeight_le (s : Finset ι) (w v x : ι → ℝ)
    {h : ℝ} {K M : ℕ} (hh : 0 < h) (hK : 0 < K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (htransfer : ∀ i ∈ s, ∀ j ∈ s, |x i-x j| ≤ K*h*(1+|v i-v j|))
    (hsize : ∀ i ∈ s, ∀ j ∈ s, 2*(1+|v i-v j|) ≤ (2:ℝ)^M) :
    sampledWeight s w v ≤ 8*(K*h)*((M:ℝ)+1) * form (triangle h) s x w := by
  have hB : 0 < K*h := by positivity
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j *
        (8*(K*h)*∑ a ∈ range (M+1), triangle (2^a*(K*h)) (x i-x j)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i hi) (hw j hj))
      exact dyadic_tent (le_add_of_nonneg_right (abs_nonneg _)) hB
        (htransfer _ hi _ hj) (hsize _ hi _ hj)
    _ = 8*(K*h)*∑ a ∈ range (M+1), form (triangle (2^a*(K*h))) s x w := by
      unfold form
      simp only [mul_sum]
      rw [sum_comm (s:=range (M+1))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s:=range (M+1))]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    _ ≤ 8*(K*h)*∑ _a ∈ range (M+1), form (triangle h) s x w := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity)
      have ht := triangle_integer_le s x w hB (show 0 < (2:ℕ)^a by positivity)
      rw [Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht.trans (triangle_integer_le s x w hh hK)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

end Erdos1110.Local

end
end LocalAnti

section PackingSamplesLocal

/-!
The averaged local Fourier pressure bound. The original observation, the
deletion environment, and the shared tape are separate finite variables.
A fixed number of terminal steps may be omitted in the smoothing argument,
so no extensions of the digit words are required.
-/

open Finset Erdos1110.Local Erdos1110.TwoStart

namespace Erdos1110.Packing

noncomputable section

/-- Input laws for a sampled mask and the corresponding collision energy. -/
structure Packets (ε ι : Type*) (R : ℕ) where
  E : Finset ε
  ρ : ε → ℝ
  s : ε → Finset ι
  v : ε → ZMod R → ι → ℝ
  w : ε → ZMod R → ι → ℝ
  c : ε → ZMod R → ι → ℂ
  x : ε → ZMod R → ι → ℝ

namespace Packets

variable {ε ι : Type*} {R : ℕ} [NeZero R]

def weight (d : Packets ε ι R) (r : ZMod R) (u : ℝ) :=
  ∑ e ∈ d.E, d.ρ e * ‖sampledMask (d.s e) (d.v e) (d.c e) r u‖^2

def energyAt (d : Packets ε ι R) (h : ℝ) (e : ε) :=
  (∑ l, form (triangle h) (d.s e) (d.x e l) (d.w e l)) / (R:ℝ)

def energy (d : Packets ε ι R) (h : ℝ) := ∑ e ∈ d.E, d.ρ e * d.energyAt h e

/-- Packet bounds at a fixed mesh. -/
structure Valid (d : Packets ε ι R) (V h : ℝ) (D M : ℕ) : Prop where
  rho : ∀ e ∈ d.E, 0 ≤ d.ρ e
  mass : ∑ e ∈ d.E, d.ρ e = 1
  frequency : ∀ e ∈ d.E, ∀ l, ∀ i ∈ d.s e, |d.v e l i| ≤ V
  coefficient : ∀ e ∈ d.E, ∀ l, ∀ i ∈ d.s e, ‖d.c e l i‖ ≤ d.w e l i
  low : ∀ e ∈ d.E, ∀ l, ∑ i ∈ d.s e, d.w e l i = 1
  transfer : ∀ e ∈ d.E, ∀ l, ∀ i ∈ d.s e, ∀ j ∈ d.s e,
    |d.x e l i - d.x e l j| ≤ D*h*(1+|d.v e l i-d.v e l j|)
  size : 2*(1+2*V) ≤ (2:ℝ)^M

variable {d : Packets ε ι R} {V h L : ℝ} {m K D M : ℕ}

theorem Valid.sample (hd : d.Valid V h D M)
    (hL : 0 < L) (hV : 0 ≤ V) (hh : 0 < h) (hD : 0 < D)
    (e : ε) (he : e ∈ d.E) (z : ZMod R → ℕ → ℝ)
    (hz : ∀ a, ∀ b ∈ range m, (b:ℝ) ≤ L*z a b ∧ L*z a b ≤ b+1) :
    (∑ a : ZMod R, ∑ b ∈ range m, ‖sampledMask (d.s e) (d.v e) (d.c e) a (z a b)‖^2) ≤
      1 + 4*(1+(2*V/L)^2)*(m+4*L)*(8*(D*h)*((M:ℝ)+1)*d.energyAt h e) := by
  refine (sample_bound (d.s e) (d.v e) (d.w e) (d.c e) m hL hV
    (hd.frequency e he) (hd.coefficient e he) (hd.low e he) z hz).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [energyAt,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun l _ => ?_) (Nat.cast_nonneg _)
  have hw : ∀ i ∈ d.s e, 0 ≤ d.w e l i :=
    fun i hi => (norm_nonneg _).trans (hd.coefficient _ he _ _ hi)
  refine sampledWeight_le (d.s e) (d.w e l) (d.v e l) (d.x e l) hh hD hw
    (hd.transfer e he l) ?_
  intro i hi j hj
  refine le_trans ?_ hd.size
  linarith only [abs_sub (d.v e l i) (d.v e l j),
    hd.frequency e he l i hi,hd.frequency e he l j hj]

variable {Ω : Type*} {W : Finset Ω} {u w : Ω → ℝ} {root : Ω → ZMod R}
  {P₁ P₂ : ℕ → ℕ} {Q₁ Q₂ n₁ n₂ : ℕ}
  {v₁ : Ω → Trace P₁ Q₁ n₁} {v₂ : Ω → Trace P₂ Q₂ n₂}

/-- Sum over a family of observations with distinct local correction lists. -/
theorem Valid.observation_sum (hd : d.Valid V h D M)
    (hm : 0 < m) (hL : 0 < L) (hV : 0 ≤ V) (hh : 0 < h) (hD : 0 < D)
    (hu : ∀ a ∈ W, 0 ≤ L*u a ∧ L*u a ≤ m)
    (h₁ : MeshWing W u root v₁ K L) (h₂ : MeshWing W u root v₂ K L)
    (sep : ∀ a ∈ W, ∀ b ∈ W, (∀ i < n₁, (v₁ a).b i = (v₁ b).b i) →
      (∀ i < n₂, (v₂ a).b i = (v₂ b).b i) → a = b)
    (dom : ∀ ω ∈ W, w ω ≤ d.weight (root ω) (u ω)) :
    (∑ ω ∈ W, w ω) ≤ ((K * (n₁ + n₂) + 1 : ℕ) : ℝ) *
      (1 + 4*(1+(2*V/L)^2)*(m+4*L)*(8*(D*h)*((M:ℝ)+1)*d.energy h)) := by
  let c := 4*(1+(2*V/L)^2)*(m+4*L)
  let b := 8*(D*h)*((M:ℝ)+1)
  refine (mesh_average_le
    (A := fun e r t => ‖sampledMask (d.s e) (d.v e) (d.c e) r t‖^2)
    (B := fun e => 1 + c*(b*d.energyAt h e)) hm hL hu h₁ h₂ sep hd.rho
    (fun _ _ _ _ => sq_nonneg _) dom (hd.sample hL hV hh hD)).trans_eq ?_
  congr 1
  change (∑ e ∈ d.E, d.ρ e * (1 + c*(b*d.energyAt h e))) = 1+c*(b*d.energy h)
  simp only [energy,mul_add,mul_one,sum_add_distrib,hd.mass,mul_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun _ _ => by ring)

end Packets

end

end Erdos1110.Packing

end PackingSamplesLocal

section PackingPacketLaw

/-!
The two ordinary root labels combine via the Chinese remainder theorem.
The sampling frequencies are exactly a fixed multiple of the final
projected readings. Thus a width at least the final first-wing scale
allows the transfer parameter to be one.
-/

open Finset Real Erdos1110.Local Erdos1110.Packing Erdos1110.TwoStart

namespace Erdos1110.GridLaw.Switch

noncomputable section

variable {P P' : GridLaw ℕ} {Q Q' n m : ℕ}
  (F : Switch P Q) (G : Switch P' Q')

def readingPackets (r r' : ℕ → ℕ) (a b s u : ℝ)
    (X : (Fin n → ℕ) × (Fin m → ℕ) → ℝ) :
    Packets ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → ℕ) × (Fin m → ℕ)) (Q^n * Q'^m) where
  E := (bits (Fin n) (Fin m)).outcomes
  ρ := (bits (Fin n) (Fin m)).wt
  s := fun e => (wordLaw F G e).outcomes
  v := fun _ _ d => -(2*π*projected Q Q' r r' s u d)
  w := fun e => (wordLaw F G e).fibre (jointNumerator Q Q' r r')
  c := fun e => (wordLaw F G e).amplitude (jointNumerator Q Q' r r')
    (projected Q Q' r r' a b)
  x := fun _ _ => X

variable [NeZero Q] [NeZero Q']

theorem readingPackets_energy (r r' : ℕ → ℕ) (a b s u : ℝ)
    (X : (Fin n → ℕ) × (Fin m → ℕ) → ℝ) (h : ℝ) :
    (readingPackets F G r r' a b s u X).energy h = wordEnergy F G r r' X h := rfl

private theorem crt_label {M N : ℕ} [NeZero M] [NeZero N]
    (hc : Nat.Coprime M N) (r : ZMod M × ZMod N) :
    (((ZMod.chineseRemainder hc).symm r).val : ZMod M) = (r.1.val : ZMod M) ∧
    (((ZMod.chineseRemainder hc).symm r).val : ZMod N) = (r.2.val : ZMod N) := by
  have e := congrArg (ZMod.chineseRemainder hc)
    (ZMod.natCast_zmod_val ((ZMod.chineseRemainder hc).symm r))
  rw [map_natCast,RingEquiv.apply_symm_apply] at e
  rw [ZMod.natCast_zmod_val r.1, ZMod.natCast_zmod_val r.2]
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem readingPackets_star (r r' : ℕ → ℕ) (a b s u t : ℝ)
    (X : (Fin n → ℕ) × (Fin m → ℕ) → ℝ) (hc : Nat.Coprime Q Q')
    (root : ZMod (Q^n) × ZMod (Q'^m)) :
    (∏ i ∈ range n, F.star (((a+s*t+root.1.val)*(r i:ℝ)) / (Q:ℝ)^(i+1))) *
    (∏ i ∈ range m, G.star (((b+u*t+root.2.val)*(r' i:ℝ)) / (Q':ℝ)^(i+1))) =
      (readingPackets F G r r' a b s u X).weight
        ((ZMod.chineseRemainder (hc.pow n m)).symm root) t := by
  obtain ⟨hi,hj⟩ := crt_label (hc.pow n m) root
  rw [← Fin.prod_univ_eq_prod_range,← Fin.prod_univ_eq_prod_range]
  exact star_pair_sample (fun _ : Fin n => F) (fun _ : Fin m => G) r r' a b s u t _ hi hj

/-- The final slope is the starting slope adjusted by the ratio of
expansion factors of the two wings. -/
theorem projected_factor (r r' : ℕ → ℕ) (u : ℝ)
    (h₁ : 0 < r n) (h₂ : 0 < r' m)
    (d : (Fin n → ℕ) × (Fin m → ℕ)) :
    projected Q Q' r r' 1 u d =
      ((r n:ℝ) / (Q:ℝ)^n) * wordProjection Q Q' r r'
        (u*((r' m:ℝ)/(Q':ℝ)^m)/((r n:ℝ)/(Q:ℝ)^n)) d := by
  have hq := NeZero.pos Q
  have hq' := NeZero.pos Q'
  unfold projected projection wordProjection
  push_cast
  field_simp

theorem readingPackets_valid {r r' : ℕ → ℕ} (a b u : ℝ)
    {X : (Fin n → ℕ) × (Fin m → ℕ) → ℝ} {V h Z A : ℝ} {M : ℕ}
    (hp : P.Balanced 1 Q) (hp' : P'.Balanced 1 Q')
    (hr : ∀ i < n, Nat.Coprime (r i) Q) (hr' : ∀ i < m, Nat.Coprime (r' i) Q')
    (hc : Nat.Coprime Q Q') (hA : 0 < A) (hh : 0 < h) (hscale : 1 ≤ h*A)
    (hX : ∀ d, projected Q Q' r r' 1 u d = A * X d)
    (hZ : ∀ e, ∀ d ∈ (wordLaw (n:=n) (m:=m) F G e).outcomes, |X d| ≤ Z)
    (hV : 2*π*A*Z ≤ V) (hM : 2*(1+2*V) ≤ (2:ℝ)^M) :
    (readingPackets F G r r' a b 1 u X).Valid V h 1 M := by
  have hπ := Real.pi_pos
  have hfactor : 1 ≤ h*(2*π*A) := by
    have ht : 1 ≤ 2*π := by linarith only [Real.two_le_pi]
    rw [mul_left_comm]
    exact one_le_mul_of_one_le_of_one_le ht hscale
  have he (d : (Fin n → ℕ) × (Fin m → ℕ)) :
      -(2*π*projected Q Q' r r' 1 u d) = -(2*π*A) * X d := by
    rw [hX]; ring
  refine ⟨(bits (Fin n) (Fin m)).nonneg,(bits (Fin n) (Fin m)).mass,?_,?_,?_,?_,hM⟩
  · intro e _ l d hd
    change |-(2*π*projected Q Q' r r' 1 u d)| ≤ V
    rw [he,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*π*A)]
    exact (mul_le_mul_of_nonneg_left (hZ e d hd) (by positivity)).trans hV
  · intro e _ l d hd
    exact ((wordLaw F G e).norm_amplitude (jointNumerator Q Q' r r')
      (projected Q Q' r r' a b) l hd).le
  · intro e _ l
    exact (environment_flat (fun _ : Fin n => F) (fun _ : Fin m => G)
      (fun _ => hp) (fun _ => hp') hr hr' hc e).mass l
  · intro e _ l d _ y _
    change |X d - X y| ≤ (1:ℕ)*h*
      (1 + |-(2*π*projected Q Q' r r' 1 u d) - -(2*π*projected Q Q' r r' 1 u y)|)
    rw [Nat.cast_one,one_mul,he,he,← mul_sub,abs_mul,abs_neg,
      abs_of_pos (by positivity : 0 < 2*π*A)]
    linarith only [hh,mul_le_mul_of_nonneg_right hfactor (abs_nonneg (X d-X y))]

end

end Erdos1110.GridLaw.Switch

end PackingPacketLaw

section PackingSlotPressure

/-!
Raw pressure for each conditioned physical interval. The only analytic
input is a bound for the finite, common-tape energy of the two readings
at the final slope. All constants may depend on the requested rate.
-/

open Finset Filter Real Erdos1110.Packing Erdos1110.Extraction
open Erdos1110.GridLaw.Switch

namespace Erdos1110.TwoStart.SlotModel

noncomputable section

variable {Ω Α : Type*} [Zero Α] {W V : Finset Ω} {C : Ω → ℕ → Α}
    {slope : ℕ → ℝ} {T t H : ℕ} {B A η : ℝ}
    {w : Ω → ℕ → ℝ} {P P' : GridLaw ℕ} (m : SlotModel W C T B slope)

private theorem mesh_wings {R : Type*} {root : Ω → R} {K : ℕ}
    (ht : t+H ≤ T) (hV : V ⊆ W)
    (hpast : ∀ a ∈ V, ∀ b ∈ V, Agrees C 0 t a b)
    (eL : m.L.Expansion T B) (eR : m.R.Expansion T B)
    (hL : ∀ i < m.L.cut T, 2*m.L.Q ≤ m.L.P i) (hR : ∀ i < m.R.cut T, 2*m.R.Q ≤ m.R.P i)
    (hK : exp (B+B) ≤ K)
    (hr : ∀ a b, root a = root b → (m.block t H ht).left.SameRoot a b ∧
      (m.block t H ht).right.SameRoot a b) :
    MeshWing V (m.timeAt t) root (fun a => m.L.slice (m.left a) t H ht) K (exp H) ∧
    MeshWing V (m.timeAt t) root (fun a => m.R.slice (m.right a) t H ht) K (exp H) := by
  obtain ⟨_,hu,hs,hs'⟩ := m.speed_bounds (show t ≤ T by omega)
  obtain ⟨b,hb⟩ := m.right_line ht hV
    (fun a ha c hc i hi => hpast a ha c hc i (mem_Ico.mpr ⟨Nat.zero_le _,hi⟩))
  constructor
  · refine ⟨m.L.hq,?_,fun _ _ => m.L.hc _,fun a _ c _ h => (hr a c h).1,
      1,-(1/2:ℝ),zero_le_one,fun a _ => m.left_line ht a,?_⟩
    · intro i hi
      exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans (hL _ (m.L.local_index ht hi))
    · exact m.L.mesh_speed eL ht hu hK le_rfl
  · refine ⟨m.R.hq,?_,fun _ _ => m.R.hc _,fun a _ c _ h => (hr a c h).2,
      slope t,b,(exp_pos _).le.trans hs,hb,?_⟩
    · intro i hi
      exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans (hR _ (m.R.local_index ht hi))
    · exact m.R.mesh_speed eR ht hs' hK le_rfl

private theorem projection_bound
    (F : GridLaw.Switch P m.L.Q) (G : GridLaw.Switch P' m.R.Q)
    (ht : t+H ≤ T) (eL : m.L.Expansion T B) (eR : m.R.Expansion T B)
    (hL : ∀ i < m.L.cut T, 2*m.L.Q ≤ m.L.P i) (hR : ∀ i < m.R.cut T, 2*m.R.Q ≤ m.R.P i)
    (dL : ∀ i < m.L.cut T, ∀ d ∈ P.outcomes, d ≤ m.L.P i)
    (dR : ∀ i < m.R.cut T, ∀ d ∈ P'.outcomes, d ≤ m.R.P i)
    (e : (Fin (m.L.run t H) → Bool) × (Fin (m.R.run t H) → Bool))
    (d : (Fin (m.L.run t H) → ℕ) × (Fin (m.R.run t H) → ℕ))
    (hd : d ∈ (wordLaw F G e).outcomes) : |m.finalProjection t H d| ≤ 2 + exp (3*B)*2 := by
  simp only [wordLaw, environment, GridLaw.prod, mem_product, GridLaw.pi,
    Fintype.mem_piFinset, altered_outcomes] at hd
  obtain ⟨hs,hs'⟩ := m.finalSlope_bounds eL eR ht
  exact Local.projected_reading_le (P:=m.L.shift t) (P':=m.R.shift t)
    hs hs' d.1 d.2 m.L.hq m.R.hq
    (fun _ hi => hL _ (m.L.local_index ht hi)) (fun _ hi => hR _ (m.R.local_index ht hi))
    (fun i => dL _ (m.L.local_index ht i.isLt) _ (hd.1 i))
    (fun i => dR _ (m.R.local_index ht i.isLt) _ (hd.2 i))

/-- Uniform conditional raw-slot upper bound. For each requested rate
the estimate applies simultaneously to all sufficiently long intervals,
all schedules of the stated type and all choices of the earlier symbols. -/
theorem local_pressure (B A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C : Ω → ℕ → Α}
      {T : ℕ} {slope : ℕ → ℝ} (m : SlotModel W C T B slope)
      {w : Ω → ℕ → ℝ} {P P' : GridLaw ℕ}
      (F : GridLaw.Switch P m.L.Q) (G : GridLaw.Switch P' m.R.Q),
      ∀ {p q D D' : ℕ}, m.L.Budget T p D 1 → m.R.Budget T q D' 1 →
      m.Labels w F.star G.star →
      m.L.Expansion T B → m.R.Expansion T B →
      (∀ i < m.L.cut T, 2*m.L.Q ≤ m.L.P i) → (∀ i < m.R.cut T, 2*m.R.Q ≤ m.R.P i) →
      (∀ i < m.L.cut T, ∀ d ∈ P.outcomes, d ≤ m.L.P i) → (∀ i < m.R.cut T, ∀ d ∈ P'.outcomes, d ≤ m.R.P i) →
      P.Balanced 1 m.L.Q → P'.Balanced 1 m.R.Q → Nat.Coprime m.L.Q m.R.Q →
      ∀ t : ℕ, t+H ≤ T → m.BlockEnergy F G t H A (η/2) →
      LocalBound W C w t (t+H) (exp (η*H)) := by
  let Z := 2 + exp (3*B)*2
  let Y := 2*π*exp B * Z
  have hY : 0 ≤ Y := by unfold Y Z; positivity
  obtain ⟨K,hK,estimate⟩ := physical_mesh hY hη B A
  filter_upwards [estimate] with H est
  obtain ⟨M,hM,cost⟩ := est
  intro Ω Α inst W C T slope m w P P' F G p q D D' bl br labels eL eR hL hR dL dR hp hp' hc t ht hen
  let : NeZero m.L.Q := ⟨m.L.hq.ne'⟩
  let : NeZero m.R.Q := ⟨m.R.hq.ne'⟩
  obtain ⟨h,hh,hscale,hhi,henergy⟩ := hen
  obtain ⟨label,same,weights⟩ := labels t H ht
  let n := m.L.run t H
  let n' := m.R.run t H
  let root (a : Ω) := (ZMod.chineseRemainder (hc.pow n n')).symm (label a)
  let r := cols (m.L.shift t)
  let r' := cols (m.R.shift t)
  have hcp : ∀ i < n, Nat.Coprime (r i) m.L.Q :=
    fun i _ => GridLaw.cols_coprime (P:=m.L.shift t) (n:=i)
      (fun _ _ => (m.L.hc _).symm) i le_rfl
  have hcp' : ∀ i < n', Nat.Coprime (r' i) m.R.Q :=
    fun i _ => GridLaw.cols_coprime (P:=m.R.shift t) (n:=i)
      (fun _ _ => (m.R.hc _).symm) i le_rfl
  intro V hV past sep
  obtain ⟨b,hb⟩ := m.right_line ht hV
    (fun a ha c hc i hi => past a ha c hc i (mem_Ico.mpr ⟨Nat.zero_le _,hi⟩))
  let X := m.finalProjection t H
  let d := readingPackets F G r r' (-(1/2:ℝ)) b 1 (slope t) X
  have factor (y) : GridLaw.projected m.L.Q m.R.Q r r' 1 (slope t) y = m.L.gain t H * X y :=
    projected_factor r r' (slope t) (cols_pos (fun _ _ => m.L.hp _))
      (cols_pos (fun _ _ => m.R.hp _)) y
  have cap : 2*π*m.L.gain t H*Z ≤ Y*exp H := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (m.L.gain_bounds m.left_ok eL ht).2 (by positivity : 0 ≤ 2*π))
      (by unfold Z; positivity : 0 ≤ Z)) ?_
    unfold Y
    rw [exp_add]
    exact le_of_eq (by ring)
  have valid : d.Valid (Y*exp H) h 1 M :=
    readingPackets_valid F G _ _ _ hp hp' hcp hcp' hc (m.L.gain_pos t H) hh hscale
      factor (m.projection_bound F G ht eL eR hL hR dL dR) cap hM
  have dom (a : Ω) (ha : a ∈ V) :
      (∏ i ∈ Ico t (t+H), w a i) ≤ d.weight (root a) (m.timeAt t a) := by
    rw [weights a]
    have l := m.left_line ht a
    have r₀ := hb a ha
    rw [m.L.slice_start,add_comm (1*m.timeAt t a)] at l
    rw [m.R.slice_start,add_comm (slope t*m.timeAt t a)] at r₀
    rw [l,r₀]
    exact (readingPackets_star F G r r' (-(1/2:ℝ)) b 1 (slope t) (m.timeAt t a)
      X hc (label a)).le
  obtain ⟨left,right⟩ := m.mesh_wings (root:=root) ht hV past eL eR hL hR hK
    (fun a c h => same a c ((ZMod.chineseRemainder (hc.pow n n')).symm.injective h))
  have hu (a : Ω) (_ : a ∈ V) :
      0 ≤ exp H * m.timeAt t a ∧ exp H * m.timeAt t a ≤ ⌈exp H⌉₊ :=
    m.timeAt_mesh (by omega) (exp_pos _).le (Nat.le_ceil _) a
  have sum := valid.observation_sum (Nat.ceil_pos.mpr (exp_pos _)) (exp_pos _)
    (mul_nonneg hY (exp_pos _).le) hh (by decide) hu left right
    (fun a ha c hc h₁ h₂ => sep a ha c hc
      (fun _ hj => m.read (hV ha) (hV hc) (ht:=ht) ⟨h₁,h₂⟩ hj)) dom
  refine sum.trans (le_trans ?_ (cost hh hhi (m.L.run_le_length bl ht) (m.R.run_le_length br ht)))
  have bound : d.energy h ≤ exp (η/2*H) := henergy
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by positivity))
      (by positivity))) (Nat.cast_nonneg _)

end

end Erdos1110.TwoStart.SlotModel

end PackingSlotPressure

section CentresEnergy

/-!
# Physical energy tests

At a slot interval we use exactly the heights of the letters in that
interval, in reverse order. The block energy theorem and the label
identities then apply directly to the restricted model.
-/

namespace Erdos1110.GridAlphabet.Settings

open Filter TwoStart Local Real
noncomputable section

variable {p q S : ℕ} [NeZero p] [NeZero q] {G : GridAlphabet p q} {H : GridAlphabet q p}
  {μ : Settings G} {ν : Settings H} {F : G.Flip} {L : H.Flip}

omit [NeZero p] [NeZero q] in
private theorem reverse_block (G : GridAlphabet p q) {i T C : ℕ} (s : Finset ℕ)
    (v : Tape) (d : Drift (2*i) T C) (hc : v.cut = d.cut)
    (hP : ∀ a < 2*i, v.P a = (G.expanding i s).P a) (t k : ℕ) :
    (G.scheduleRise s (v.cut t) (v.run t k)).Reverses (v.shift t) (q ^ G.w) (v.run t k) := by
  apply G.schedule_reverses
  intro a ha
  apply hP
  apply lt_of_lt_of_le (Nat.add_lt_add_left ha (v.cut t))
  rw [v.end_run, hc]
  exact d.cut_le _

theorem localTests_of_energy (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip)
    (hc : Nat.Coprime p q) (energy : ∀ ε B : ℝ, 0 < ε → 1 ≤ B →
      G.LocalEnergy H ε (B+B) (exp (-(3*B))) (exp (3*B)))
    (S : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, μ.LocalTests ν F L S n η := by
  let B := G.slotBound H S
  obtain ⟨A, hA⟩ := (energy (η/2) B (by positivity) (G.slotBound_one H S)).to_blocks
  filter_upwards [hA, SlotModel.local_pressure B A hη] with n hb hp
  intro i j m _ d t ht
  refine hp d.tape (G.flipAs F d.M.left_base) (H.flipAs L d.M.right_base)
    (p := p) (q := q) d.M.left_budget d.M.right_budget d.labels
    d.M.left_expansion d.M.right_expansion d.M.left_fast d.M.right_fast
    d.M.left_digits d.M.right_digits d.M.left_balanced d.M.right_balanced
    (d.M.coprime hc) t ht ?_
  exact hb d.tape d.M.left_budget d.M.right_budget d.M.left_expansion d.M.right_expansion
    d.M.left_base d.M.right_base t ht
    (G.scheduleRise d.s.1 (d.tape.L.cut t) (d.tape.L.run t n))
    (H.scheduleRise d.s.2 (d.tape.R.cut t) (d.tape.R.run t n)) rfl rfl
    (G.schedule_binary _ _ _) (H.schedule_binary _ _ _)
    (reverse_block G d.s.1 d.tape.L (d.g.left d.s) d.M.left_cut d.M.left_column t n)
    (reverse_block H d.s.2 d.tape.R (d.g.right d.s) d.M.right_cut d.M.right_column t n) F L

end
end Erdos1110.GridAlphabet.Settings

end CentresEnergy
