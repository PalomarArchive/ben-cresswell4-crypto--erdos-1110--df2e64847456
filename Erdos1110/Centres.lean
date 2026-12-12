module

public import Erdos1110.Sampling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section TwoStartModel

/-! The finite upper count. A single pair of deterministic profiles is
used for the core that creates a separation and the longer sparse scan. -/

open Finset Real Erdos1110.Packing Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

variable {P : ℕ → ℕ} {Q n j : ℕ}

noncomputable def piece (a b : Trace P Q n) (i : ℕ) : ℝ :=
  ((a.b i - b.b i : ℤ):ℝ) * (Q:ℝ)^i / cols P (i+1)

/-- Exact backwards expansion, with the unreduced displacement left at the end. -/
theorem diff_expand (a b : Trace P Q n) (hp : ∀ i < n, 0 < P i) (hj : j ≤ n) :
    a.z 0 - b.z 0 = (∑ i ∈ range j, piece a b i) +
      (Q:ℝ)^j * (a.z j - b.z j) / cols P j := by
  induction j with
  | zero => simp [cols]
  | succ j ih =>
    rw [ih (by omega), sum_range_succ, add_assoc]
    apply congrArg (fun z : ℝ => (∑ i ∈ range j, piece a b i) + z)
    have hpj : 0 < (P j:ℝ) := by exact_mod_cast hp j hj
    have hcp : 0 < (cols P j:ℝ) := by
      exact_mod_cast cols_pos (fun i hi => hp i (show i < n by omega))
    unfold piece
    rw [cols, pow_succ]
    push_cast
    rw [← a.step j hj, ← b.step j hj]
    field_simp
    ring

/-- One wing viewed from a candidate cut. The number of differences can
be larger than the number of occupied slots by a fixed factor. -/
structure Scan (Ω : Type*) (W : Finset Ω) (p Q B N m : ℕ) (e : ℝ) where
  P : ℕ → ℕ
  n : ℕ
  path : Ω → Trace P Q n
  hp : ∀ i < n, 0 < P i
  length : n ≤ N
  powers : ∀ i < n, ∃ k ≤ N, cols P (i+1) = p^k
  coeff : ∀ a ∈ W, ∀ b ∈ W, ∀ i < n, |(path a).b i - (path b).b i| ≤ (B:ℤ)
  sparse : ∀ a ∈ W, ∀ b ∈ W,
    ((range n).filter fun i => (path a).b i ≠ (path b).b i).card ≤ m
  drift : (Q:ℝ)^n / cols P n ≤ e

/-- A common cut for a bounded positive core and a longer scan.
The two wings may use different bases and row powers. -/
structure View (Ω Α : Type*) (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (i K p q Q₁ Q₂ A N count : ℕ) (e σ κ : ℝ) where
  h : ℝ
  core : Block Ω h σ
  roots : ∃ (Λ : Type) (_ : Fintype Λ), Nonempty (CoreData Λ core W c w i (i+K+1) κ)
  left : Scan Ω W p Q₁ A N count e
  right : Scan Ω W q Q₂ A N count e
  same : ∀ a ∈ W, (left.path a).z 0 = (core.left.path a).z 0
  slope : ∀ a ∈ W, ∀ b ∈ W, Agrees c 0 i a b →
    (right.path a).z 0 - (right.path b).z 0 = σ * ((left.path a).z 0 - (left.path b).z 0)

variable {x : ℕ → ℕ} {h : ℕ → ℝ} {m K M i l k d r : ℕ} {δ Z : ℝ}

theorem window_is_prefix (hx : StrictMono x) (hi : GoodCore x h m K M δ i)
    (hl : M ≤ l) : ∃ j, i + K < j ∧ j ≤ m ∧ window x m (x i) l = Ico i j := by
  obtain ⟨him,hik,-⟩ := hi
  have ht : ∃ j, m ≤ j ∨ x i + l ≤ x j := ⟨m, Or.inl le_rfl⟩
  let j := Nat.find ht
  have hj : m ≤ j ∨ x i + l ≤ x j := Nat.find_spec ht
  have hjm : j ≤ m := Nat.find_min' ht (Or.inl le_rfl)
  have hji : i + K < j := by
    by_contra! hji
    have := hx.monotone hji
    omega
  refine ⟨j,hji,hjm,?_⟩
  ext a
  rw [mem_window, mem_Ico]
  constructor
  · rintro ⟨ha,h₁,h₂⟩
    refine ⟨hx.le_iff_le.mp h₁,?_⟩
    by_contra! hja
    have := hx.monotone hja
    omega
  · rintro ⟨ha,haj⟩
    have ha' : ¬(m ≤ a ∨ x i + l ≤ x a) := Nat.find_min ht haj
    exact ⟨by omega, hx.monotone ha, by omega⟩

variable {Ω Α : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}

/-- Number of sparse terms allowed by an upper bound on local pressure. -/
theorem terms_le (hx : StrictMono x) (hi : GoodCore x (mark W c w) m K M δ i)
    (hk : M ≤ k) (hδ : 0 < δ)
    (hl : (∑ u ∈ window x m (x i) k, mark W c w u) ≤ Z)
    (hZ : (d:ℝ)*Z ≤ (r:ℝ)*δ) :
    d * (window x m (x i) k).card ≤ r := by
  obtain ⟨j,hij,hjm,hw⟩ := window_is_prefix hx hi hk
  rw [hw] at hl
  rw [hw,Nat.card_Ico]
  have hp := (hi.2.2 j (by omega) hjm).trans hl
  have h := (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg d)).trans hZ
  rw [← mul_assoc] at h
  exact_mod_cast le_of_mul_le_mul_right h hδ

end Erdos1110.TwoStart

end TwoStartModel

section UpperDefs

/-! # Uniform inputs for the upper count on every candidate sublist -/

open Finset Real Erdos1110.Packing Erdos1110.Extraction

namespace Erdos1110.TwoStart

variable {Ω Α : Type*}

/-- The same local model parameters work for every separated family with a
common past, after moving the first candidate rank to zero. -/
def UniformViews (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (x : ℕ → ℕ) (m K M p q Q₁ Q₂ A D d : ℕ) (B δ κ : ℝ) (slope : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ V ⊆ W, V.Nonempty →
    (∀ u ∈ V, ∀ v ∈ V, Agrees c 0 a u v) → Separated c a b V →
    ∀ k ≥ M, ∀ i ∈ goodStarts (fun j => x (a+j))
      (mark V (fun u j => c u (a+j)) (fun u j => w u (a+j))) (b-a) K M δ k,
      Nonempty (View Ω Α V (fun u j => c u (a+j)) (fun u j => w u (a+j))
        i K q p Q₁ Q₂ A (D*(k+1))
        (d*(window (fun j => x (a+j)) (b-a) (x (a+i)) k).card)
        (exp (B-(k:ℝ))) (slope (x (a+i))) κ)

/-- A bound on the local mark sum at the same sublists and horizons. -/
def UniformLocal (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (x : ℕ → ℕ) (m K M : ℕ) (δ : ℝ) (cap : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ V ⊆ W, V.Nonempty →
    (∀ u ∈ V, ∀ v ∈ V, Agrees c 0 a u v) → Separated c a b V →
    ∀ k ≥ M, ∀ i ∈ goodStarts (fun j => x (a+j))
      (mark V (fun u j => c u (a+j)) (fun u j => w u (a+j))) (b-a) K M δ k,
      (∑ u ∈ window (fun j => x (a+j)) (b-a) (x (a+i)) k,
        mark V (fun v j => c v (a+j)) (fun v j => w v (a+j)) u) ≤ cap k

end Erdos1110.TwoStart

end UpperDefs

section Efficient

/-! A sparse sum is specified by two small subsets. The first is the
graph of the integer coefficients. The second contains the shifted
exponents `i + k i`, which are strictly increasing with i. -/

namespace Erdos1110.TwoStart
open Finset Filter Real
open scoped Classical
noncomputable section

def sparseSubsets {α : Type*} (s : Finset α) (r : ℕ) :=
  s.powerset.filter (fun t => t.card ≤ r)

def unshift (I J : Finset ℕ) : ℕ → ℕ :=
  Classical.epsilon (fun f : ℕ → ℕ => StrictMonoOn f ↑I ∧ I.image f = J)

private theorem unshift_eq {I : Finset ℕ} {f : ℕ → ℕ} (hf : StrictMonoOn f ↑I)
    (i : ℕ) (hi : i ∈ I) : unshift I (I.image f) i = f i := by
  let g := unshift I (I.image f)
  have h : StrictMonoOn g ↑I ∧ I.image g = I.image f :=
    Classical.epsilon_spec (show ∃ u : ℕ → ℕ, StrictMonoOn u ↑I ∧ I.image u = I.image f
      from ⟨f,hf,rfl⟩)
  change g i = f i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_trichotomy (g i) (f i) with hl|he|hu
    · obtain ⟨j,hj,hji⟩ := mem_image.mp
        (show g i ∈ I.image f from h.2 ▸ mem_image_of_mem g hi)
      have hj' := (hf.lt_iff_lt hj hi).mp (hji.symm ▸ hl)
      exact ((h.1 hj hi hj').ne ((ih j hj' hj).trans hji)).elim
    · exact he
    · obtain ⟨j,hj,hji⟩ := mem_image.mp
        (show f i ∈ I.image g from h.2.symm ▸ mem_image_of_mem f hi)
      have hj' := (h.1.lt_iff_lt hj hi).mp (hji.symm ▸ hu)
      exact ((hf hj hi hj').ne ((ih j hj' hj).symm.trans hji)).elim

def decode (p Q : ℕ) (c : Finset (ℕ × ℤ) × Finset ℕ) : ℝ :=
  ∑ a ∈ c.1, (a.2:ℝ)*(Q:ℝ)^a.1 /
    (p:ℝ)^(unshift (c.1.image Prod.fst) c.2 a.1 - a.1)

/-- Dictionary of sums with at most r terms in a bounded window. -/
def Efficient (p Q A N r : ℕ) : Finset ℝ :=
  ((sparseSubsets (range N ×ˢ Icc (-(A:ℤ)) A) r) ×ˢ
     sparseSubsets (range (2*N)) r).image (decode p Q)

theorem mem_Efficient {p Q A N r : ℕ} {I : Finset ℕ} {z : ℕ → ℤ} {k : ℕ → ℕ}
    (hI : I ⊆ range N) (hr : I.card ≤ r) (hz : ∀ i ∈ I, |z i| ≤ (A:ℤ))
    (hk : ∀ i ∈ I, k i ≤ N) (hm : MonotoneOn k ↑I) :
    (∑ i ∈ I, (z i:ℝ)*(Q:ℝ)^i/(p:ℝ)^(k i)) ∈ Efficient p Q A N r := by
  let a (i : ℕ) := (i,z i)
  let f (i : ℕ) := i+k i
  have hf : StrictMonoOn f ↑I := by
    intro i hi j hj hij
    exact Nat.add_lt_add_of_lt_of_le hij (hm hi hj hij.le)
  refine mem_image.mpr ⟨(I.image a,I.image f),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · refine mem_filter.mpr ⟨mem_powerset.mpr ?_,card_image_le.trans hr⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨hI hi,mem_Icc.mpr (abs_le.mp (hz i hi))⟩
  · refine mem_filter.mpr ⟨mem_powerset.mpr ?_,card_image_le.trans hr⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hn := mem_range.mp (hI hi)
    have hb := hk i hi
    exact mem_range.mpr (show f i < 2*N by unfold f; omega)
  · have hfst : (I.image a).image Prod.fst = I := by
      rw [image_image]
      exact image_id'
    have hinj : Set.InjOn a ↑I := fun _ _ _ _ h => congrArg Prod.fst h
    simp only [decode,hfst]
    rw [sum_image hinj]
    refine sum_congr rfl fun i hi => ?_
    simp only [a,unshift_eq hf i hi,f,Nat.add_sub_cancel_left]

private theorem card_sparseSubsets {α : Type*} (s : Finset α) (r : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ((sparseSubsets s r).card:ℝ) ≤ exp (δ*s.card + (-log δ)*r) := by
  have hh : ((sparseSubsets s r).card:ℝ) * δ^r ≤ exp (δ*s.card) := by
    calc
      _ = ∑ _t ∈ sparseSubsets s r, δ^r := by simp
      _ ≤ ∑ t ∈ sparseSubsets s r, δ^t.card :=
        sum_le_sum (fun _ ht => pow_le_pow_of_le_one hδ.le hδ' (mem_filter.mp ht).2)
      _ ≤ ∑ t ∈ s.powerset, δ^t.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (1+δ)^s.card := by
        simpa using (prod_one_add (f:=fun _ : α => δ) s).symm
      _ ≤ _ := by
        rw [mul_comm,exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp δ]) _
  apply (mul_le_mul_iff_left₀ (pow_pos hδ r)).mp
  have h : δ^r = exp (r * log δ) := by rw [exp_nat_mul,exp_log hδ]
  simpa only [h,← exp_add,show δ*s.card + (-log δ)*r + r*log δ = δ*s.card by ring] using hh

private theorem card_dictionary (p Q A N r : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ((Efficient p Q A N r).card:ℝ) ≤
      exp (δ * (N * (((Icc (-(A:ℤ)) A).card:ℝ)+2)) + 2 * (-log δ) * r) := by
  unfold Efficient
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,Nat.cast_mul]
  refine (mul_le_mul (card_sparseSubsets _ _ hδ hδ') (card_sparseSubsets _ _ hδ hδ')
    (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,card_product,card_range,card_range]
  push_cast
  congr 1
  ring

/-- At any prescribed exponential rate a sufficiently small fixed
proportion of nonzero entries can be coded within that rate. -/
theorem card_Efficient (p Q A D : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ c*j →
      ((Efficient p Q A (D*(j+1)) r).card:ℝ) ≤ exp (η*j) := by
  let S := ((Icc (-(A:ℤ)) A).card:ℝ)+2
  have hs : 0 < S := by unfold S; positivity
  let B := 2*(D:ℝ)*S+1
  have hB : 0 < B := by unfold B; positivity
  let δ := min 1 (η/(2*B))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hd : δ*(2*B) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let L := -log δ
  have hL : 0 ≤ L := neg_nonneg.mpr (log_nonpos hδ.le hδ')
  let c := η/(4*(L+1))
  have hc : 0 < c := by unfold c; positivity
  have he : c*(4*(L+1)) = η := div_mul_cancel₀ _ (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  intro r hr
  refine (card_dictionary p Q A _ r hδ hδ').trans (exp_le_exp.mpr ?_)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hN : ((D*(j+1):ℕ):ℝ) * S ≤ B*j := by
    push_cast
    unfold B
    linarith [mul_le_mul_of_nonneg_right hj' (show 0 ≤ (D:ℝ)*S by positivity)]
  change δ * (((D*(j+1):ℕ):ℝ) * S) + 2*L*r ≤ η*j
  linarith [mul_le_mul_of_nonneg_left hN hδ.le, mul_le_mul_of_nonneg_left hr hL,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) j),
    congrArg (fun x : ℝ => x*j) he, mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) j)]

end
end Erdos1110.TwoStart

end Efficient

section PackingDenseDefs

/-!
The local count hypothesis is tested separately on each shifted rank
interval, fixing its earlier symbols before taking prefix maxima.
-/

open Finset Erdos1110.Extraction

namespace Erdos1110.Packing

def DenseUpper {Ω Α : Type*} (W : Finset Ω) (c : Ω → ℕ → Α)
    (w : Ω → ℕ → ℝ) (x : ℕ → ℕ) (m K J : ℕ) (δ η : ℝ) (j R : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ m → ∀ V : Finset Ω, V ⊆ W → V.Nonempty →
    (∀ u ∈ V, ∀ v ∈ V, Agrees c 0 a u v) → Separated c a b V →
    UpperCount (fun i => x (a + i))
      (mark V (fun ω i => c ω (a+i)) (fun ω i => w ω (a+i)))
      (b-a) K (2^J) δ (fun t => Real.exp (η * (t:ℝ))) j (R*(j+1))

end Erdos1110.Packing

end PackingDenseDefs

section UpperCount

/-! # Separation of slopes at an unbounded set of scales

The local column product limits the first exponent linearly in the
distance between starts. This is the only growth estimate needed to
apply Dirichlet approximation.
-/

open Real

namespace Erdos1110.TwoStart

/-- The relative gap from a Dirichlet approximation at scale t. -/
def UpperScale (p q : ℕ) (B C : ℝ) (t : ℕ) : Prop :=
  ∀ j k : ℕ, 0 < j → (j:ℝ) ≤ (2*B/log p) * (2:ℝ)^t →
    exp (-(C * B * (2*((t:ℝ)+1)))) ≤ |(p:ℝ)^j/(q:ℝ)^k - 1|

/-- This choice is independent of the observation space and of all sublists. -/
theorem upper_scales {p q : ℕ} {B : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ t ≥ N, UpperScale p q B C t := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp)
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨C,hC,good,hgood,hscale⟩ :=
    good_scales (D := 2*B/log p) hp hq hc (by positivity) hB
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨t,ht,hg⟩ := hgood N
  exact ⟨t,ht,hscale t hg⟩

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {sym : Ω → ℕ → Α}
    {p q D₀ T i j t : ℕ} {B C : ℝ} {slope : ℕ → ℝ}

theorem SlotModel.upper_gap (v : SlotModel W sym T B slope)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hg : Grid p q B D₀ slope) (hs : UpperScale p q B C t)
    (hij : i < j) (hj : j ≤ T) (hD : D₀ ≤ j-i) (ht : j-i < 2^t) :
    pitch B C t ≤ |slope j - slope i| := by
  obtain ⟨a,b,he,ha,_⟩ := hg i j hij hD
  have hk : i + (j-i) = j := Nat.add_sub_of_le hij.le
  have ha' : 0 < a := by
    by_contra! h
    have hm : 0 < ((j-i:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
    rw [Nat.eq_zero_of_le_zero h, pow_zero, log_one, mul_zero] at ha
    exact hm.not_ge ha
  have hcap := (v.local_ratio (j:=a) (k:=b) (t:=i) (D:=j-i) hc (by omega : 0 < q)
    (by rw [hk,he]) (by rw [hk]; exact hj)).1
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hlog : (a:ℝ) * log p ≤ 2*height B (j-i) := by
    rw [← log_pow]
    exact (log_le_iff_le_exp (pow_pos (zero_lt_one.trans hp') _)).mpr hcap
  have hd : (1:ℝ) + ((j-i:ℕ):ℝ) ≤ (2:ℝ)^t := by
    exact_mod_cast (show 1+(j-i) ≤ 2^t by omega)
  have hbound : (a:ℝ) ≤ 2*B/log p * (2:ℝ)^t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos hp')]
    rw [height, ← mul_assoc] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left hd
      (mul_nonneg (by norm_num) (zero_le_one.trans v.hB)))
  have hlo := (v.bounded i (hij.le.trans hj)).1
  have hpos := (exp_pos _).le.trans hlo
  rw [he, ← sub_one_mul, abs_mul, abs_of_nonneg hpos, mul_comm]
  exact mul_le_mul hlo (hs a b ha' hbound) (exp_pos _).le hpos

end Erdos1110.TwoStart

/-! # Coding both sides of a separated pair in the efficient dictionary

The cumulative column powers are automatically monotone, even when
some consecutive powers coincide.
-/

open Finset Real Erdos1110.Packing Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

variable {P : ℕ → ℕ} {p q Q n N A m k i K M Q₁ Q₂ count r : ℕ}

lemma diff_in_efficient (a b : Trace P Q n) (hp : 1 < p)
    (hP : ∀ i < n, 0 < P i) (hn : n ≤ N)
    (hexp : ∀ i < n, ∃ k ≤ N, cols P (i+1) = p^k)
    (hc : ∀ i < n, |a.b i - b.b i| ≤ (A:ℤ))
    (hs : ((range n).filter fun i => a.b i ≠ b.b i).card ≤ r) :
    ∃ z ∈ Efficient p Q A N r,
      a.z 0 - b.z 0 = z + (Q:ℝ)^n * (a.z n - b.z n) / cols P n := by
  let I := (range n).filter fun i => a.b i ≠ b.b i
  let z := fun i => a.b i - b.b i
  have hI : I ⊆ range N := (filter_subset _ _).trans (range_mono hn)
  have hil (i) (hi : i ∈ I) := mem_range.mp (mem_filter.mp hi).1
  have hchoose (i : ℕ) : ∃ e : ℕ, e ≤ N ∧ (i < n → cols P (i+1) = p^e) := by
    by_cases h : i < n
    · obtain ⟨e,he,he'⟩ := hexp i h
      exact ⟨e,he,fun _ => he'⟩
    · exact ⟨0,Nat.zero_le _,fun hi => (h hi).elim⟩
  choose e he he' using hchoose
  have hm : MonotoneOn e ↑I := by
    intro i hi j hj hij
    have hle : p ^ e i ≤ p ^ e j := by
      rw [← he' i (hil i hi), ← he' j (hil j hj)]
      exact Nat.le_of_dvd (cols_pos (fun u hu => hP u (hu.trans_le (hil j hj))))
        (cols_dvd P (Nat.succ_le_succ hij))
    exact (pow_le_pow_iff_right₀ hp).mp hle
  have hmem := mem_Efficient (p:=p) (Q:=Q) (z:=z) (k:=e) hI hs
    (fun i hi => hc i (hil i hi)) (fun i _ => he i) hm
  refine ⟨_, hmem, ?_⟩
  rw [diff_expand a b hP le_rfl]
  congr 1
  calc
    _ = ∑ i ∈ I, piece a b i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      have heq : a.b i = b.b i := by
        by_contra h
        exact hni (mem_filter.mpr ⟨hi,h⟩)
      simp [piece,heq]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp only [piece,z,he' i (hil i hi),Nat.cast_pow]

variable {Ω Α : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
    {x : ℕ → ℕ} {σ κ δ B ε : ℝ}

lemma Scan.efficient (s : Scan Ω W p Q A N m ε) (hp : 1 < p) {a b : Ω} (ha : a ∈ W) (hb : b ∈ W)
    (hr : m ≤ r) :
    ∃ z ∈ Efficient p Q A N r,
      |(s.path a).z 0 - (s.path b).z 0 - z| ≤ ε := by
  obtain ⟨z,hz,he⟩ := diff_in_efficient (s.path a) (s.path b) hp s.hp s.length s.powers
    (s.coeff a ha b hb) ((s.sparse a ha b hb).trans hr)
  refine ⟨z,hz,?_⟩
  have hc : |(s.path a).z s.n - (s.path b).z s.n| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [(s.path a).cent s.n le_rfl,(s.path b).cent s.n le_rfl]
  rw [he,add_sub_cancel_left,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (Q:ℝ)^s.n by positivity),
    abs_of_nonneg (show 0 ≤ (cols s.P s.n:ℝ) by positivity)]
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hc) (Nat.cast_nonneg _)) s.drift

lemma View.efficient
    (v : View Ω Α W c w i K q p Q₁ Q₂ A N count (exp (B-(k:ℝ))) σ κ)
    (hp : 1 < p) (hq : 1 < q)
    (hW : W.Nonempty) (hw : ∀ a ∈ W, ∀ u < m, 0 < w a u ∧ w a u ≤ 1)
    (hK : log 5 < ((K:ℝ)+1)*δ)
    (hi : GoodCore x (mark W c w) m K M δ i)
    (hσ : 0 ≤ σ) (hσ' : 1+σ ≤ exp B)
    (hsmall : exp (B-(k:ℝ)) ≤ κ/2) (hr : count ≤ r) :
    Approx (Efficient q Q₁ A N r) (Efficient p Q₂ A N r)
      σ (κ/2) (exp (2*B-(k:ℝ))) := by
  obtain ⟨Λ,inst,⟨D⟩⟩ := v.roots
  let : Fintype Λ := inst
  obtain ⟨a,ha,b,hb,hpre,hsep⟩ := D.separated hi hK hW hw
  obtain ⟨u,hu,h₁⟩ := v.left.efficient hq ha hb hr
  obtain ⟨z,hz,h₂⟩ := v.right.efficient hp ha hb hr
  rw [v.slope a ha b hb hpre] at h₂
  unfold Wing.dif at hsep
  rw [← v.same a ha, ← v.same b hb] at hsep
  exact approx_of_pair hsep hσ hσ' hsmall hu hz h₁ h₂

end Erdos1110.TwoStart

/-! # A qualitative pressure bound suffices for the two sparse codes -/

open Filter Real

namespace Erdos1110.TwoStart

/-- A sublinear uniform bound for the local sum of marks. -/
def SublinearCap (cap : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, cap k ≤ ε*(k:ℝ)

variable {δ η : ℝ} {cap : ℕ → ℝ} {t k R D₀ : ℕ}

private lemma tag_cost (D₀ : ℕ) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, (D₀:ℝ)+1 ≤ exp (η*t/2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(D₀:ℝ)/η)
  filter_upwards [eventually_ge_atTop N] with t ht
  have hu := (div_lt_iff₀ hη).mp
    (hN.trans_le (Nat.cast_le.mpr ht : (N:ℝ) ≤ t))
  exact (show (D₀:ℝ)+1 ≤ η*t/2+1 by linarith).trans (add_one_le_exp _)

private lemma length_large (hR : 0 < R) (t : ℕ) : t ≤ R*(t+1) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hR)

private lemma half_budget (hR : 0 < R) (hη : 0 < η) (ht : 1 ≤ t) :
    η/(8*(R:ℝ))*((R*(t+1):ℕ):ℝ) ≤ η*t/4 := by
  push_cast
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [← mul_assoc, show η/(8*(R:ℝ))*R = η/8 by field_simp]
  linarith [mul_le_mul_of_nonneg_left ht' hη.le]

/-- A single number of allowed terms works for both wings and every starting
position, for all sufficiently large indices. -/
lemma efficient_budget (p q Q₁ Q₂ A D d D₀ : ℕ) (hR : 0 < R)
    (hδ : 0 < δ) (hη : 0 < η) (hcap : SublinearCap cap) :
    ∀ᶠ t : ℕ in atTop, ∃ r : ℕ,
      (d:ℝ) * cap (R*(t+1)) ≤ (r:ℝ)*δ ∧
      (((D₀+1) * ((Efficient q Q₁ A (D*(R*(t+1)+1)) r).card *
        (Efficient p Q₂ A (D*(R*(t+1)+1)) r).card) : ℕ) : ℝ) ≤ exp (η*t) := by
  let θ := η/(8*(R:ℝ))
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨a,ha,h₁⟩ := card_Efficient q Q₁ A D θ hθ
  obtain ⟨b,hb,h₂⟩ := card_Efficient p Q₂ A D θ hθ
  let c := min a b / 2
  have hc : 0 < c := half_pos (lt_min ha hb)
  have hca : 2*c ≤ a := by unfold c; linarith [min_le_left a b]
  have hcb : 2*c ≤ b := by unfold c; linarith [min_le_right a b]
  have hbig : Tendsto (fun t : ℕ => R*(t+1)) atTop atTop :=
    tendsto_atTop_mono (length_large hR) tendsto_id
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  filter_upwards [tag_cost D₀ hη, eventually_ge_atTop 1, eventually_ge_atTop N,
    hbig.eventually h₁, hbig.eventually h₂,
    hbig.eventually (hcap (c*δ/((d:ℝ)+1)) (by positivity))]
    with t htag ht hNt h₁' h₂' hsmall
  let k := R*(t+1)
  let r := ⌈c*(k:ℝ)⌉₊
  have hlow : 1 ≤ c*k := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hN.le.trans (Nat.cast_le.mpr
      (hNt.trans (length_large hR t))))
  have hhigh : (r:ℝ) ≤ 2*c*k := by
    have hh : (r:ℝ) < c*k+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨r,?_,?_⟩
  · calc
      _ ≤ (d:ℝ) * (c*δ/((d:ℝ)+1)*k) :=
        mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
      _ ≤ ((d:ℝ)+1) * (c*δ/((d:ℝ)+1)*k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = c*k*δ := by
        rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)]
        ring
      _ ≤ (r:ℝ)*δ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ.le
  · have hleft := h₁' r (hhigh.trans (mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg k)))
    have hright := h₂' r (hhigh.trans (mul_le_mul_of_nonneg_right hcb (Nat.cast_nonneg k)))
    push_cast
    have hh : θ*k ≤ η*t/4 := half_budget hR hη ht
    calc
      _ ≤ exp (η*t/2) * (exp (θ*k) * exp (θ*k)) :=
        mul_le_mul htag (mul_le_mul hleft hright (Nat.cast_nonneg _) (exp_pos _).le)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (exp_pos _).le
      _ ≤ exp (η*t) := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [hh]

end Erdos1110.TwoStart

/-! # Upper counts on unbounded scales

At a selected scale the slope grid separates all but a bounded group of
neighbouring slots. Each good start supplies a pair of efficient codes.
Their number is subexponential in the scale index by qualitative local
pressure alone. All choices are uniform over shifts of the candidate list.
-/

open Finset Real Filter Erdos1110.Packing Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

variable {Ω Α : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
    {x : ℕ → ℕ} {m K M J p q Q₁ Q₂ A N D d k D₀ t r R : ℕ}
    {κ δ B C Z η : ℝ} {slope : ℕ → ℝ}

lemma upper_count_at (hp : 1 < p) (hq : 1 < q) (hx : StrictMono x) (hW : W.Nonempty)
    (hw : ∀ a ∈ W, ∀ u < m, 0 < w a u ∧ w a u ≤ 1)
    (hδ : 0 < δ) (hK : log 5 < ((K:ℝ)+1)*δ) (hk : M ≤ k) (hκ : 0 < κ)
    (hsmall : exp (B-(k:ℝ)) ≤ κ/2) (hspace : 2*exp (2*B-(k:ℝ)) < pitch B C t*(κ/2))
    (hslope : ∀ i < m, exp (-B) ≤ slope (x i) ∧ 1+slope (x i) ≤ exp B)
    (hgap : ∀ i j, i < j → j < m → D₀ ≤ x j - x i → x j - x i < 2^t →
      pitch B C t ≤ |slope (x j) - slope (x i)|)
    (hl : ∀ i ∈ goodStarts x (mark W c w) m K M δ k,
      (∑ u ∈ window x m (x i) k, mark W c w u) ≤ Z)
    (hZ : (d:ℝ)*Z ≤ (r:ℝ)*δ)
    (hview : ∀ i ∈ goodStarts x (mark W c w) m K M δ k,
      Nonempty (View Ω Α W c w i K q p Q₁ Q₂ A N (d*(window x m (x i) k).card)
        (exp (B-(k:ℝ))) (slope (x i)) κ))
    (hbudget : (((D₀+1) * ((Efficient q Q₁ A N r).card *
        (Efficient p Q₂ A N r).card) : ℕ) : ℝ) ≤ exp (η*t)) :
    UpperCount x (mark W c w) m K M δ (fun u => exp (η*u)) t k := by
  intro y
  let S := goodStarts x (mark W c w) m K M δ k ∩ window x m y (2^t)
  have hap : ∀ i ∈ S, Approx (Efficient q Q₁ A N r) (Efficient p Q₂ A N r)
      (slope (x i)) (κ/2) (exp (2*B-(k:ℝ))) := by
    intro i hi
    have hgood := (mem_inter.mp hi).1
    have hc := (mem_goodStarts.mp hgood).1
    obtain ⟨v⟩ := hview i hgood
    obtain ⟨hs,hs'⟩ := hslope i (mem_window.mp (mem_inter.mp hi).2).1
    exact v.efficient hp hq hW hw hK hc ((exp_pos _).le.trans hs) hs' hsmall
      (terms_le hx hc hk hδ (hl i hgood) hZ)
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → D₀ ≤ x j - x i →
      pitch B C t ≤ |slope (x j) - slope (x i)| := by
    intro i hi j hj hij hd
    have hw₁ := (mem_window.mp (mem_inter.mp hi).2).2.1
    obtain ⟨hjm,_,hu⟩ := mem_window.mp (mem_inter.mp hj).2
    apply hgap i j hij hjm hd
    have hxy := hx hij
    omega
  exact (Nat.cast_le.mpr
    (count_approximations hx (by positivity) hspace hsep hap)).trans hbudget

variable {Γ : Type*} [Zero Γ] {T : ℕ} {z : Ω → ℕ → Γ} {cap : ℕ → ℝ}

lemma dense_upper_at (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hs : UpperScale p q B C t) (v : SlotModel W z T B slope)
    (hg : Grid p q B D₀ slope) (hx : StrictMono x) (hT : ∀ i < m, x i ≤ T)
    (hw : ∀ a ∈ W, ∀ u < m, 0 < w a u ∧ w a u ≤ 1)
    (hδ : 0 < δ) (hK : log 5 < ((K:ℝ)+1)*δ) (hκ : 0 < κ) (hR : 2^J ≤ R)
    (hsmall : exp (B-((R*(t+1):ℕ):ℝ)) ≤ κ/2)
    (hspace : 2*exp (2*B-((R*(t+1):ℕ):ℝ)) < pitch B C t*(κ/2))
    (hl : UniformLocal W c w x m K (2^J) δ cap)
    (hview : UniformViews W c w x m K (2^J) p q Q₁ Q₂ A D d B δ κ slope)
    (hZ : (d:ℝ) * cap (R*(t+1)) ≤ (r:ℝ)*δ)
    (hbudget : (((D₀+1) * ((Efficient q Q₁ A (D*(R*(t+1)+1)) r).card *
        (Efficient p Q₂ A (D*(R*(t+1)+1)) r).card) : ℕ) : ℝ) ≤ exp (η*t)) :
    DenseUpper W c w x m K J δ η t R := by
  intro a b hab hbm V hVW hV hpast hsep
  have hxm : StrictMono (fun i => x (a+i)) :=
    fun _ _ hij => hx (Nat.add_lt_add_left hij _)
  have hk := hR.trans (Nat.le_mul_of_pos_right R (Nat.succ_pos t))
  refine upper_count_at hp hq hxm hV (fun u hu i hi => hw u (hVW hu) _ (by omega))
    hδ hK hk hκ hsmall hspace (fun i hi => v.bounded _ (hT _ (by omega))) ?_
    (hl a b hab hbm V hVW hV hpast hsep _ hk) hZ
    (hview a b hab hbm V hVW hV hpast hsep _ hk) hbudget
  intro i j hij hj hd ht
  exact v.upper_gap hp hq hc hg hs (hxm hij) (hT (a+j) (by omega)) hd ht

/-- The scale set and linear lookahead are selected before the desired
exponential rate. The threshold is independent of all sublists and paths. -/
theorem dense_upper
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) (hB : 1 ≤ B) :
    ∃ good : ℕ → Prop, (∀ N : ℕ, ∃ t ≥ N, good t) ∧
      ∀ (J : ℕ) (κ : ℝ), 0 < κ → ∃ R : ℕ, 2^J ≤ R ∧
      ∀ (Q₁ Q₂ A D d D₀ : ℕ) (δ : ℝ) (cap : ℕ → ℝ), 0 < δ → SublinearCap cap →
      ∀ η : ℝ, 0 < η → ∀ᶠ t : ℕ in atTop, good t →
      ∀ {Ω Α Γ : Type*} [Zero Γ] (m K T : ℕ) (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
        (z : Ω → ℕ → Γ) (x : ℕ → ℕ) (slope : ℕ → ℝ),
      SlotModel W z T B slope → Grid p q B D₀ slope →
      StrictMono x → (∀ i < m, x i ≤ T) →
      (∀ a ∈ W, ∀ u < m, 0 < w a u ∧ w a u ≤ 1) →
      log 5 < ((K:ℝ)+1)*δ → UniformLocal W c w x m K (2^J) δ cap →
      UniformViews W c w x m K (2^J) p q Q₁ Q₂ A D d B δ κ slope →
      DenseUpper W c w x m K J δ η t R := by
  obtain ⟨C,_,hgood⟩ := upper_scales hp hq hc hB
  refine ⟨UpperScale p q B C,hgood,?_⟩
  intro J κ hκ
  obtain ⟨R,hR,hlen⟩ := choose_lookahead (2^J) B C hκ
  refine ⟨R,hR,?_⟩
  intro Q₁ Q₂ A D d D₀ δ cap hδ hcap η hη
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hR
  filter_upwards [efficient_budget p q Q₁ Q₂ A D d D₀ hR' hδ hη hcap] with t hb
  obtain ⟨r,hZ,hbudget⟩ := hb
  intro hs Ω Α Γ _ m K T W c w z x slope v hg hx hT hw hK hl hv
  exact dense_upper_at hp hq hc hs v hg hx hT hw hδ hK hκ hR
    (hlen t).1 (hlen t).2 hl hv hZ hbudget

end Erdos1110.TwoStart

end UpperCount

section EfficientCap

/-! A common sublinear allowance for all shorter prefixes. Only a
qualitative estimate at each fixed positive rate is needed. -/

open Filter
namespace Erdos1110.TwoStart

theorem exists_sublinear_cap (P : ℕ → ℝ → Prop)
    (hP : ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop, P H η) (C : ℝ) (hC : 0 ≤ C) :
    ∃ cap : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, cap k ≤ ε*k) ∧
      ∀ H k : ℕ, H ≤ k → C*H ≤ cap k ∨ ∃ η : ℝ, 0 < η ∧ P H η ∧ η*H ≤ cap k := by
  let S (k : ℕ) : Set ℝ := {x | 0 ≤ x ∧ ∀ H : ℕ, H ≤ k →
    C*H ≤ x ∨ ∃ η : ℝ, 0 < η ∧ P H η ∧ η*H ≤ x}
  have hn (k : ℕ) : (S k).Nonempty :=
    ⟨C*k,by positivity,fun _ h => Or.inl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hC)⟩
  have hb (k : ℕ) : BddBelow (S k) := ⟨0,fun _ hx => hx.1⟩
  refine ⟨fun k => sInf (S k) + 1,?_,?_⟩
  · intro ε hε
    have hp := half_pos hε
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hP _ hp)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((C*M+1)/(ε/2))] with k hk
    have hlarge := (div_le_iff₀ hp).mp hk
    have hs : ε/2*k ∈ S k := by
      refine ⟨by positivity,fun H hH => ?_⟩
      rcases le_total H M with h|h
      · exact Or.inl ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hC).trans (by linarith))
      · exact Or.inr ⟨_,hp,hM H h,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) hp.le⟩
    linarith [csInf_le (hb k) hs,mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) M)]
  · intro H k h
    obtain ⟨x,hx,hlt⟩ := exists_lt_of_csInf_lt (hn k) (lt_add_one (sInf (S k)))
    rcases hx.2 H h with hC'|⟨η,hη,hP',hη'⟩
    · exact Or.inl (hC'.trans hlt.le)
    · exact Or.inr ⟨η,hη,hP',hη'.trans hlt.le⟩

end Erdos1110.TwoStart

end EfficientCap

section UpperLocal

/-! # From physical slot bounds to a uniform candidate mark cap

Truncate the physical interval immediately after its final candidate.
The product assigned to these candidate ranks also contains an earlier
interval of weights. Dropping just that interval gives the required
upper bound. The raw estimate is used at the truncated length.
-/

open Finset Real Filter Erdos1110.Packing Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

variable {Ω Α : Type*} {W V : Finset Ω} {sym : Ω → ℕ → Α}
    {w : Ω → ℕ → ℝ} {S : Finset ℕ} {lo T i j a k : ℕ}

lemma shift_weight_le {u : Ω} (hw : ∀ t < T, 0 < w u t ∧ w u t ≤ 1)
    (hij : i < j) (hlast : sortedPositions S (a+(j-1)) < T) :
    (∏ n ∈ Ico i j, candidateWeight w S u (a+n)) ≤
      ∏ t ∈ Ico (sortedPositions S (a+i)) (sortedPositions S (a+(j-1))+1), w u t := by
  have he : (∏ n ∈ Ico i j, candidateWeight w S u (a+n)) =
      ∏ n ∈ Ico (a+i) (a+j), candidateWeight w S u n := by
    rw [prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, Nat.add_sub_add_left]
    simp only [Nat.add_assoc]
  have hx := sortedPositions_strictMono S
  have hcut (n : ℕ) : cut (sortedPositions S) n ≤ sortedPositions S n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hx (Nat.lt_succ_self n)
  have he' : cut (sortedPositions S) (a+j) = sortedPositions S (a+(j-1))+1 := by
    rw [show a+j = (a+(j-1))+1 by omega,cut]
  rw [he]
  change (∏ n ∈ Ico (a+i) (a+j), blocks w (cut (sortedPositions S)) u n) ≤ _
  rw [blocks_product w u (cut_mono hx) (by omega), he']
  apply prod_restrict
  · intro t ht
    obtain ⟨hl,hr⟩ := mem_Ico.mp ht
    exact mem_Ico.mpr ⟨(hcut _).trans hl,hr⟩
  · intro t ht
    have h := hw t ((mem_Ico.mp ht).2.trans_le hlast)
    exact ⟨h.1.le,h.2⟩

/-- The elementary bound used for short lengths where the asymptotic
raw estimate may not yet be valid. -/
lemma raw_card_bound [Fintype Α] [Nonempty Α] {t H : ℕ}
    (hw : ∀ u ∈ W, ∀ v < T, 0 < w u v ∧ w u v ≤ 1)
    (ht : t+H ≤ T) :
    LocalBound W sym w t (t+H) (exp (log (Fintype.card Α) * H)) := by
  intro U hU _ sep
  let f : Ω → (Fin H → Α) := fun u n => sym u (t+n.val)
  have hf : Set.InjOn f (↑U : Set Ω) := by
    intro u hu v hv he
    apply sep u hu v hv
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have hh := congrFun he (⟨i-t,by omega⟩ : Fin H)
    simpa only [f,Nat.add_sub_of_le hl] using hh
  have hcard := card_le_univ (U.image f)
  rw [card_image_of_injOn hf,Fintype.card_fun,Fintype.card_fin] at hcard
  calc
    _ ≤ ∑ _u ∈ U, (1:ℝ) := sum_le_sum fun u hu => prod_le_one₀
      (fun n hn => (hw u (hU hu) n ((mem_Ico.mp hn).2.trans_le ht)).1.le)
      (fun n hn => (hw u (hU hu) n ((mem_Ico.mp hn).2.trans_le ht)).2)
    _ = U.card := by simp
    _ ≤ (Fintype.card Α : ℝ)^H := by exact_mod_cast hcard
    _ = _ := by rw [mul_comm,exp_nat_mul,exp_log (by positivity)]

variable [Zero Α]

/-- A bound valid over every shorter physical interval gives one cap
for all the shifted rank lists. -/
theorem uniform_local_of_raw {cap : ℕ → ℝ} (hV : V ⊆ W)
    (hf : Extraction.Framed V (flag sym) S lo T)
    (hw : ∀ u ∈ W, ∀ t < T, 0 < w u t ∧ w u t ≤ 1)
    (hraw : ∀ t H k : ℕ, H ≤ k → t+H ≤ T →
      LocalBound W sym w t (t+H) (exp (cap k)))
    (K M : ℕ) (δ : ℝ) :
    UniformLocal V (candidateCode (flag sym) S) (candidateWeight w S)
      (sortedPositions S) S.card K M δ cap := by
  intro a b hab hb U hU hu hpast _ k hk i hi
  let x (n : ℕ) := sortedPositions S (a+n)
  have hx : StrictMono x := fun _ _ h => sortedPositions_strictMono S (by omega)
  obtain ⟨j,hij,hj,he⟩ := window_is_prefix hx (mem_goodStarts.mp hi).1 hk
  have hij' : i < j := by omega
  have hlast : j-1 ∈ window x (b-a) (x i) k := by
    rw [he]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hspan : x (j-1)+1 ≤ x i+k := (mem_window.mp hlast).2.2
  have hend : x (j-1) < T :=
    (hf.inside _ (sortedPositions_mem (by omega : a+(j-1) < S.card))).2
  have hstart : x i ≤ x (j-1)+1 := (hx.monotone (by omega : i ≤ j-1)).trans (Nat.le_succ _)
  have hlocal := hraw (x i) (x (j-1)+1-x i) k (by omega) (by omega)
  rw [Nat.add_sub_of_le hstart] at hlocal
  have hs := (sampled_frame hf).shift hb hU hpast
  rw [he]
  refine mark_le_of_weight hu ?_ hij'.le ?_
  · intro u hu' n hn
    exact candidateWeight_valid (hw u (hV (hU hu'))) (fun t ht => (hf.inside t ht).2)
      (by omega : a+n < S.card)
  intro R hR hrpast hrsep
  have hRW : R ⊆ W := hR.trans (hU.trans hV)
  refine le_trans (sum_le_sum (fun u hu' => shift_weight_le (S:=S) (a:=a)
    (hw u (hRW hu')) hij' hend)) (hlocal R hRW ?_ ?_)
  · intro u hu' v hv t ht
    apply flag_eq_flag.mp
    exact hs.past (hR hu') (hR hv) (by omega : i < b-a) (hrpast u hu' v hv)
      t (mem_Ico.mp ht).2
  · intro u hu' v hv heq
    apply hrsep u hu' v hv
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    apply flag_eq_flag.mpr
    exact heq (x n) (mem_Ico.mpr ⟨hx.monotone hl,
      Nat.lt_succ_of_le (hx.monotone (by omega : n ≤ j-1))⟩)

/-- A single envelope for all admissible observation spaces. The predicate P
expresses validity of the uniform raw estimate at a given length and rate. -/
theorem exists_uniform_local (Α : Type*) [Fintype Α] [Zero Α]
    (P : ℕ → ℝ → Prop) (hP : ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop, P H η) :
    ∃ cap : ℕ → ℝ, SublinearCap cap ∧
      ∀ {Ω : Type*} {W V : Finset Ω} {sym : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
        {S : Finset ℕ} {lo T : ℕ}, V ⊆ W → Extraction.Framed V (flag sym) S lo T →
        (∀ u ∈ W, ∀ t < T, 0 < w u t ∧ w u t ≤ 1) →
        (∀ (H : ℕ) (η : ℝ), 0 < η → P H η → ∀ t : ℕ, t+H ≤ T →
          LocalBound W sym w t (t+H) (exp (η*H))) →
        ∀ (K M : ℕ) (δ : ℝ), UniformLocal V (candidateCode (flag sym) S)
          (candidateWeight w S) (sortedPositions S) S.card K M δ cap := by
  have hC := log_nonneg (show (1:ℝ) ≤ Fintype.card Α by
    exact_mod_cast (Fintype.card_pos (α:=Α)))
  obtain ⟨cap,hcap,hterms⟩ := exists_sublinear_cap P hP (log (Fintype.card Α)) hC
  refine ⟨cap,hcap,?_⟩
  intro Ω W V sym w S lo T hV hf hw hraw
  refine uniform_local_of_raw hV hf hw ?_
  intro t H k hk ht U hU hpast sep
  rcases hterms H k hk with h | ⟨η,hη,hP',h⟩
  · exact (raw_card_bound hw ht U hU hpast sep).trans (exp_le_exp.mpr h)
  · exact (hraw H η hη hP' t ht U hU hpast sep).trans (exp_le_exp.mpr h)

end Erdos1110.TwoStart

end UpperLocal

section PackingScales

/-!
All scales are fixed before choosing the length of the family. In particular
the number L of dyadic bands may be a large multiple of the local cap. This
makes a quadratic lower count sufficient without summing an infinite series.
-/

namespace Erdos1110.Packing

/-- The lower count at all later bands beats any constant times the
square of the upper count at a well chosen earlier band. -/
def Outgrows (F U : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ t₀ : ℕ, ∃ j ≥ t₀, 0 ≤ U j ∧ ∀ t ≥ j, A * (U j + 1) ^ 2 ≤ F t

/-- Fix the core width first. It can be made arbitrarily large. -/
theorem choose_core {σ : ℝ} (hσ : 0 < σ) (K : ℕ) (C : ℝ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, 0 < J ∧ (K : ℝ) * C ≤ (σ / 4) * (J * Real.log 2) := by
  have hp : 0 < σ / 4 * Real.log 2 :=
    mul_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨v,hv⟩ := exists_nat_gt ((K : ℝ) * C / (σ / 4 * Real.log 2))
  refine ⟨v+1, fun J hJ => ⟨by omega, ?_⟩⟩
  have he := (div_lt_iff₀ hp).mp (hv.trans_le (Nat.cast_le.mpr (show v ≤ J by omega)))
  linarith only [he]

/-- With the core width fixed, choose a band and a finite cutoff. -/
theorem Outgrows.scales {σ C : ℝ} {F U : ℕ → ℝ} (rates : Outgrows F U)
    (hσ : 0 < σ) (hC : 0 ≤ C) (t₀ : ℕ) :
    ∃ j ≥ t₀, ∃ L : ℕ, 0 < L ∧
      (1 + C) * U j ≤ (σ / 4) * (L * Real.log 2) ∧
      ∀ t ≥ j, 2 * (L : ℝ) ^ 2 * Real.log 2 ≤ F t := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < σ / 4 * Real.log 2 := by positivity
  let a := (1 + C) / (σ / 4 * Real.log 2)
  have ha : 0 < a := div_pos (by positivity) hp
  obtain ⟨j, hj, hu, hrate⟩ := rates (2 * (a + 1)^2 * Real.log 2) (by positivity) t₀
  let L := ⌊a * U j⌋₊ + 1
  have hc : (L : ℝ) = (⌊a * U j⌋₊ : ℝ) + 1 := by simp [L]
  refine ⟨j, hj, L, Nat.succ_pos _, ?_, ?_⟩
  · have he : a * U j < L := by rw [hc]; exact Nat.lt_floor_add_one _
    unfold a at he
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at he
    linarith only [he]
  · intro t ht
    have le : (L : ℝ) ≤ (a + 1) * (U j + 1) := by
      linarith only [hc, Nat.floor_le (mul_nonneg ha.le hu), ha, hu]
    refine le_trans ?_ (hrate t ht)
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg L) le 2
    rw [mul_pow] at sq
    linarith only [mul_le_mul_of_nonneg_right sq hlog.le]

end Erdos1110.Packing

end PackingScales

section PackingDense

/-!
The isolated-scale upper bound of Islands §5. A single count in the
physical window suffices. The common past is fixed before applying the
selection lemma to marks on the shifted rank interval. The conclusion
is the defining expression for `Island.Dense W c w a b δ`.
-/

open Real Finset Filter Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.Packing

variable {Ω Α : Type*} {x : ℕ → ℕ} {h : ℕ → ℝ}
    {n m j k K J : ℕ} {δ σ C H ε : ℝ} {U : ℕ → ℝ}

/-- The physical width bound is inclusive, so at most the last rank
lies outside the half-open window of the count. -/
theorem dense_starts (hx : StrictMono x) (width : x (n-1) - x 0 ≤ 2^j)
    (upper : UpperCount x h n K (2^J) δ U j k) :
    ((goodStarts x h n K (2^J) δ k).card : ℝ) ≤ U j + 1 := by
  let G := goodStarts x h n K (2^J) δ k
  have sub : G ⊆ (G ∩ window x n (x 0) (2^j)) ∪ {n-1} := by
    intro i hi
    have hin := (mem_goodStarts.mp hi).2
    rcases eq_or_ne i (n-1) with he | he
    · exact mem_union_right _ (mem_singleton.mpr he)
    have hlt := hx (show i < n-1 by omega)
    exact mem_union_left _ (mem_inter.mpr ⟨hi,mem_window.mpr
      ⟨by omega,hx.monotone (Nat.zero_le i),by omega⟩⟩)
  have cap := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le ..))
  rw [card_singleton,Nat.cast_add,Nat.cast_one] at cap
  exact cap.trans (add_le_add (upper _) le_rfl)

/-- A positive fraction of selected ranks forces many short cores,
unless the terminal reserve itself is of comparable size. -/
theorem dense_length_bound (hx : StrictMono x) (width : x (n-1) - x 0 ≤ 2^j)
    (budget : (∑ i ∈ range (n-1), gapCost x i) ≤ C*n)
    (many : σ*n ≤ ((selectedStarts h n δ).card : ℝ))
    (hJ : 0 < J) (core : (K:ℝ)*C ≤ σ/4 * (J*log 2))
    (upper : UpperCount x h n K (2^J) δ U j k) :
    (σ/2)*n < U j + 1 + K + k := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have over : ((longCores x n K (2^J)).card : ℝ) ≤ σ/4*n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < J*log 2 by positivity)
    linarith only [long_core_cost hx n K J, mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg K),
      mul_le_mul_of_nonneg_right core (Nat.cast_nonneg n)]
  have count := (Nat.cast_le (α:=ℝ)).mpr (selected_le_good x h n K (2^J) δ k)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add] at count
  have hu : 0 ≤ U j := (Nat.cast_nonneg _).trans (upper 0)
  linarith only [dense_starts hx width upper,over,many,count,hu,
    Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) k]

/-- An integer cutoff uniform over all point sets at a given scale. -/
noncomputable def denseCut (ε : ℝ) (j : ℕ) := ⌈exp (ε/2*(j:ℝ))⌉₊

theorem denseCut_pos (ε : ℝ) (j : ℕ) : 0 < denseCut ε j :=
  Nat.ceil_pos.mpr (exp_pos _)

theorem denseCut_eventually (hσ : 0 < σ) (hε : 0 < ε) (K R : ℕ) :
    ∀ᶠ j : ℕ in atTop, j ≤ denseCut ε j ∧ log (denseCut ε j) ≤ ε*j ∧
      exp (ε/4*j) + 1 + K + ((R*(j+1):ℕ):ℝ) ≤ (σ/2)*denseCut ε j := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 1 (show 0 < ε/4 by positivity)).def
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2:ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (((K:ℝ)+2*R+2)/(σ/2))] with j hj hj₂ hj₃
  let z := exp (ε/4*j)
  have hz : (j:ℝ) ≤ z := by
    simp only [pow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      abs_of_pos (exp_pos _),one_mul] at hj
    exact hj
  have hz₂ : 2 ≤ z := hj₂.trans hz
  have hz₀ : 0 ≤ z := (Nat.cast_nonneg _).trans hz
  have heq : exp (ε/2*j) = z^2 := by
    unfold z
    rw [sq,← exp_add]
    congr 1
    ring
  have hs : z^2 ≤ denseCut ε j := heq.ge.trans (Nat.le_ceil _)
  have hzsq : z ≤ z^2 := by
    rw [sq]
    exact le_mul_of_one_le_left hz₀ (by linarith only [hz₂])
  have hjs := hz.trans (hzsq.trans hs)
  refine ⟨Nat.cast_le.mp hjs,?_,?_⟩
  · apply (log_le_iff_le_exp (show (0:ℝ)<denseCut ε j from
      Nat.cast_pos.mpr (denseCut_pos _ _))).mpr
    have hu : (denseCut ε j:ℝ) < z^2 + 1 := by
      rw [← heq]
      exact Nat.ceil_lt_add_one (exp_pos _).le
    rw [show ε*(j:ℝ) = ε/2*j + ε/2*j by ring,exp_add,heq]
    linarith only [hu,hz₂.trans hzsq,
      mul_le_mul_of_nonneg_right (hz₂.trans hzsq) (sq_nonneg z)]
  · have hc := (div_le_iff₀ (show 0 < σ/2 by positivity)).mp (hj₃.trans hz)
    change z + 1 + K + ((R*(j+1):ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((K:ℝ)+2*R+2)*z := by
        have hjz : (j:ℝ)+1 ≤ 2*z := by linarith only [hz,hz₂]
        linarith only [mul_le_mul_of_nonneg_left hjz (Nat.cast_nonneg R),
          mul_le_mul_of_nonneg_left (show 1 ≤ z by linarith) (Nat.cast_nonneg K),hz₂]
      _ ≤ z*(σ/2)*z := mul_le_mul_of_nonneg_right hc hz₀
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs hσ.le]

variable {a b : ℕ} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}

/-- Shift the local interval to zero before applying prefix selection.
No earlier choice is charged twice. -/
theorem dense_interval [Fintype Α] [Nonempty Α] (hδ : 0 < δ)
    (hH : 0 < H) (hA : log (Fintype.card Α) ≤ H)
    (hσ : σ = (δ-δ/2) / H) (hJ : 0 < J) (core : (K:ℝ)*C ≤ σ/4*(J*log 2))
    {R : ℕ} (hx : StrictMono x) (hw : ∀ ω ∈ W, ∀ i < m, 0 < w ω i ∧ w ω i ≤ 1)
    (hc : exp (ε/4*j) + 1 + K + ((R*(j+1):ℕ):ℝ) ≤ (σ/2)*denseCut ε j)
    (upper : DenseUpper W c w x m K J (δ/2) (ε/4) j R)
    (hab : a ≤ b) (hb : b ≤ m) (hn : denseCut ε j ≤ b-a)
    (width : x (b-1) - x a ≤ 2^j)
    (budget : (∑ i ∈ Ico a (b-1), gapCost x i) ≤ C*((b-a:ℕ):ℝ)) :
    LocalBound W c w a b (exp (δ * ((b-a:ℕ):ℝ))) := by
  intro V hV past sep
  rcases V.eq_empty_or_nonempty with he | ne
  · rw [he,sum_empty]
    exact (exp_pos _).le
  let n := b-a
  let y (i : ℕ) := x (a+i)
  let d (ω : Ω) (i : ℕ) := c ω (a+i)
  let u (ω : Ω) (i : ℕ) := w ω (a+i)
  have hσp : 0 < σ := by rw [hσ]; exact div_pos (by linarith) hH
  have hpos := denseCut_pos ε j
  have hy : StrictMono y := fun _ _ hij => hx (Nat.add_lt_add_left hij a)
  have hu : ∀ ω ∈ V, ∀ i < n, 0 < u ω i ∧ u ω i ≤ 1 :=
    fun ω hω i hi => hw ω (hV hω) (a+i) (by omega)
  have hwidth : y (n-1) - y 0 ≤ 2^j := by
    unfold y
    rwa [show a+(n-1) = b-1 by omega,Nat.add_zero]
  have hbgt : (∑ i ∈ range (n-1), gapCost y i) ≤ C*n := by
    rw [sum_Ico_eq_sum_range, show b-1-a = n-1 by omega] at budget
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) budget
    simp only [gapCost,y,Nat.add_assoc]
  have caps : ∀ i < n, mark V d u i ≤ H :=
    fun i hi => (mark_cap ne hu d hi).trans hA
  have small : (∑ i ∈ range n, mark V d u i) < δ*n := by
    by_contra! high
    have many := pliss_selection (show 0 ≤ δ/2 by positivity) hH caps high
    rw [← hσ] at many
    have h := dense_length_bound hy hwidth hbgt many hJ core (upper a b hab hb V hV ne past sep)
    exact (not_lt_of_ge (hc.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity)))) h
  rw [sum_mark_range ne] at small
  have sep' : Separated d 0 n V := by
    intro v hv z hz agree
    apply sep v hv z hz
    intro i hi
    have hi' := mem_Ico.mp hi
    have eq := agree (i-a) (mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩)
    unfold d at eq
    rwa [Nat.add_sub_of_le hi'.1] at eq
  have pos := partition_pos (n:=n) d ne (w:=u) (fun ω hω i hi => (hu ω hω i hi).1)
  simp only [prod_Ico_eq_prod_range]
  exact (le_partition (Subset.refl V) sep' u).trans ((log_le_iff_le_exp pos).mp small.le)

/-- For any prescribed mean gap budget and pressure rate, first fix the
number and width of core candidates. One upper count, valid for all
shifted subfamilies at a large j, then suffices for every dense interval. -/
theorem dense_of_upper (Α : Type*) [Fintype Α] [Nonempty Α]
    (hδ : 0 < δ) (C : ℝ) :
    ∃ K : ℕ, log 5 < ((K:ℝ)+1)*(δ/2) ∧
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
    ∀ᶠ j : ℕ in atTop, j ≤ denseCut ε j ∧ log (denseCut ε j) ≤ ε*j ∧
    ∀ {Ω : Type*} (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (x : ℕ → ℕ)
      (m : ℕ), StrictMono x → (∀ ω ∈ W, ∀ i < m, 0 < w ω i ∧ w ω i ≤ 1) →
      DenseUpper W c w x m K J (δ/2) (ε/4) j R →
      ∀ a b : ℕ, a ≤ b → b ≤ m → denseCut ε j ≤ b-a → x (b-1) - x a ≤ 2^j →
        (∑ i ∈ Ico a (b-1), gapCost x i) ≤ C*((b-a:ℕ):ℝ) → LocalBound W c w a b (exp (δ * ((b-a:ℕ):ℝ))) := by
  let H := log (Fintype.card Α) + 1
  have hH : 0 < H := add_pos_of_nonneg_of_pos
    (log_nonneg (show (1:ℝ) ≤ Fintype.card Α by
      exact_mod_cast (show 1 ≤ Fintype.card Α from Fintype.card_pos))) one_pos
  have hA : log (Fintype.card Α) ≤ H := le_add_of_nonneg_right zero_le_one
  let σ := (δ-δ/2) / H
  have hσ : 0 < σ := div_pos (by linarith) hH
  obtain ⟨K,hK⟩ := exists_nat_gt (log 5/(δ/2))
  obtain ⟨J₀,choose⟩ := choose_core hσ K C
  refine ⟨K,?_,J₀,?_⟩
  · have hk := (div_lt_iff₀ (show 0 < δ/2 by positivity)).mp hK
    linarith
  intro J hJ ε hε R
  obtain ⟨hJp,core⟩ := choose J hJ
  filter_upwards [denseCut_eventually hσ hε K R] with j hj
  refine ⟨hj.1,hj.2.1,?_⟩
  intro Ω W c w x m hx hw upper a b
  exact dense_interval hδ hH hA rfl hJp core hx hw hj.2.2 upper

end Erdos1110.Packing

end PackingDense

section UpperDense

/-! # Small pressure on dense intervals at arbitrarily large scales

The core parameters depend only on the target rate, alphabet and mean
gap allowance. The scale may subsequently depend on the common model
parameters, but works for every observation space and every subinterval.
-/

open Finset Real Filter Erdos1110.Packing Erdos1110.Extraction

namespace Erdos1110.TwoStart

theorem dense_from_views (Α : Type*) [Fintype Α] [Nonempty Α]
    {p q : ℕ} {B δ : ℝ} (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hB : 1 ≤ B) (hδ : 0 < δ) (C : ℝ) :
    ∃ K : ℕ, log 5 < ((K:ℝ)+1)*(δ/2) ∧
      ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ κ : ℝ, 0 < κ →
      ∀ (Q₁ Q₂ A D d D₀ : ℕ) (cap : ℕ → ℝ), SublinearCap cap →
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ j ≥ N, ∃ U : ℕ, j ≤ U ∧ log U ≤ ε*j ∧
      ∀ {Ω Γ : Type*} [Zero Γ] (m T : ℕ) (W : Finset Ω)
        (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
        (z : Ω → ℕ → Γ) (x : ℕ → ℕ) (slope : ℕ → ℝ),
      SlotModel W z T B slope → Grid p q B D₀ slope →
      StrictMono x → (∀ i < m, x i ≤ T) →
      (∀ a ∈ W, ∀ u < m, 0 < w a u ∧ w a u ≤ 1) →
      UniformLocal W c w x m K (2^J) (δ/2) cap →
      UniformViews W c w x m K (2^J) p q Q₁ Q₂ A D d B (δ/2) κ slope →
      ∀ a b : ℕ, a ≤ b → b ≤ m → U ≤ b-a → x (b-1) - x a ≤ 2^j →
        (∑ i ∈ Ico a (b-1), gapCost x i) ≤ C*((b-a:ℕ):ℝ) → Island.Dense W c w a b δ := by
  obtain ⟨K,hK,J₀,hpack⟩ := dense_of_upper Α hδ C
  obtain ⟨good,hgood,hu⟩ := dense_upper hp hq hc hB
  refine ⟨K,hK,J₀,?_⟩
  intro J hJ κ hκ Q₁ Q₂ A D d D₀ cap hcap ε hε N
  obtain ⟨R,_,hr⟩ := hu J κ hκ
  have h₁ := hr Q₁ Q₂ A D d D₀ (δ/2) cap (by positivity) hcap (ε/4) (by positivity)
  have h₂ := hpack J hJ ε hε R
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h₁.and h₂)
  obtain ⟨j,hj,hg⟩ := hgood (max N L)
  obtain ⟨hupper,hlow,hlog,hgo⟩ := hL j (le_trans (le_max_right _ _) hj)
  refine ⟨j,le_trans (le_max_left _ _) hj,denseCut ε j,hlow,hlog,?_⟩
  intro Ω Γ _ m T W c w z x slope v grid hx hT hw localBound views
  exact hgo W c w x m hx hw
    (hupper hg m K T W c w z x slope v grid hx hT hw hK localBound views)

end Erdos1110.TwoStart

end UpperDense

section TwoStartRoots

/-!
The product over nested inverse roots has mass at most one.
Each whole root splits into its shorter root and one last digit, permuted
by the coprime column product. No Fourier analysis beyond the single
transition identity enters the iteration.
-/

namespace Erdos1110.TwoStart

open Finset Real
open scoped Classical

variable {P : ℕ → ℕ} {Q n j : ℕ} {μ : GridLaw ℕ}

theorem cols_coprime (hc : ∀ i < n, Nat.Coprime Q (P i)) : Nat.Coprime Q (cols P n) := by
  induction n with
  | zero => simp [cols]
  | succ n ih =>
    rw [cols]
    exact (hc n (by omega)).mul_right (ih (fun i hi => hc i (by omega)))

namespace Roots

noncomputable def product (F : GridLaw.Switch μ Q) (P : ℕ → ℕ) (n : ℕ) (z : ℝ) (a : ℕ) :=
  ∏ j ∈ range n, F.star (phase P Q z a j)

variable (F : GridLaw.Switch μ Q)

theorem product_nonneg (P : ℕ → ℕ) (n : ℕ) (z : ℝ) (a : ℕ) :
    0 ≤ product F P n z a := prod_nonneg fun _ _ => F.star_nonneg _

theorem product_le (P : ℕ → ℕ) (n : ℕ) (z : ℝ) (a : ℕ) :
    product F P n z a ≤ 1 :=
  prod_le_one₀ (fun _ _ => F.star_nonneg _) fun _ _ => F.star_le_one _

noncomputable def digits (P : ℕ → ℕ) (Q n : ℕ) (a : ZMod (Q^(n+1))) :
    ZMod (Q^n) × ZMod Q :=
  (a.val, ((a.val / Q^n : ℕ):ZMod Q) * cols P n)

variable [NeZero Q]

theorem quotient_lt (a : ZMod (Q^(n+1))) : a.val / Q^n < Q := by
  have hq : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
  exact a.val_lt

theorem digits_injective (hc : ∀ i < n, Nat.Coprime Q (P i)) :
    Function.Injective (digits P Q n) := by
  intro a b he
  have hm : (a.val:ZMod (Q^n)) = (b.val:ZMod (Q^n)) := congrArg Prod.fst he
  have hu : IsUnit ((cols P n:ℕ):ZMod Q) :=
    (ZMod.unitOfCoprime _ (cols_coprime hc).symm).isUnit
  have hd : ((a.val / Q^n : ℕ):ZMod Q) = ((b.val / Q^n : ℕ):ZMod Q) :=
    hu.mul_right_cancel (congrArg Prod.snd he)
  have hmod := congrArg ZMod.val hm
  have hdiv := congrArg ZMod.val hd
  rw [ZMod.val_natCast,ZMod.val_natCast] at hmod
  rw [ZMod.val_natCast_of_lt (quotient_lt a),ZMod.val_natCast_of_lt (quotient_lt b)] at hdiv
  apply ZMod.val_injective
  calc
    _ = a.val % Q^n + Q^n*(a.val / Q^n) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hmod,hdiv,Nat.mod_add_div]

theorem drop (P : ℕ → ℕ) (z : ℝ) (b r : ℕ) (hj : j < n) :
    F.star (phase P Q z (b+Q^n*r) j) = F.star (phase P Q z b j) := by
  have hq : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨k,hk⟩ := pow_dvd_pow Q (show j+1 ≤ n from hj)
  have he : phase P Q z (b+Q^n*r) j =
      phase P Q z b j + ((k*r*cols P j:ℕ):ℤ) := by
    unfold phase
    rw [hk]
    push_cast
    field_simp
    ring
  rw [he,F.star_period]

noncomputable def last (P : ℕ → ℕ) (Q n : ℕ) (z : ℝ) (b : ℕ) : ℝ :=
  (z+b)*(cols P n:ℝ)/(Q:ℝ)^n

theorem last_step (P : ℕ → ℕ) (z : ℝ) (b r : ℕ) :
    F.star (phase P Q z (b+Q^n*r) n) =
      F.star ((last P Q n z b + (((r:ZMod Q)*cols P n).val:ℝ))/(Q:ℝ)) := by
  have hq : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  let k := r*cols P n/Q
  have ha : r*cols P n = ((r:ZMod Q)*cols P n).val + Q*k := by
    rw [← Nat.cast_mul,ZMod.val_natCast]
    exact (Nat.mod_add_div _ _).symm
  have hb : (r:ℝ)*cols P n = (((r:ZMod Q)*cols P n).val:ℝ) + Q*k := by exact_mod_cast ha
  have he : phase P Q z (b+Q^n*r) n =
      (last P Q n z b + (((r:ZMod Q)*cols P n).val:ℝ))/(Q:ℝ) + (k:ℤ) := by
    unfold phase last
    rw [pow_succ]
    push_cast
    field_simp
    linarith only [congrArg (fun x : ℝ => (Q:ℝ)^n*x) hb]
  rw [he,F.star_period]

theorem split_step (P : ℕ → ℕ) (z : ℝ) (a : ZMod (Q^(n+1))) :
    product F P (n+1) z a.val =
      product F P n z (digits P Q n a).1.val *
      F.star ((last P Q n z (digits P Q n a).1.val + (digits P Q n a).2.val)/(Q:ℝ)) := by
  have he : a.val = (digits P Q n a).1.val + Q^n*(a.val/Q^n) := by
    change a.val = (a.val:ZMod (Q^n)).val + _
    rw [ZMod.val_natCast,Nat.mod_add_div]
  rw [product,prod_range_succ]
  conv_lhs => rw [he]
  rw [last_step]
  apply congrArg (fun t : ℝ => t * F.star
    ((last P Q n z (digits P Q n a).1.val + (digits P Q n a).2.val)/(Q:ℝ)))
  apply prod_congr rfl
  intro j hj
  exact drop F P z _ _ (mem_range.mp hj)

theorem mass (hF : μ.Balanced 1 Q) (hc : ∀ i < n, Nat.Coprime Q (P i)) (z : ℝ) :
    (∑ a : ZMod (Q^n), product F P n z a.val) ≤ 1 := by
  induction n with
  | zero =>
    simp [product]
    exact card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
  | succ n ih =>
    have hc' : ∀ i < n, Nat.Coprime Q (P i) := fun i hi => hc i (by omega)
    let weight : ZMod (Q^n) × ZMod Q → ℝ := fun r =>
      product F P n z r.1.val * F.star ((last P Q n z r.1.val + r.2.val)/(Q:ℝ))
    have hi : Set.InjOn (digits P Q n) (↑(univ : Finset (ZMod (Q^(n+1)))) : Set _) :=
      (digits_injective hc').injOn
    calc
      _ = ∑ a : ZMod (Q^(n+1)), weight (digits P Q n a) :=
        sum_congr rfl (fun a _ => split_step F P z a)
      _ = ∑ r ∈ univ.image (digits P Q n), weight r := (sum_image hi).symm
      _ ≤ ∑ r, weight r := sum_le_univ_sum_of_nonneg fun r =>
        mul_nonneg (product_nonneg F _ _ _ _) (F.star_nonneg _)
      _ ≤ ∑ a : ZMod (Q^n), product F P n z a.val := by
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun a _ => ?_
        dsimp only [weight]
        rw [← mul_sum]
        exact mul_le_of_le_one_right (product_nonneg F _ _ _ _) (F.root_sum hF _)
      _ ≤ 1 := ih hc'

theorem product_step {x x' y y' : ℝ} (hx : 0 ≤ x') (hx' : x' ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : |x*y-x'*y'| ≤ |x-x'|+|y-y'| := by
  calc
    _ = |(x-x')*y+x'*(y-y')| := by ring_nf
    _ ≤ |(x-x')*y|+|x'*(y-y')| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy')
        (mul_le_of_le_one_left (abs_nonneg _) hx')

theorem phase_diff (P : ℕ → ℕ) (a j : ℕ) (z z' : ℝ) :
    |phase P Q z a j-phase P Q z' a j| ≤ (cols P j:ℝ)*|z-z'| := by
  have hq : (1:ℝ) ≤ Q := by
    exact_mod_cast (show 1 ≤ Q from Nat.pos_of_ne_zero (NeZero.ne Q))
  unfold phase
  rw [← sub_div,← sub_mul,add_sub_add_right_eq_sub,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (cols P j)),
    abs_of_nonneg (show 0 ≤ (Q:ℝ)^(j+1) by positivity),
    mul_comm (|z-z'|)]
  exact div_le_self (by positivity) (one_le_pow₀ hq)

theorem stability {E : ℕ} (hE : ∀ d ∈ μ.outcomes, d ≤ E)
    (hp : ∀ i < n, 0 < P i) (a : ℕ) (z z' : ℝ) :
    |product F P n z a-product F P n z' a| ≤
      (n:ℝ)*(4*π*E)*cols P n*|z-z'| := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    have hr : (cols P n:ℝ) ≤ cols P (n+1) := by
      exact_mod_cast Nat.le_of_dvd (cols_pos hp) (cols_dvd P (Nat.le_succ n))
    have h₁ := ih (fun i hi => hp i (by omega))
    have h₂ := (F.star_lipschitz hE (phase P Q z a n) (phase P Q z' a n)).trans
      (mul_le_mul_of_nonneg_left (phase_diff P a n z z') (by positivity))
    rw [product,product,prod_range_succ,prod_range_succ]
    apply le_trans (product_step (product_nonneg F P n z' a) (product_le F P n z' a)
      (F.star_nonneg _) (F.star_le_one _))
    refine (add_le_add h₁ h₂).trans ?_
    rw [Nat.cast_succ]
    calc
      _ = ((n:ℝ)+1)*(4*π*E)*cols P n*|z-z'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
        (abs_nonneg _)

end Roots

end Erdos1110.TwoStart

end TwoStartRoots

section TwoStartScans

/-!
Sparse physical scans at arbitrary selected ranks. A differing correction
belongs to exactly one slot and that slot has to be a candidate.
-/

open Finset Real Erdos1110.Packing

namespace Erdos1110.TwoStart

variable {Ω Α : Type*} {W : Finset Ω} {C c : Ω → ℕ → Α}
    {x : ℕ → ℕ} {m i j t k d T p A : ℕ} {B : ℝ}

theorem increasing_spacing (hx : StrictMono x) (i k : ℕ) : x i+k ≤ x (i+k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hx (Nat.lt_succ_self _)))

namespace Tape

variable (v : Tape)

theorem run_length (hv : v.Budget T p A d) (ht : t+k ≤ T) : v.run t k ≤ d*k := by
  unfold run
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have h := hv.steps (t+k) ht
    have hi := ih (by omega)
    omega

theorem slot_of_step (h₁ : v.cut t ≤ j) (h₂ : j < v.cut (t+k)) :
    ∃ r ∈ Ico t (t+k), j ∈ Ico (v.cut r) (v.cut (r+1)) := by
  induction k with
  | zero => simp at h₂; omega
  | succ k ih =>
    by_cases h : j < v.cut (t+k)
    · obtain ⟨r,hr,hj⟩ := ih h
      rw [mem_Ico] at hr
      exact ⟨r,mem_Ico.mpr ⟨hr.1,by omega⟩,hj⟩
    exact ⟨t+k,mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ico.mpr ⟨le_of_not_gt h,h₂⟩⟩

theorem corrections (hv : v.Budget T p A d) (r r' : v.Path T) (hj : j < v.cut T) :
    |r.b j-r'.b j| ≤ (A:ℤ) := by
  have h (i : ℕ) (hi : i ≤ v.cut T) : |r.z i-r'.z i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [r.cent i hi,r'.cent i hi]
  have he : (r.b j:ℝ)-(r'.b j:ℝ) =
      (v.P j:ℝ)*(r.z j-r'.z j) - (v.Q:ℝ)*(r.z (j+1)-r'.z (j+1)) := by
    rw [← r.step j hj,← r'.step j hj]
    ring
  have hbd : (v.P j:ℝ)+v.Q ≤ A := by exact_mod_cast hv.bound _ hj
  have hr : |(r.b j:ℝ)-(r'.b j:ℝ)| ≤ A := by
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (v.P j)),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v.Q)]
    exact (add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) (h j hj.le))
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (h (j+1) hj))).trans hbd
  exact_mod_cast hr

theorem sparse_length (hv : v.Budget T p A d) (hx : StrictMono x)
    (hs : Sampled W C c x m) (hi : i+k < m) (ht : x i+k ≤ T)
    (r : Ω → v.Path T)
    (hrep : ∀ u ∈ W, ∀ w ∈ W, ∀ t < T,
      C u t = C w t → v.Same (r u) (r w) t (t+1))
    {u w : Ω} (hu : u ∈ W) (hw : w ∈ W) :
    ((range (v.run (x i) k)).filter fun j =>
      (v.slice (r u) (x i) k ht).b j ≠ (v.slice (r w) (x i) k ht).b j).card ≤
      d*(window x m (x i) k).card := by
  let J : ℕ → Finset ℕ := fun a =>
    Ico (v.cut (x a) - v.cut (x i)) (v.cut (x a+1) - v.cut (x i))
  let F := window x m (x i) k
  have hbound (a : ℕ) (ha : a ∈ F) : (J a).card ≤ d := by
    have ht' := (mem_window.mp ha).2.2.trans_le ht
    have h := hv.steps (x a) ht'
    unfold J
    rw [Nat.card_Ico]
    omega
  have hc : (F.biUnion J).card ≤ d*F.card := by
    refine (card_biUnion_le).trans ?_
    refine (sum_le_sum hbound).trans_eq ?_
    rw [sum_const,smul_eq_mul,mul_comm]
  apply le_trans _ hc
  apply card_le_card
  intro j hj
  obtain ⟨hj,hne⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hj
  have hend := v.end_run (x i) k
  obtain ⟨t,ht',hjt⟩ := v.slot_of_step
    (Nat.le_add_right (v.cut (x i)) j) (by omega : v.cut (x i)+j < v.cut (x i+k))
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht'
  have hdiff : C u t ≠ C w t := fun h =>
    hne (hrep u hu w hw t (hr.trans_le ht) h _ hjt)
  obtain ⟨a,ha,rfl,_⟩ := hs.locate u hu w hw (i+k) hi t
    (hr.trans_le (increasing_spacing hx i k)) hdiff
  refine mem_biUnion.mpr ⟨a,mem_window.mpr ⟨ha.trans hi,hl,hr⟩,mem_Ico.mpr ?_⟩
  rw [mem_Ico] at hjt
  omega

/-- The scan starts at a rank but its length is a physical width. -/
def scan (hv : v.Budget T p A d) (had : v.Admissible T B)
    (hx : StrictMono x) (hs : Sampled W C c x m)
    (hi : i+k < m) (ht : x i+k ≤ T)
    (r : Ω → v.Path T)
    (hrep : ∀ u ∈ W, ∀ w ∈ W, ∀ t < T,
      C u t = C w t → v.Same (r u) (r w) t (t+1)) :
    Scan Ω W p v.Q A ((A+1)*d*(k+1)) (d*(window x m (x i) k).card) (exp (B-(k:ℝ))) where
  P := v.shift (x i)
  n := v.run (x i) k
  path := fun u => v.slice (r u) (x i) k ht
  hp := fun _ _ => v.hp _
  length := by
    apply (v.run_length hv ht).trans
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_succ _)
  powers := by
    intro j hj
    have he := v.end_run (x i) k
    have hh := v.mono ht
    obtain ⟨z,hz,h⟩ := v.shift_power hv (a:=x i) (b:=j+1) (by omega)
    have hj' : j+1 ≤ d*(k+1) :=
      (le_trans hj (v.run_length hv ht)).trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
    rw [Nat.mul_assoc]
    exact ⟨z,hz.trans (Nat.mul_le_mul (Nat.le_succ _) hj'),h⟩
  coeff := by
    intro u _ w _ j hj
    have he := v.end_run (x i) k
    have hh := v.mono ht
    exact v.corrections hv (r u) (r w) (by omega : v.cut (x i)+j < v.cut T)
  sparse := fun _ hu _ hw => v.sparse_length hv hx hs hi ht r hrep hu hw
  drift := had.drift (x i) k ht

end Tape

end Erdos1110.TwoStart

end TwoStartScans

section TwoStartRadius

/-!
A common separation radius for every pair of profiles of bounded width.
The perturbation allowance is summed over all root pairs. The constants
are independent of the local phase and of the rest of the tape.
-/

open Finset Real Erdos1110.Packing Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

noncomputable def variation (B : ℝ) (M d E : ℕ) : ℝ :=
  ((d*M:ℕ):ℝ)*(4*π*E)*exp (height B M)*exp B

noncomputable def radius (B : ℝ) (M d E : ℕ) : ℝ :=
  min ((1/2)/(1 + exp (height B M)*exp B))
    ((1/8)/(1 + exp (height B M)^2 * variation B M d E))

theorem variation_nonneg (B : ℝ) (M d E : ℕ) : 0 ≤ variation B M d E := by
  unfold variation
  positivity

theorem radius_pos (B : ℝ) (M d E : ℕ) : 0 < radius B M d E := by
  unfold radius variation
  positivity

theorem radius_small (B : ℝ) (M d E : ℕ) :
    exp (height B M)*(exp B*radius B M d E) < 1/2 := by
  have h : radius B M d E ≤ (1/2)/(1+exp (height B M)*exp B) := min_le_left _ _
  linarith only [radius_pos B M d E,(le_div_iff₀ (by positivity)).mp h]

theorem radius_total (B : ℝ) (M d E : ℕ) :
    exp (height B M)^2 * (2*variation B M d E*radius B M d E) ≤ 1/4 := by
  have h : radius B M d E ≤ (1/8)/(1+exp (height B M)^2 * variation B M d E) :=
    min_le_right _ _
  have := variation_nonneg B M d E
  linarith only [radius_pos B M d E,(le_div_iff₀ (by positivity)).mp h]

variable {Ω Α : Type*} {W : Finset Ω} {C c : Ω → ℕ → Α} {w r : Ω → ℕ → ℝ}
    {x : ℕ → ℕ} {n i K k t l M d E A T p q : ℕ} {B : ℝ} {slope : ℕ → ℝ}
    {μ ν : GridLaw ℕ}

namespace Tape

variable (v : Tape)

theorem bounded_height (had : v.Admissible T B) (hB : 1 ≤ B)
    (hl : l ≤ M) (ht : t+l ≤ T) :
    (cols (v.shift t) (v.run t l):ℝ) + (v.Q:ℝ)^v.run t l ≤ exp (height B M) := by
  apply (had.cap t l ht).trans
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr hl)) (by linarith)

noncomputable def cost (F : GridLaw.Switch μ v.Q) (t l : ℕ) (u : v.Path T)
    (a : ZMod (v.Q^v.run t l)) : ℝ :=
  Roots.product F (v.shift t) (v.run t l) (u.z (v.cut t)) a.val

theorem stable (had : v.Admissible T B) (hb : v.Budget T p A d)
    (F : GridLaw.Switch μ v.Q) (hE : ∀ j ∈ μ.outcomes, j ≤ E)
    (hB : 1 ≤ B) (hl : l ≤ M) (ht : t+l ≤ T) {u w : v.Path T}
    (hz : |u.z (v.cut t)-w.z (v.cut t)| ≤ exp B * radius B M d E) :
    |(cols (v.shift t) (v.run t l):ℝ) * (u.z (v.cut t)-w.z (v.cut t))| < 1/2 ∧
      ∀ a : ZMod (v.Q^v.run t l),
        |v.cost F t l w a-v.cost F t l u a| ≤ variation B M d E*radius B M d E := by
  let : NeZero v.Q := ⟨v.hq.ne'⟩
  have hc : (cols (v.shift t) (v.run t l):ℝ) ≤ exp (height B M) :=
    (le_add_of_nonneg_right (show 0 ≤ (v.Q:ℝ)^v.run t l by positivity)).trans
      (v.bounded_height had hB hl ht)
  have hn : (v.run t l:ℝ) ≤ ((d*M:ℕ):ℝ) :=
    Nat.cast_le.mpr ((v.run_length hb ht).trans (Nat.mul_le_mul_left _ hl))
  constructor
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hc hz (abs_nonneg _) (exp_pos _).le).trans_lt (radius_small B M d E)
  intro a
  rw [abs_sub_comm]
  apply (Roots.stability F hE (P:=v.shift t) (n:=v.run t l) (fun _ _ => v.hp _) a.val
    (u.z (v.cut t)) (w.z (v.cut t))).trans
  unfold variation
  rw [mul_assoc _ (exp B)]
  refine mul_le_mul ?_ hz (abs_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) hc
    (Nat.cast_nonneg _) (by positivity)

end Tape

namespace SlotModel

variable [Zero Α] (m : SlotModel W C T B slope)

theorem core (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (F : GridLaw.Switch μ m.L.Q) (H : GridLaw.Switch ν m.R.Q)
    (hf : μ.Balanced 1 m.L.Q) (hh : ν.Balanced 1 m.R.Q)
    (hE : ∀ j ∈ μ.outcomes, j ≤ E) (hE' : ∀ j ∈ ν.outcomes, j ≤ E)
    (hr : m.Labels w F.star H.star)
    (hx : StrictMono x) (hs : Sampled W C c x n) (hi : i+K < n)
    (he : x i+l = x (i+K)+1) (ht : x i+l ≤ T) (hl : l ≤ M)
    (hweight : ∀ a ∈ W, (∏ j ∈ Ico i (i+K+1), r a j) ≤ ∏ t ∈ Ico (x i) (x i+l), w a t) :
    ∃ (Λ : Type) (_ : Fintype Λ),
      Nonempty (CoreData Λ (m.block (x i) l ht) W c r i (i+K+1) (radius B M d E)) := by
  let : NeZero m.L.Q := ⟨m.L.hq.ne'⟩
  let : NeZero m.R.Q := ⟨m.R.hq.ne'⟩
  let Λ := ZMod (m.L.Q^m.L.run (x i) l) × ZMod (m.R.Q^m.R.run (x i) l)
  let cost : Ω → Λ → ℝ := fun a p =>
    m.L.cost F (x i) l (m.left a) p.1 * m.R.cost H (x i) l (m.right a) p.2
  let κ := radius B M d E
  let ε := 2*variation B M d E*κ
  obtain ⟨label,hroot,hprod⟩ := hr (x i) l ht
  have hκ : 0 < κ := radius_pos B M d E
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg (by norm_num) (variation_nonneg ..)) hκ.le
  refine ⟨Λ,inferInstance,⟨{
    label := label
    cost := cost
    err := fun _ => ε
    nonneg := fun a _ p => mul_nonneg (Roots.product_nonneg F _ _ _ _)
      (Roots.product_nonneg H _ _ _ _)
    mass := ?_
    err_nonneg := fun _ => hε
    err_sum := ?_
    root := fun a _ b _ => hroot a b
    decode := ?_
    budget := ?_
    stable := ?_
  }⟩⟩
  · intro a _
    have h₁ : (∑ j, m.L.cost F (x i) l (m.left a) j) ≤ 1 :=
      Roots.mass F hf (P:=m.L.shift (x i)) (fun _ _ => m.L.hc _) _
    have h₂ : (∑ j, m.R.cost H (x i) l (m.right a) j) ≤ 1 :=
      Roots.mass H hh (P:=m.R.shift (x i)) (fun _ _ => m.R.hc _) _
    rw [Fintype.sum_prod_type]
    dsimp only [cost]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    exact (mul_le_of_le_one_right
      (sum_nonneg (fun _ _ => Roots.product_nonneg F _ _ _ _)) h₂).trans h₁
  · have h₁ : (m.L.Q:ℝ)^m.L.run (x i) l ≤ exp (height B M) := by
      apply le_trans _ (m.L.bounded_height m.left_ok m.hB hl ht)
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h₂ : (m.R.Q:ℝ)^m.R.run (x i) l ≤ exp (height B M) := by
      apply le_trans _ (m.R.bounded_height m.right_ok m.hB hl ht)
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [sum_const,nsmul_eq_mul,card_univ]
    have hc : (Fintype.card Λ:ℝ) ≤ exp (height B M)^2 := by
      unfold Λ
      rw [Fintype.card_prod,ZMod.card,ZMod.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,sq]
      exact mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le
    exact (mul_le_mul_of_nonneg_right hc hε).trans (radius_total B M d E)
  · intro a ha b hb hmatch j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    rw [hs.report a ha j (by omega),hs.report b hb j (by omega)]
    apply m.read ha hb hmatch
    have hx' := hx.monotone (show j ≤ i+K by omega)
    exact mem_Ico.mpr ⟨hx.monotone hj₁,by omega⟩
  · intro a ha
    exact (hweight a ha).trans_eq (hprod a)
  intro a ha b hb hpre hclose
  change |(m.left a).z (m.L.cut (x i))-(m.left b).z (m.L.cut (x i))| < κ at hclose
  have hbound : |(m.left a).z (m.L.cut (x i))-(m.left b).z (m.L.cut (x i))| ≤ exp B*κ :=
    hclose.le.trans (le_mul_of_one_le_left hκ.le (one_le_exp_iff.mpr (by linarith [m.hB])))
  have hbound' : |(m.right a).z (m.R.cut (x i))-(m.right b).z (m.R.cut (x i))| ≤
      exp B*κ := by
    have ht' : x i ≤ T := by omega
    obtain ⟨hs₁,hs₂⟩ := m.bounded _ ht'
    rw [m.moved ha hb ht' (hs.past ha hb (by omega) hpre),
      abs_mul,abs_of_nonneg ((exp_pos _).le.trans hs₁)]
    exact mul_le_mul (by linarith) hclose.le (abs_nonneg _) (exp_pos _).le
  obtain ⟨h₁,h₂⟩ := m.L.stable m.left_ok hL F hE m.hB hl ht hbound
  obtain ⟨h₃,h₄⟩ := m.R.stable m.right_ok hR H hE' m.hB hl ht hbound'
  refine ⟨h₁,h₃,?_⟩
  intro j
  have hsub : |cost b j-cost a j| ≤ ε := by
    unfold cost
    apply le_trans (Roots.product_step (Roots.product_nonneg F _ _ _ _)
      (Roots.product_le F _ _ _ _) (Roots.product_nonneg H _ _ _ _) (Roots.product_le H _ _ _ _))
    refine (add_le_add (h₂ j.1) (h₄ j.2)).trans_eq ?_
    unfold ε κ
    ring
  linarith only [(abs_le.mp hsub).2]

end SlotModel

end Erdos1110.TwoStart

end TwoStartRadius

section TwoStartViews

/-!
Uniform views on all sublists of a candidate family. The initial quiet
part attached to the first candidate is dropped in the core bound.
-/

open Finset Real Erdos1110.Packing Erdos1110.Extraction

namespace Erdos1110.TwoStart

variable {Ω Α : Type*} {W : Finset Ω} {w r : Ω → ℕ → ℝ}
    {x : ℕ → ℕ} {S : Finset ℕ} {n i K k M d E A T p q : ℕ}
    {B δ : ℝ} {slope : ℕ → ℝ} {μ ν : GridLaw ℕ}

namespace SlotModel

section

variable [Zero Α] {C c : Ω → ℕ → Α} (m : SlotModel W C T B slope)

theorem view (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (F : GridLaw.Switch μ m.L.Q) (H : GridLaw.Switch ν m.R.Q)
    (hf : μ.Balanced 1 m.L.Q) (hh : ν.Balanced 1 m.R.Q)
    (hE : ∀ j ∈ μ.outcomes, j ≤ E) (hE' : ∀ j ∈ ν.outcomes, j ≤ E)
    (hr : m.Labels w F.star H.star)
    (hx : StrictMono x) (hs : Sampled W C c x n) (ht : ∀ i < n, x i < T)
    (hi : i+K < n) (hi' : i+k < n) (hM : x (i+K) < x i+M)
    (hweight : ∀ a ∈ W, (∏ j ∈ Ico i (i+K+1), r a j) ≤ ∏ t ∈ Ico (x i) (x (i+K)+1), w a t) :
    Nonempty (View Ω Α W c r i K q p m.L.Q m.R.Q A ((A+1)*d*(k+1))
      (d*(window x n (x i) k).card) (exp (B-(k:ℝ))) (slope (x i)) (radius B M d E)) := by
  let l := x (i+K)+1-x i
  have he : x i+l = x (i+K)+1 :=
    Nat.add_sub_of_le ((hx.monotone (Nat.le_add_right _ _)).trans (Nat.le_succ _))
  have hc : x i+l ≤ T := by rw [he]; exact ht _ hi
  have hscan : x i+k ≤ T := (increasing_spacing hx i k).trans (ht _ hi').le
  refine ⟨{
    h := height B l
    core := m.block (x i) l hc
    roots := m.core hL hR F H hf hh hE hE' hr hx hs hi he hc (by omega)
      (fun u hu => by rw [he]; exact hweight u hu)
    left := m.L.scan hL m.left_ok hx hs hi' hscan m.left
      (fun u hu v hv t ht he => ((m.reports u hu v hv t ht).mp he).1)
    right := m.R.scan hR m.right_ok hx hs hi' hscan m.right
      (fun u hu v hv t ht he => ((m.reports u hu v hv t ht).mp he).2)
    same := fun _ _ => rfl
    slope := fun u hu v hv hpre => m.moved hu hv
      ((Nat.le_add_right _ _).trans hc) (hs.past hu hv (by omega) hpre)
  }⟩

end

local instance : Zero (Option Α) := ⟨none⟩

variable {C : Ω → ℕ → Option Α} (m : SlotModel W C T B slope)

theorem uniform_views {lo : ℕ} (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (F : GridLaw.Switch μ m.L.Q) (H : GridLaw.Switch ν m.R.Q)
    (hf : μ.Balanced 1 m.L.Q) (hh : ν.Balanced 1 m.R.Q)
    (hE : ∀ j ∈ μ.outcomes, j ≤ E) (hE' : ∀ j ∈ ν.outcomes, j ≤ E)
    (hw : ∀ u ∈ W, ∀ t < T, 0 < w u t ∧ w u t ≤ 1)
    (hr : m.Labels w F.star H.star) (hframe : Framed W C S lo T) :
    UniformViews W (candidateCode C S) (candidateWeight w S)
      (sortedPositions S) S.card K M p q m.L.Q m.R.Q A ((A+1)*d) d B δ
      (radius B M d E) slope := by
  intro a b _ hb V hV _ hpre _ k _ i hi
  let x := sortedPositions S
  have hx : StrictMono x := sortedPositions_strictMono S
  have hs := (sampled_frame hframe).shift hb hV hpre
  obtain ⟨hc,hi'⟩ := mem_goodStarts.mp hi
  have hx' : StrictMono (fun j => x (a+j)) := fun _ _ h => hx (Nat.add_lt_add_left h _)
  have ht : ∀ j < b-a, x (a+j) < T :=
    fun j hj => (hframe.inside _ (sortedPositions_mem (by omega : a+j < S.card))).2
  apply (m.restrict hV).view hL hR F H hf hh hE hE' (Labels.restrict m hr hV)
    hx' hs ht hc.1 hi' hc.2.1
  intro u hu
  exact shift_weight_le (S:=S) (i:=i) (j:=i+K+1) (a:=a)
    (hw u (hV hu)) (by omega) (ht _ hc.1)

end SlotModel

end Erdos1110.TwoStart

end TwoStartViews

section CentresDense

/-!
# Uniform scales for the dense intervals

The agreed local rate is used on every trial with the same pair of
menus. The two column orders and the number of slots need not agree.
-/

namespace Erdos1110.GridAlphabet.Settings

open Finset Filter TwoStart Packing Extraction
noncomputable section

variable {p q S : ℕ} [NeZero p] [NeZero q]
  {G : GridAlphabet p q} {H : GridAlphabet q p}
  {μ : Settings G} {ν : Settings H} {F : G.Flip} {L : H.Flip}

def digitBound (G : GridAlphabet p q) (H : GridAlphabet q p) : ℕ :=
  p ^ G.h + q ^ H.h

theorem Trial.views {i j m : ℕ} [NeZero m] (d : Trial μ ν F L S i j m)
    (K M : ℕ) (δ : ℝ) :
    UniformViews d.V d.code d.mass d.x d.X.card K M q p (q^G.w) (p^H.w)
      (G.slotBudget H) ((G.slotBudget H+1)*1) 1
      (G.slotBound H S) δ (TwoStart.radius (G.slotBound H S) M 1 (digitBound G H)) d.M.slope := by
  let : Zero (Option (Letters G H)) := ⟨none⟩
  rw [← d.M.left_base, ← d.M.right_base]
  exact d.tape.flag.uniform_views d.M.left_budget d.M.right_budget
    (G.flipAs F d.M.left_base) (H.flipAs L d.M.right_base)
    d.M.left_balanced d.M.right_balanced
    (fun r hr => (G.normal_digit_bound r hr).trans (Nat.le_add_right _ _))
    (fun r hr => (H.normal_digit_bound r hr).trans (Nat.le_add_left _ _))
    d.positive d.labels d.frame

theorem good_dense_tests (hc : Nat.Coprime p q)
    (hl : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, μ.LocalTests ν F L S n η)
    {δ : ℝ} (hδ : 0 < δ) (K' : ℝ) :
    Island.GoodScales (μ.DenseTests ν F L S δ K') := by
  obtain ⟨cap, hcap, loc⟩ := exists_uniform_local (Letters G H) (μ.LocalTests ν F L S) hl
  obtain ⟨K, _, J, run⟩ := dense_from_views (Option (Letters G H))
    G.hq G.hp hc.symm (G.slotBound_one H S) hδ K'
  intro ε hε N
  obtain ⟨r, hNr, U, hr, hU, go⟩ :=
    run J le_rfl _ (radius_pos (G.slotBound H S) (2^J) 1 (digitBound G H))
      (q^G.w) (p^H.w) (G.slotBudget H) ((G.slotBudget H+1)*1) 1
      (2*G.driftBound H S) cap hcap ε hε N
  refine ⟨r, U, hNr, hr, hU, ?_⟩
  intro i j m _ d
  have hloc := loc (W := d.V) (sym := d.sym) (w := d.wt) Subset.rfl d.frame d.positive
    (fun _ _ _ h => h i j m d) K (2^J) (δ/2)
  exact go d.X.card (gridHorizon m) d.V d.code d.mass d.sym d.x d.M.slope
    d.tape d.M.grid (sortedPositions_strictMono d.X) d.inside d.mass_bounds hloc
    (d.views K (2^J) (δ/2))

end
end Erdos1110.GridAlphabet.Settings

end CentresDense

section IslandPressure

/-!
The rank budget for a subinterval includes its outgoing gap, except
at the very end of the candidate list. Thus every interior span is paid
for and charges add exactly over disjoint intervals.
-/

open Finset Erdos1110.Extraction Erdos1110.Packing

namespace Erdos1110.Island

variable {x : ℕ → ℕ} {a b m i : ℕ}

noncomputable def outgoing (x : ℕ → ℕ) (m i : ℕ) : ℝ :=
  if i+1 < m then gapCost x i else 0

theorem outgoing_nonneg (x : ℕ → ℕ) (m i : ℕ) : 0 ≤ outgoing x m i := by
  unfold outgoing
  split
  · exact gapCost_nonneg _ _
  · exact le_rfl

theorem outgoing_eq (x : ℕ → ℕ) (hi : i+1 < m) :
    outgoing x m i = Real.log (1 + ((x (i+1) - x i : ℕ) : ℝ)) :=
  ite_eq_left hi

theorem sum_outgoing (x : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, outgoing x m i) = ∑ i ∈ range (m-1), gapCost x i := by
  have h : (range m).filter (fun i => i+1 < m) = range (m-1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold outgoing
  rw [← sum_filter, h]

theorem sum_gapCost_le (x : ℕ → ℕ) (a : ℕ) (hb : b ≤ m) :
    (∑ i ∈ Ico a (b-1), gapCost x i) ≤ ∑ i ∈ Ico a b, outgoing x m i := by
  have hsub : Ico a (b-1) ⊆ Ico a b := fun i hi =>
    mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans_le (Nat.sub_le _ _)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := outgoing x m) hsub
    (fun i _ _ => outgoing_nonneg _ _ _))
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have := (mem_Ico.mp hi).2
  exact (outgoing_eq x (by omega : i+1 < m)).symm

/-- The physical input is a decomposition at every requested minimum
length. The candidate list need not be selected in advance. -/
theorem slot_pressure (Α : Type*) [Fintype Α] [Zero Α] {ε G : ℝ}
    (hε : 0 < ε) (hG : 0 ≤ G) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ ρ : ℝ, 0 < ρ → ∀ N : ℕ → ℕ,
      ∃ B : ℕ, ∀ {Ω : Type*} (W : Finset Ω) (sym : Ω → ℕ → Α)
        (w : Ω → ℕ → ℝ) (T : ℕ),
        (∀ u ∈ W, ∀ t < T, 0 < w u t ∧ w u t ≤ 1) →
        (∀ V : Finset Ω, V ⊆ W → V.Nonempty → ∀ (S : Finset ℕ) (lo : ℕ),
          Extraction.Framed V (flag sym) S lo T →
          (∑ i ∈ range (S.card-1), gapCost (sortedPositions S) i) ≤ G*S.card →
          B ≤ S.card → ∀ L : ℕ, 0 < L →
          Decomposes V (candidateCode (flag sym) S) (candidateWeight w S)
            S.card (outgoing (sortedPositions S) S.card) δ K ρ L (N L)) →
        SlotPressure sym w W T ε G B := by
  obtain ⟨δ, K, hδ, hK, est⟩ := Island.partition_bound (Option Α) hε hG
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro ρ hρ N
  obtain ⟨B, run⟩ := est ρ hρ N
  refine ⟨B, ?_⟩
  intro Ω W sym w T hw dec V hs hv S lo frame budget size
  exact run S.card size V (candidateCode (flag sym) S) (candidateWeight w S)
    (outgoing (sortedPositions S) S.card) (fun u hu _ hi =>
    candidateWeight_valid (hw u (hs hu)) (fun t ht => (frame.inside t ht).2) hi)
    (fun i _ => outgoing_nonneg _ _ i)
    ((sum_outgoing _ _).le.trans budget) (dec V hs hv S lo frame budget size)

universe u v

/-- Apply a uniform choice of scales directly to a physical slot family. -/
theorem slot_pressure_of_plans (Α : Type u) [Fintype Α] [Zero Α] {ε G : ℝ}
    (hε : 0 < ε) (hG : 0 ≤ G) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ ρ : ℝ, 0 < ρ →
      ∀ (P : ℕ → ℕ → Prop) (C : ℕ) (η K' : ℝ), Plans.{v, u} P C η δ K ρ K' →
      ∃ B : ℕ, ∀ {Ω : Type v} (W : Finset Ω) (sym : Ω → ℕ → Α)
        (w : Ω → ℕ → ℝ) (T : ℕ),
        (∀ u ∈ W, ∀ t < T, 0 < w u t ∧ w u t ≤ 1) →
        (∀ V : Finset Ω, V ⊆ W → V.Nonempty → ∀ (S : Finset ℕ) (lo : ℕ),
          Extraction.Framed V (flag sym) S lo T →
          (∑ i ∈ range (S.card-1), gapCost (sortedPositions S) i) ≤ G*S.card →
          B ≤ S.card →
          Island.Framed V (candidateCode (flag sym) S) (sortedPositions S) S.card C η δ ∧
          ∀ j U : ℕ, P j U → DenseAt V (candidateCode (flag sym) S)
            (candidateWeight w S) (sortedPositions S) S.card j U δ K') →
        SlotPressure sym w W T ε G B := by
  obtain ⟨δ, K, hδ, hK, est⟩ := slot_pressure Α hε hG
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro ρ hρ P C η K' plan
  let pick := fun L : ℕ => plan (L+1) (Nat.succ_pos _)
  let N := fun L : ℕ => Classical.choose (pick (L-1))
  obtain ⟨B, run⟩ := est ρ hρ N
  refine ⟨B, ?_⟩
  intro Ω W sym w T hw tests
  apply run W sym w T hw
  intro V hs hv S lo frame budget size L hL
  obtain ⟨framed, dense⟩ := tests V hs hv S lo frame budget size
  cases L with
  | zero => omega
  | succ l =>
    exact Classical.choose_spec (pick l) V (candidateCode (flag sym) S)
      (candidateWeight w S) (sortedPositions S) S.card (outgoing (sortedPositions S) S.card)
      ((sortedPositions_strictMono S).strictMonoOn _)
      (fun i _ => outgoing_nonneg _ _ i)
      (fun i hi => (outgoing_eq _ hi).ge) framed dense

end Erdos1110.Island

end IslandPressure

section CentresIslands

/-!
# From local tests to the pressure estimate for the two menus

At a fixed rate the sparse split parameters come before the two choices
of dense scale. The resulting pressure threshold works for all schedules,
lengths, tags, and grids at this scale factor.
-/

namespace Erdos1110.GridAlphabet.Settings

open Finset Filter TwoStart Extraction Packing
noncomputable section

variable {p q S : ℕ} [NeZero p] [NeZero q]
  {G : GridAlphabet p q} {H : GridAlphabet q p}
  {μ : Settings G} {ν : Settings H} {F : G.Flip} {L : H.Flip}

theorem sparse_frames (μ : Settings G) (ν : Settings H) (F : G.Flip) (L : H.Flip)
    (hc : Nat.Coprime p q) (S : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (η : ℝ), 2 ≤ N ∧ 0 < η ∧ μ.Frames ν F L S N η δ := by
  let : Zero (Option (Letters G H)) := ⟨none⟩
  obtain ⟨_, N, η, hgap, hN, hN', hη, hcost⟩ := frame_parameters
    (G.slotBound H S) (G.slotBudget H) (Option (Letters G H)) hδ
  refine ⟨N, η, hN', hη, ?_⟩
  intro i j m _ d
  exact d.tape.flag.framed G.hq hc.symm d.M.left_budget d.M.right_budget
    ⟨G.w, G.width, d.M.left_base⟩ ⟨H.w, H.width, d.M.right_base⟩
    hgap hN hη.le hcost (sortedPositions_strictMono d.X) d.inside (sampled_frame d.frame)

theorem singlePressure_of_local (hc : Nat.Coprime p q)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (hl : ∀ S : ℕ, 0 < S → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, μ.LocalTests ν F L S n η) :
    μ.SinglePressure ν F L := by
  intro S hS κ R hκ hR
  obtain ⟨δ, K, hδ, hK, est⟩ := Island.slot_pressure_of_plans (Letters G H) hκ hR
  obtain ⟨C, η, hC, hη, sparse⟩ := μ.sparse_frames ν F L hc S hδ
  obtain ⟨ρ, K', hρ, _, plans⟩ := Island.plans (δ := δ) hC hη hK
  have dense := good_dense_tests hc (hl S hS) hδ K'
  obtain ⟨B, bound⟩ := est ρ hρ (μ.DenseTests ν F L S δ K') C η K' (plans _ dense)
  refine ⟨B, ?_⟩
  intro i j m _ g s l
  obtain ⟨M⟩ := μ.slotModel_physical ν hc hα hα' g s l
  refine bound _ _ _ _ ?_ ?_
  · intro u hu t ht
    exact ⟨(mem_filter.mp hu).2 t ht, (pairWeight_bounds (g := g) (s := s) F L u t).2⟩
  · intro V hs hv X lo frame _ _
    let d : Trial μ ν F L S i j m := ⟨g, s, l, M, V, hs, hv, X, lo, frame⟩
    exact ⟨sparse i j m d, fun _ _ hit => hit i j m d⟩

theorem pressureBound_of_local (hc : Nat.Coprime p q)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (hl : ∀ S : ℕ, 0 < S → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, μ.LocalTests ν F L S n η) :
    μ.PressureBound ν F L :=
  (singlePressure_of_local hc hα hα' hl).pressureBound

end
end Erdos1110.GridAlphabet.Settings

end CentresIslands

section CentresPrice

/-! Convert the local energy estimates for two priced menus into the
pressure estimate needed for the grid. -/

namespace Erdos1110.GridAlphabet.Settings

open Real Filter
noncomputable section

variable {p q : ℕ} [NeZero p] [NeZero q]
  {G : GridAlphabet p q} {H : GridAlphabet q p}

theorem pressureBound_of_energy (μ : Settings G) (ν : Settings H)
    (F : G.Flip) (L : H.Flip) (hc : Nat.Coprime p q)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    (energy : ∀ ε B : ℝ, 0 < ε → 1 ≤ B →
      G.LocalEnergy H ε (B+B) (exp (-(3*B))) (exp (3*B))) :
    μ.PressureBound ν F L :=
  pressureBound_of_local hc hα hα' (fun S _ => μ.localTests_of_energy ν F L hc energy S)

theorem pressureBound_of_price (μ : Settings G) (ν : Settings H)
    (F : G.Flip) (L : H.Flip) (hc : Nat.Coprime p q)
    (hα : μ.α = 1/2) (hα' : ν.α = 1/2)
    {K K' s s' : ℕ} {d e : ℝ} (hG : G.Priced K s d) (hH : H.Priced K' s' e)
    (slack : 6 * (log 2 / G.u + log 2 / H.u) < d + e - 1) :
    μ.PressureBound ν F L := by
  refine μ.pressureBound_of_energy ν F L hc hα hα' ?_
  intro ε B hε hB
  exact hG.local_energy hH hc slack hε (by linarith) (exp_pos _)
    (exp_le_exp.mpr (by linarith))

end
end Erdos1110.GridAlphabet.Settings

end CentresPrice
