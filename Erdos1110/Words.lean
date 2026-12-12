module

public import Erdos1110.Eligibility
public import Erdos1110.Fourier
public import Erdos1110.Residues
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section CentresGrid

/-! The physical grid is a disjoint union of pairs of root labels.
The equalities here use counting measure, with no normalization. -/

namespace Erdos1110

/-- Writing the grid index as `j + m * a`, keep `j` and both residues of `a`. -/
def gridLabels (m B₁ B₂ : ℕ) [NeZero m] [NeZero B₁] [NeZero B₂]
    (k : ZMod (B₁ * B₂ * m)) : ZMod m × ZMod B₁ × ZMod B₂ :=
  (k.val, (k.val / m : ℕ), (k.val / m : ℕ))

section
variable {m B₁ B₂ : ℕ} [NeZero m] [NeZero B₁] [NeZero B₂]

theorem gridLabels_bijective (h : Nat.Coprime B₁ B₂) :
    Function.Bijective (gridLabels m B₁ B₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro k l hkl
    have hj : (k.val : ZMod m) = (l.val : ZMod m) := congrArg Prod.fst hkl
    have h₁ : ((k.val / m : ℕ) : ZMod B₁) = ((l.val / m : ℕ) : ZMod B₁) :=
      congrArg (fun p => p.2.1) hkl
    have h₂ : ((k.val / m : ℕ) : ZMod B₂) = ((l.val / m : ℕ) : ZMod B₂) :=
      congrArg (fun p => p.2.2) hkl
    rw [ZMod.natCast_eq_natCast_iff'] at hj
    rw [ZMod.natCast_eq_natCast_iff] at h₁ h₂
    have ha : k.val / m % (B₁ * B₂) = l.val / m % (B₁ * B₂) :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h₁, h₂⟩
    have hk := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr k.val_lt
    have hl := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr l.val_lt
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at ha
    apply ZMod.val_injective
    calc
      k.val = k.val % m + m * (k.val / m) := (Nat.mod_add_div k.val m).symm
      _ = l.val := by rw [hj, ha, Nat.mod_add_div]
  · simp only [ZMod.card, Fintype.card_prod, Nat.mul_comm (B₁ * B₂) m]

/-- Reindex a sum by the residue and the two root labels. -/
theorem sum_gridLabels {α : Type*} [AddCommMonoid α] (h : Nat.Coprime B₁ B₂)
    (f : ZMod m → ZMod B₁ → ZMod B₂ → α) :
    (∑ k : ZMod (B₁ * B₂ * m), f (gridLabels m B₁ B₂ k).1
      (gridLabels m B₁ B₂ k).2.1 (gridLabels m B₁ B₂ k).2.2) =
      ∑ j, ∑ a, ∑ b, f j a b := by
  let e := Equiv.ofBijective _ (gridLabels_bijective (m := m) h)
  let g := fun p : ZMod m × ZMod B₁ × ZMod B₂ => f p.1 p.2.1 p.2.2
  have he := Fintype.sum_equiv e (fun k => g (e k)) g (fun _ => rfl)
  simp only [Fintype.sum_prod_type] at he
  exact he

private theorem grid_split {m B C M : ℕ} [NeZero M] (hM : B * C * m = M) (k : ZMod M) :
    (C : ZMod M) * k = (C : ZMod M) * (((k.val % m : ℕ) : ZMod M) +
      (m : ZMod M) * ((k.val / m % B : ℕ) : ZMod M)) := by
  have hn : C * k.val = C * (k.val % m + m * (k.val / m % B)) + M * (k.val / m / B) := by
    calc
      _ = C * (k.val % m + m * (k.val / m)) := by rw [Nat.mod_add_div]
      _ = C * (k.val % m + m * (k.val / m % B + B * (k.val / m / B))) := by
        rw [Nat.mod_add_div (k.val / m) B]
      _ = _ := by
        conv_rhs => rhs; lhs; rw [← hM]
        ring
  have hz := congrArg (fun a : ℕ => (a : ZMod M)) hn
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
    zero_mul, add_zero] using hz

/-- The left phase is unchanged if the quotient is reduced modulo `B₁`. -/
theorem gridLabels_left (k : ZMod (B₁ * B₂ * m)) :
    (B₂ : ZMod (B₁ * B₂ * m)) * k = (B₂ : ZMod _) *
      (((gridLabels m B₁ B₂ k).1.val : ZMod _) +
        (m : ZMod _) * ((gridLabels m B₁ B₂ k).2.1.val : ZMod _)) := by
  simp only [gridLabels, ZMod.val_natCast]
  exact grid_split (m := m) (B := B₁) (C := B₂) rfl k

/-- The right phase is unchanged if the quotient is reduced modulo `B₂`. -/
theorem gridLabels_right (k : ZMod (B₁ * B₂ * m)) :
    (B₁ : ZMod (B₁ * B₂ * m)) * k = (B₁ : ZMod _) *
      (((gridLabels m B₁ B₂ k).1.val : ZMod _) +
        (m : ZMod _) * ((gridLabels m B₁ B₂ k).2.2.val : ZMod _)) := by
  simp only [gridLabels, ZMod.val_natCast]
  exact grid_split (m := m) (B := B₂) (C := B₁) (by rw [Nat.mul_comm B₂ B₁]) k

end
end Erdos1110

end CentresGrid

section MajorArcsProduct

/-!
# Two physical wings on a finite Fourier grid

At frequency `k = j + m*a`, the two wings see the same `j` and their own
residue of `a`. The formula for the energy is an exact identity of unnormalised
sums.
-/

namespace Erdos1110
namespace GridLaw

open Finset ZMod

noncomputable section

variable {α β : Type*} {m B₁ B₂ : ℕ} [NeZero m] [NeZero B₁] [NeZero B₂]
variable (P : GridLaw α) (Q : GridLaw β) (X : α → ℕ) (Y : β → ℕ)

/-- The ordinary integer from joining two opposite wings. -/
def pairedValue (B₁ B₂ : ℕ) (X : α → ℕ) (Y : β → ℕ) (v : α × β) : ℕ :=
  B₂ * X v.1 + B₁ * Y v.2

/-- The frequency with phase `(j/m + a)/B` in the negative DFT convention. -/
def rootFreq {B : ℕ} [NeZero B] (j : ZMod m) (a : ZMod B) : ZMod (B * m) :=
  ((j.val + m * a.val : ℕ) : ZMod (B * m))

def rootMask {B : ℕ} [NeZero B] (j : ZMod m) (a : ZMod B) : ℂ :=
  dft (P.law (B * m) X) (rootFreq j a)

/-- Exact factorization before taking norms. No coprimality is needed here. -/
theorem dft_pair (k : ZMod (B₁ * B₂ * m)) :
    dft ((P.prod Q).law (B₁ * B₂ * m) (pairedValue B₁ B₂ X Y)) k =
      P.rootMask X (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.1 *
      Q.rootMask Y (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.2 := by
  unfold pairedValue rootMask rootFreq
  rw [dft_prod, gridLabels_left, gridLabels_right]
  refine congrArg₂ (· * ·) ?_ ?_
  · simpa only [Nat.cast_add, Nat.cast_mul] using
      P.dft_shrink X (M := B₁ * B₂ * m) (C := B₂) (L := B₁ * m) (by ring)
        ((gridLabels m B₁ B₂ k).1.val + m * (gridLabels m B₁ B₂ k).2.1.val)
  · simpa only [Nat.cast_add, Nat.cast_mul] using
      Q.dft_shrink Y (M := B₁ * B₂ * m) (C := B₁) (L := B₂ * m) (by ring)
        ((gridLabels m B₁ B₂ k).1.val + m * (gridLabels m B₁ B₂ k).2.2.val)

/-- Coprimality makes the two root labels independent in each fibre of
the original sum. -/
theorem energy_pair (cop : Nat.Coprime B₁ B₂) :
    (∑ k : ZMod (B₁ * B₂ * m), ‖dft ((P.prod Q).law (B₁ * B₂ * m)
        (pairedValue B₁ B₂ X Y)) k‖ ^ 2) =
      ∑ j : ZMod m, (∑ a : ZMod B₁, ‖P.rootMask X j a‖ ^ 2) *
        (∑ b : ZMod B₂, ‖Q.rootMask Y j b‖ ^ 2) := by
  simp_rw [dft_pair, norm_mul, mul_pow]
  rw [sum_gridLabels (m := m) cop (fun j a b =>
    ‖P.rootMask X j a‖ ^ 2 * ‖Q.rootMask Y j b‖ ^ 2)]
  simp_rw [← mul_sum, ← sum_mul]

variable {δ : α → Type*} {γ : β → Type*}

/-- Absolute weight of one schedule at a single physical root. -/
def scheduleWeight {B : ℕ} [NeZero B] (R : ∀ a, GridLaw (δ a)) (F : Sigma δ → ℕ)
    (j : ZMod m) (u : ZMod B) (a : ↥P.outcomes) : ℝ :=
  P.wt a * ‖(R a).rootMask (fun x => F ⟨a, x⟩) j u‖

theorem scheduleWeight_nonneg {B : ℕ} [NeZero B] (R : ∀ a, GridLaw (δ a)) (F : Sigma δ → ℕ)
    (j : ZMod m) (u : ZMod B) (a : ↥P.outcomes) : 0 ≤ P.scheduleWeight R F j u a :=
  mul_nonneg (P.nonneg a a.property) (norm_nonneg _)

theorem norm_rootMask_mix_le {B : ℕ} [NeZero B] (R : ∀ a, GridLaw (δ a)) (F : Sigma δ → ℕ)
    (j : ZMod m) (u : ZMod B) :
    ‖(P.mix R).rootMask F j u‖ ≤ ∑ a, P.scheduleWeight R F j u a := by
  refine (P.dft_mix_bound R F (rootFreq j u)).trans_eq ?_
  exact (sum_attach P.outcomes (fun a =>
    P.wt a * ‖(R a).rootMask (fun x => F ⟨a, x⟩) j u‖)).symm

/-- Two independent schedule draws for each wing bound the square at the
same pair of physical roots. -/
theorem energy_pair_le (R : ∀ a, GridLaw (δ a)) (S : ∀ b, GridLaw (γ b))
    (F : Sigma δ → ℕ) (G : Sigma γ → ℕ) (k : ZMod (B₁ * B₂ * m)) :
    ‖dft (((P.mix R).prod (Q.mix S)).law (B₁ * B₂ * m) (pairedValue B₁ B₂ F G)) k‖ ^ 2 ≤
      ((∑ a, P.scheduleWeight R F (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.1 a) *
       (∑ b, Q.scheduleWeight S G (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.2 b)) ^ 2 := by
  rw [dft_pair, norm_mul]
  refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
  exact mul_le_mul (P.norm_rootMask_mix_le R F _ _) (Q.norm_rootMask_mix_le S G _ _)
    (norm_nonneg _) (sum_nonneg fun a _ => P.scheduleWeight_nonneg R F _ _ a)

end
end GridLaw
end Erdos1110

end MajorArcsProduct

section MajorArcsWords

/-!
# Grid laws from physical words

The number of letters and the row modulus are fixed. The schedule can
change the heights, subject only to a common bound on the column product.
Each digit has its own finite law and the digit draws are conditionally
independent once the schedule is fixed.
-/

namespace Erdos1110

open Finset ZMod

noncomputable section

/-- Physical input data for one wing. The low digit must be a unit at the
row base. Later digits have no such requirement for the support argument. -/
structure PhysicalWing (p q w n : ℕ) (α : Type*) where
  length : 0 < n
  width : 0 < w
  schedules : GridLaw α
  height : α → ℕ → ℕ
  digits : α → Fin n → GridLaw ℕ
  columns : ℕ
  cap : ∀ a ∈ schedules.outcomes, (∏ i ∈ range n, p ^ height a i) ≤ columns
  expands : ∀ a ∈ schedules.outcomes, ∀ i < n, q ^ w < p ^ height a i
  small : ∀ a ∈ schedules.outcomes, ∀ i : Fin n, ∀ d ∈ (digits a i).outcomes, d ≤ p ^ height a i
  boxes : ∀ a ∈ schedules.outcomes, ∀ i : Fin n, ∀ d ∈ (digits a i).outcomes,
    BoxRep p q (height a i) w d
  units : ∀ a ∈ schedules.outcomes, ∀ d ∈ (digits a ⟨0, length⟩).outcomes, Nat.Coprime d q

namespace PhysicalWing

variable {p q w n w' n' : ℕ} {α β : Type*}
variable (W : PhysicalWing p q w n α)

def sample (a : α) : GridLaw (Fin n → ℕ) := GridLaw.pi (W.digits a)

def law : GridLaw (Σ _ : α, Fin n → ℕ) := W.schedules.mix W.sample

def extend (d : Fin n → ℕ) (i : ℕ) : ℕ := if hi : i < n then d ⟨i, hi⟩ else 0

def read (x : Σ _ : α, Fin n → ℕ) : ℕ :=
  wordValue (q ^ w) (fun i => p ^ W.height x.1 i) (extend x.2) n

def limit : ℕ := W.columns * (q ^ w + 1)

/-- The digit coefficient in the ordinary integer and hence in its phase. -/
def factor (a : α) (i : Fin n) : ℕ :=
  (q ^ w) ^ i.val * ∏ j ∈ Ico (i.val + 1) n, p ^ W.height a j

theorem read_eq_sum (a : α) (d : Fin n → ℕ) :
    W.read ⟨a, d⟩ = ∑ i : Fin n, W.factor a i * d i := by
  unfold read
  rw [wordValue_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [factor, extend, dite_eq_left i.isLt]
  ac_rfl

/-- The conditional transform of a word is the product of its individual
physical digit masks at the appropriate frequencies. -/
theorem dft_sample {M : ℕ} [NeZero M] (a : α) (k : ZMod M) :
    dft ((W.sample a).law M (fun d => W.read ⟨a, d⟩)) k =
      ∏ i : Fin n, dft ((W.digits a i).law M id) ((W.factor a i : ZMod M) * k) := by
  have h : (fun d => W.read ⟨a, d⟩) = (fun d => ∑ i : Fin n, W.factor a i * d i) :=
    funext (W.read_eq_sum a)
  rw [h, sample, GridLaw.dft_pi (W.digits a) (fun i d => W.factor a i * d)]
  exact prod_congr rfl fun i _ => (W.digits a i).dft_dilate id (W.factor a i) k

theorem scheduleWeight_eq {m B : ℕ} [NeZero m] [NeZero B]
    (j : ZMod m) (u : ZMod B) (a : ↥W.schedules.outcomes) :
    W.schedules.scheduleWeight W.sample W.read j u a =
      W.schedules.wt a * ∏ i : Fin n,
        ‖dft ((W.digits a i).law (B * m) id)
          ((W.factor a i : ZMod (B * m)) * GridLaw.rootFreq j u)‖ := by
  rw [GridLaw.scheduleWeight, GridLaw.rootMask, W.dft_sample, norm_prod]

theorem mem_law {x : Σ _ : α, Fin n → ℕ} (hx : x ∈ W.law.outcomes) :
    x.1 ∈ W.schedules.outcomes ∧ ∀ i, x.2 i ∈ (W.digits x.1 i).outcomes := by
  change x ∈ W.schedules.outcomes.sigma (fun a => (W.sample a).outcomes) at hx
  exact ⟨(mem_sigma.mp hx).1, Fintype.mem_piFinset.mp (mem_sigma.mp hx).2⟩

theorem read_lt (hq : 1 < q) {x : Σ _ : α, Fin n → ℕ} (hx : x ∈ W.law.outcomes) :
    W.read x < W.limit := by
  obtain ⟨ha, hd⟩ := W.mem_law hx
  refine (wordValue_lt (P := fun i => p ^ W.height x.1 i) (D := extend x.2)
    (Q := q ^ w) (Nat.pow_pos (by omega)) (W.expands _ ha) ?_).trans_le
    (Nat.mul_le_mul_right _ (W.cap _ ha))
  intro i hi
  rw [extend, dite_eq_left hi]
  exact W.small _ ha ⟨i, hi⟩ _ (hd _)

theorem read_box (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    {x : Σ _ : α, Fin n → ℕ} (hx : x ∈ W.law.outcomes) :
    BoxRep p q (∑ i ∈ range n, W.height x.1 i) (w * n) (W.read x) := by
  obtain ⟨ha, hd⟩ := W.mem_law hx
  refine wordValue_box (H := W.height x.1) (D := extend x.2) hp hq hc ?_
  intro i hi
  rw [extend, dite_eq_left hi]
  exact W.boxes _ ha ⟨i, hi⟩ _ (hd _)

theorem read_coprime (hc : Nat.Coprime p q)
    {x : Σ _ : α, Fin n → ℕ} (hx : x ∈ W.law.outcomes) :
    Nat.Coprime (W.read x) q := by
  obtain ⟨ha, hd⟩ := W.mem_law hx
  refine wordValue_coprime (P := fun i => p ^ W.height x.1 i) (D := extend x.2)
    W.length (dvd_pow_self q W.width.ne') ?_ (fun _ _ => hc.pow_left _)
  rw [extend, dite_eq_left W.length]
  exact W.units _ ha _ (hd _)

variable (V : PhysicalWing q p w' n' β)

/-- The entire box width, allowing arbitrary orderings of the heights. -/
abbrev base (q w n : ℕ) := q ^ (w * n)

abbrev joined :=
  GridLaw.pairedValue (base q w n) (base p w' n') W.read V.read

def joinedLimit : ℕ := base p w' n' * W.limit + base q w n * V.limit

theorem joined_support (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (v : (Σ _ : α, Fin n → ℕ) × (Σ _ : β, Fin n' → ℕ))
    (hv : v ∈ (W.law.prod V.law).outcomes) :
    W.joined V v ∈ Icc 1 (W.joinedLimit V) ∧
      unitSet p q (W.joined V v) ∧ Representable p q (W.joined V v) := by
  obtain ⟨hx, hy⟩ := mem_product.mp hv
  have hu : Nat.Coprime (W.joined V v) (p * q) := twoWings_coprime hc
    (Nat.mul_pos V.width V.length) (Nat.mul_pos W.width W.length)
    (W.read_coprime hc hx) (V.read_coprime hc.symm hy)
  have pos : 0 < W.joined V v := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.coprime_zero_left] at hu
    have := Nat.mul_le_mul hp hq
    omega
  have hr : Representable p q (W.joined V v) :=
    (W.read_box hp hq hc hx).twoWings (V.read_box hq hp hc.symm hy) hp hq hc
  obtain ⟨u, v'⟩ := Nat.coprime_mul_iff_right.mp hu
  exact ⟨mem_Icc.mpr ⟨pos, Nat.add_le_add
      (Nat.mul_le_mul_left _ (W.read_lt hq hx).le)
      (Nat.mul_le_mul_left _ (V.read_lt hp hy).le)⟩,
    ⟨hr.allowed pos hp hq hc u, hr.swap.allowed pos hq hp hc.symm v'⟩, hr⟩

theorem grid_support {Y M : ℕ} [NeZero M] (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (size : W.joinedLimit V ≤ Y) (grid : Y < M) (x : ZMod M)
    (hx : (W.law.prod V.law).law M (W.joined V) x ≠ 0) :
    x.val ∈ Icc 1 Y ∧ unitSet p q x.val ∧ Representable p q x.val := by
  have cap (v) (hv : v ∈ (W.law.prod V.law).outcomes) : W.joined V v ≤ Y :=
    (mem_Icc.mp (W.joined_support V hp hq hc v hv).1).2.trans size
  obtain ⟨v, hv, he⟩ := (W.law.prod V.law).law_support_val (W.joined V) grid cap hx
  obtain ⟨hI, hu, hr⟩ := W.joined_support V hp hq hc v hv
  rw [← he]
  exact ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, cap v hv⟩, hu, hr⟩

end PhysicalWing
end
end Erdos1110

end MajorArcsWords

section MajorArcsBalance

/-!
# Native residues of the physical grid law

A balanced digit law is translation-invariant by `A` modulo `A*Q`.
To kill a frequency not annihilated by `A`, take the last letter for which
multiplication by the corresponding power of `Q` still leaves the frequency
nonzero. Its following column powers are units. This also handles base nine.
-/

namespace Erdos1110
open Finset ZMod

namespace GridLaw

variable {α : Type*} {Q A M : ℕ} [NeZero M]

/-- Equality of the masses of consecutive labels in each native coset. -/
def Balanced (P : GridLaw ℕ) (A Q : ℕ) : Prop :=
  ∀ z : ZMod (A * Q), P.law (A * Q) id (z + (A : ZMod (A * Q))) = P.law (A * Q) id z

theorem sum_law (P : GridLaw α) (X : α → ℕ) (f : ZMod M → ℂ) :
    (∑ z, P.law M X z * f z) = ∑ a ∈ P.outcomes, (P.wt a : ℂ) * f (X a) := by
  simp only [law, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (X a : ZMod M) (mem_univ _)]
  · simp
  · intro z _ hz
    rw [ite_eq_right hz.symm, Complex.ofReal_zero, zero_mul]

omit [NeZero M] in
theorem uniform_law_card {D : Finset ℕ} (hd : D.Nonempty) (z : ℕ) :
    (uniform D hd).law M id (z : ZMod M) =
      ((((D.filter fun d => d ≡ z [MOD M]).card : ℝ) * (D.card : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp only [law, uniform, id_eq, natCast_eq_natCast_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem balanced_of_menu {D : Finset ℕ} (hd : D.Nonempty) {K c : ℕ}
    [NeZero (A * Q)] (h : Menu.Balanced A Q K c D) :
    (uniform D hd).Balanced A Q := by
  have card (t : ℕ) :
      (D.filter fun d => d ≡ t [MOD A * Q]).card = if t ≡ c [MOD A] then K else 0 := by
    split
    · exact h.2 t ‹_›
    · rename_i he
      rw [card_eq_zero, filter_eq_empty_iff]
      intro d hd' ht
      exact he ((ht.of_dvd (dvd_mul_right A Q)).symm.trans (h.1 d hd'))
  intro z
  have shift : z.val + A ≡ z.val [MOD A] := Nat.add_modEq_right
  have iffshift : z.val + A ≡ c [MOD A] ↔ z.val ≡ c [MOD A] := ⟨shift.symm.trans, shift.trans⟩
  have hz : ((z.val + A : ℕ) : ZMod (A * Q)) = z + (A : ZMod _) := by
    rw [Nat.cast_add, natCast_zmod_val]
  rw [← hz, uniform_law_card]
  conv_rhs => rw [← natCast_zmod_val z, uniform_law_card]
  simp only [card, iffshift]

/-- A full period of the digit is annihilated but its single shift is not. -/
theorem Balanced.dft_zero {P : GridLaw ℕ} [NeZero (A * Q)] (bal : P.Balanced A Q)
    {k : ZMod M} (period : ((A * Q : ℕ) : ZMod M) * k = 0)
    (shift : (A : ZMod M) * k ≠ 0) :
    dft (P.law M id) k = 0 := by
  let f (z : ZMod (A * Q)) : ℂ := stdAddChar (-((z.val : ZMod M) * k))
  let r := stdAddChar (-((A : ZMod M) * k))
  have nr : r ≠ 1 := by
    intro he
    have e : -((A : ZMod M) * k) = 0 := injective_stdAddChar
      (he.trans (AddChar.map_zero_eq_one stdAddChar).symm)
    exact shift (neg_eq_zero.mp e)
  have lift (t : ℕ) : f (t : ZMod (A * Q)) = stdAddChar (-((t : ZMod M) * k)) := by
    unfold f
    rw [val_natCast]
    have h : ((t % (A * Q) : ℕ) : ZMod M) * k = (t : ZMod M) * k := by
      conv_rhs => rw [← Nat.mod_add_div t (A * Q)]
      rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_right_comm ((A * Q : ℕ) : ZMod M) _ k,
        period, zero_mul, add_zero]
    rw [h]
  have ratio (z : ZMod (A * Q)) : f (z + (A : ZMod _)) = f z * r := by
    have hz : ((z.val + A : ℕ) : ZMod (A * Q)) = z + (A : ZMod _) := by
      rw [Nat.cast_add, natCast_zmod_val]
    rw [← hz, lift, Nat.cast_add, add_mul, neg_add, AddChar.map_add_eq_mul]

  have expr : dft (P.law M id) k = ∑ z, P.law (A * Q) id z * f z := by
    rw [dft_law, sum_law]
    simp only [id_eq, lift]
  have fix : dft (P.law M id) k * r = dft (P.law M id) k := by
    rw [expr, sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (A : ZMod (A * Q))) _ _ ?_
    intro z
    change P.law (A * Q) id z * f z * r =
      P.law (A * Q) id (z + (A : ZMod _)) * f (z + (A : ZMod _))
    rw [bal z, ratio, mul_assoc]
  by_contra h
  exact nr (mul_left_cancel₀ h (fix.trans (mul_one _).symm))

end GridLaw
end Erdos1110

end MajorArcsBalance

section MajorArcsMarginal

/-! Vanishing of non-native coefficients in both marginals. -/

namespace Erdos1110
open Finset ZMod

namespace GridLaw

variable {α : Type*} {A M : ℕ} [NeZero M]

/-- Algebraic form avoiding the representative of `k`. -/
theorem kills_iff (P : GridLaw α) (X : α → ℕ) :
    P.KillsNonNative X M A ↔
    ∀ k : ZMod M, (A : ZMod M) * k ≠ 0 → dft (P.law M X) k = 0 := by
  simp only [KillsNonNative, ← natCast_eq_zero_iff, Nat.cast_mul, natCast_zmod_val]

omit [NeZero M] in
private lemma nonzero_unit_mul {x z : ZMod M} (hx : IsUnit x) (hz : z ≠ 0) :
    x * z ≠ 0 := fun h => hz (hx.mul_left_cancel (h.trans (mul_zero x).symm))

variable {β : Type*} {P : GridLaw α} {X : α → ℕ}

theorem KillsNonNative.mono {A' : ℕ} (h : P.KillsNonNative X M A) (hd : A ∣ A') :
    P.KillsNonNative X M A' := by
  intro k hk
  exact h k fun h' => hk (h'.trans (mul_dvd_mul hd (dvd_refl _)))

theorem KillsNonNative.left (h : P.KillsNonNative X M A) (R : GridLaw β) (Y : β → ℕ)
    {c : ℕ} (hc : Nat.Coprime c M) (b : ℕ) :
    (P.prod R).KillsNonNative (pairedValue b c X Y) M A := by
  rw [kills_iff] at h ⊢
  intro k hk
  unfold pairedValue
  rw [dft_prod, h, zero_mul]
  rw [mul_left_comm]
  exact nonzero_unit_mul ((isUnit_iff_coprime _ _).mpr hc) hk

theorem KillsNonNative.right (h : P.KillsNonNative X M A) (R : GridLaw β) (Y : β → ℕ)
    {b : ℕ} (hb : Nat.Coprime b M) (c : ℕ) :
    (R.prod P).KillsNonNative (pairedValue b c Y X) M A := by
  rw [kills_iff] at h ⊢
  intro k hk
  unfold pairedValue
  rw [dft_prod, h, mul_zero]
  rw [mul_left_comm]
  exact nonzero_unit_mul ((isUnit_iff_coprime _ _).mpr hb) hk

end GridLaw

namespace PhysicalWing

variable {p q w n : ℕ} {α : Type*} {M A : ℕ}

private lemma last_nonzero {x z : ZMod M} (hz : z ≠ 0) (hx : x ^ n * z = 0) :
    ∃ i < n, x ^ i * z ≠ 0 ∧ x ^ (i + 1) * z = 0 := by
  induction n with
  | zero => simp [hz] at hx
  | succ n ih =>
    by_cases hc : x ^ n * z = 0
    · obtain ⟨i, hi, ha, hb⟩ := ih hc
      exact ⟨i, hi.trans (Nat.lt_succ_self n), ha, hb⟩
    · exact ⟨n, Nat.lt_succ_self n, hc, hx⟩

/-- Each possible digit is drawn from a law invariant under shift by A
on its native modulus. The supported coset may vary with the schedule. -/
def HasBalance (W : PhysicalWing p q w n α) (A : ℕ) : Prop :=
  ∀ a ∈ W.schedules.outcomes, ∀ i : Fin n, (W.digits a i).Balanced A (q ^ w)

theorem kills (W : PhysicalWing p q w n α) [NeZero M] [NeZero q] [NeZero A]
    (hc : Nat.Coprime p q) (hm : M ∣ q ^ (w * n)) (bal : W.HasBalance A) :
    W.law.KillsNonNative W.read M A := by
  rw [GridLaw.kills_iff]
  intro k hk
  let Q := q ^ w
  have annihilates : (Q : ZMod M) ^ n = 0 := by
    rw [← Nat.cast_pow, natCast_eq_zero_iff]
    unfold Q
    rw [← pow_mul]
    exact hm
  obtain ⟨i, hi, before, after⟩ := last_nonzero (x := (Q : ZMod M)) (n := n) hk
    (by rw [annihilates, zero_mul])
  let j : Fin n := ⟨i, hi⟩
  rw [law, GridLaw.dft_mix]
  refine sum_eq_zero fun a ha => ?_
  rw [W.dft_sample]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)

  let R := ∏ l ∈ Ico (i + 1) n, p ^ W.height a l
  have u : IsUnit (R : ZMod M) := by
    apply (isUnit_iff_coprime _ _).mpr
    exact Nat.Coprime.prod_left fun l _ => (hc.pow _ _).of_dvd_right hm
  have coeff : (W.factor a j : ZMod M) = (Q : ZMod M) ^ i * (R : ZMod M) := by
    change ((Q ^ i * R : ℕ) : ZMod M) = _
    rw [Nat.cast_mul, Nat.cast_pow]
  apply (bal a ha j).dft_zero
  · rw [Nat.cast_mul, coeff]
    change (A : ZMod M) * (Q : ZMod M) * (((Q : ZMod M) ^ i * (R : ZMod M)) * k) = 0
    calc
      _ = (R : ZMod M) * ((Q : ZMod M) ^ (i + 1) * ((A : ZMod M) * k)) := by
        rw [pow_succ]
        ring
      _ = 0 := by rw [after, mul_zero]
  · rw [coeff, show (A : ZMod M) * (((Q : ZMod M) ^ i * (R : ZMod M)) * k) =
        (R : ZMod M) * ((Q : ZMod M) ^ i * ((A : ZMod M) * k)) by ring]
    exact GridLaw.nonzero_unit_mul u before

end PhysicalWing
end Erdos1110

end MajorArcsMarginal

section MaskBasic

/-! Real-frequency masks with the same sign as the finite DFT. -/

namespace Erdos1110

open Finset ZMod
open scoped Real
noncomputable section

namespace Mask

def phase (x : ℝ) : ℂ := Complex.exp (((-(2 * π * x) : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  rw [← Complex.exp_int_mul_two_pi_mul_I (-k)]
  congr 1
  push_cast
  ring

theorem phase_congr {x y : ℝ} (h : ∃ k : ℤ, x = y + k) : phase x = phase y := by
  obtain ⟨k,rfl⟩ := h
  rw [phase_add,phase_int,mul_one]

theorem phase_sub_norm (x y : ℝ) : ‖phase x - phase y‖ = ‖phase (x-y) - 1‖ := by
  have eq : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [eq,norm_mul,norm_phase,mul_one]

theorem phase_le (x : ℝ) : ‖phase x - 1‖ ≤ 2 * π * |x| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm_phase _), phase, Complex.exp_ofReal_mul_I_re,
    mul_pow, sq_abs]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := -(2 * π * x))]

theorem phase_sq_ge {x : ℝ} (hx : |x| ≤ 1/2) :
    16 * x ^ 2 ≤ ‖phase x - 1‖ ^ 2 := by
  have hb : |-(2 * π * x)| ≤ π := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have h := Real.cos_le_one_sub_mul_cos_sq hb
  have eq : 2 / π ^ 2 * (-(2 * π * x)) ^ 2 = 8 * x ^ 2 := by
    have := Real.pi_pos
    field_simp
    ring
  rw [eq] at h
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm_phase _), phase, Complex.exp_ofReal_mul_I_re]
  linarith only [h]

theorem phase_zmod {M : ℕ} [NeZero M] (d k : ℕ) :
    phase (d * ((k : ℝ) / M)) = stdAddChar (-((d : ZMod M) * (k : ZMod M))) := by
  rw [show -((d : ZMod M) * (k : ZMod M)) = (((-((d : ℤ) * (k : ℤ))) : ℤ) : ZMod M)
      by simp, stdAddChar_coe, phase]
  congr 1
  push_cast
  ring

end Mask

namespace GridLaw
open Mask

def mask (P : GridLaw ℕ) (x : ℝ) : ℂ :=
  ∑ d ∈ P.outcomes, (P.wt d : ℂ) * phase (d * x)

theorem mask_norm_le (P : GridLaw ℕ) (x : ℝ) : ‖P.mask x‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← P.mass]
  refine sum_le_sum fun d hd => ?_
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (P.nonneg _ hd)]

theorem mask_mod {M : ℕ} [NeZero M] (P : GridLaw ℕ) (k : ℕ) :
    P.mask ((k : ℝ) / M) = dft (P.law M id) (k : ZMod M) := by
  rw [dft_law]
  simp only [mask, phase_zmod, id_eq]

theorem mask_period (P : GridLaw ℕ) (x : ℝ) (k : ℤ) :
    P.mask (x + k) = P.mask x := by
  refine sum_congr rfl fun d hd => ?_
  congr 1
  exact phase_congr ⟨d * k,by push_cast; ring⟩

theorem mask_lipschitz (P : GridLaw ℕ) {D : ℕ} (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (x y : ℝ) : ‖P.mask x - P.mask y‖ ≤ 2 * π * D * |x-y| := by
  rw [mask,mask,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ P.outcomes, P.wt d * (2 * π * D * |x-y|) := by
      apply sum_le_sum
      intro d hd
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg _ hd),
        phase_sub_norm, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (P.nonneg _ hd)
      refine (phase_le _).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hD _ hd) (by positivity)) (by positivity)
    _ = _ := by rw [← sum_mul,P.mass,one_mul]

end GridLaw
end
end Erdos1110

end MaskBasic

section CentresArithmetic

/-! Elementary arithmetic for locating the retained Fourier frequencies.
The integer multiples in this file may have either sign. -/

namespace Erdos1110

/-- Centres in the lattices `m/d₁` and `m/d₂` cannot be distinct if
both are within `K` of the same grid index and the mesh is large enough. -/
theorem grid_centres_eq {m d₁ d₂ K : ℕ} {k c₁ c₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hsep : 2 * K * d₁ * d₂ < m)
    (h₁ : ∃ t : ℤ, (d₁ : ℝ) * c₁ = m * (t : ℝ))
    (h₂ : ∃ t : ℤ, (d₂ : ℝ) * c₂ = m * (t : ℝ))
    (hk₁ : |k - c₁| ≤ (K : ℝ)) (hk₂ : |k - c₂| ≤ (K : ℝ)) : c₁ = c₂ := by
  obtain ⟨t₁, h₁⟩ := h₁
  obtain ⟨t₂, h₂⟩ := h₂
  let r : ℤ := d₂ * t₁ - d₁ * t₂
  have h : (m : ℝ) * r = d₁ * (d₂ : ℝ) * (c₁ - c₂) := by
    unfold r
    push_cast
    calc
      _ = d₂ * ((m : ℝ) * t₁) - d₁ * ((m : ℝ) * t₂) := by ring
      _ = _ := by rw [← h₁, ← h₂]; ring
  have hd : 0 < (d₁ : ℝ) * d₂ := by positivity
  have hr : r = 0 := by
    by_contra hr
    have hone : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    have hk : |c₁ - c₂| ≤ (2 : ℝ) * K := by
      rw [abs_sub_comm k c₁] at hk₁
      exact (abs_sub_le c₁ k c₂).trans (by linarith)
    have hs : 2 * (K : ℝ) * d₁ * d₂ < m := by exact_mod_cast hsep
    apply (not_le.mpr hs)
    calc
      (m : ℝ) ≤ m * |(r : ℝ)| := le_mul_of_one_le_right (by positivity) hone
      _ = |(m : ℝ) * r| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ = d₁ * (d₂ : ℝ) * |c₁ - c₂| := by rw [h, abs_mul, abs_of_pos hd]
      _ ≤ d₁ * (d₂ : ℝ) * (2 * K) := mul_le_mul_of_nonneg_left hk hd.le
      _ = _ := by ring
  rw [hr, Int.cast_zero, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd.ne')

/-- Bézout for a real point on two rational lattices. -/
theorem coprime_grid_multiple {a b M : ℕ} {x : ℝ} (hab : Nat.Coprime a b)
    (ha : ∃ u : ℤ, (a : ℝ) * x = M * (u : ℝ))
    (hb : ∃ v : ℤ, (b : ℝ) * x = M * (v : ℝ)) :
    ∃ w : ℤ, x = M * (w : ℝ) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have he : (1 : ℝ) = a * (Nat.gcdA a b : ℝ) + b * (Nat.gcdB a b : ℝ) := by
    exact_mod_cast h
  refine ⟨Nat.gcdA a b * u + Nat.gcdB a b * v, ?_⟩
  push_cast
  calc
    x = (a * (Nat.gcdA a b : ℝ) + b * (Nat.gcdB a b : ℝ)) * x := by rw [← he, one_mul]
    _ = Nat.gcdA a b * ((a : ℝ) * x) + Nat.gcdB a b * ((b : ℝ) * x) := by ring
    _ = _ := by rw [hu, hv]; ring

/-- Reduce an integer label to the standard range. The grid centre is
allowed to be negative or just above the largest frequency index. -/
theorem mem_majorArcs_of_grid_centre {M D K : ℕ} [NeZero M] {k : ZMod M} {c : ℝ}
    (hdiv : D ∣ M) (hc : ∃ a : ℤ, (D : ℝ) * c = M * (a : ℝ))
    (hk : |(k.val : ℝ) - c| ≤ K) : k ∈ majorArcs M D K := by
  obtain ⟨a, hc⟩ := hc
  have hd : 0 < D := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos M)
  have hde : (D : ℝ) * ((M / D : ℕ) : ℝ) = M := by exact_mod_cast Nat.mul_div_cancel' hdiv
  have he : c = (a : ℝ) * (M / D : ℕ) := by
    apply mul_left_cancel₀ (show (D : ℝ) ≠ 0 by positivity)
    rw [hc, mul_left_comm, hde, mul_comm]
  let r : ℤ := k.val - a * (M / D : ℕ)
  have hr : |r| ≤ (K : ℤ) := by
    rw [he] at hk
    have hh : ((|r| : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by
      unfold r
      push_cast
      exact hk
    exact_mod_cast hh
  let b := (a % D).toNat
  have hd' : (0 : ℤ) < D := by exact_mod_cast hd
  have hb : (b : ℤ) = a % D := Int.toNat_of_nonneg (Int.emod_nonneg a hd'.ne')
  have hblt : b < D := by
    have h : (b : ℤ) < D := by rw [hb]; exact Int.emod_lt_of_pos a hd'
    exact_mod_cast h
  apply mem_majorArcs.mpr
  refine ⟨b, hblt, r, (abs_le.mp hr).1, (abs_le.mp hr).2, ?_⟩
  have hlabel : (b : ℤ) + D * (a / D) = a := by rw [hb]; exact Int.emod_add_mul_ediv a D
  have heq : (b : ℤ) * (M / D : ℕ) + r + M * (a / D) = k.val := by
    have hM : (D : ℤ) * (M / D : ℕ) = M := by exact_mod_cast Nat.mul_div_cancel' hdiv
    unfold r
    calc
      _ = (k.val : ℤ) + ((b : ℤ) + D * (a / D) - a) * (M / D : ℕ) := by
        conv_lhs => arg 2; lhs; rw [← hM]
        ring
      _ = _ := by rw [hlabel, sub_self, zero_mul, add_zero]
  have hz := congrArg (fun n : ℤ => (n : ZMod M)) heq
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, ZMod.natCast_zmod_val] using hz

end Erdos1110

end CentresArithmetic

section Centres

/-! Retained Fourier indices. The phase identities are stated after clearing
denominators. No estimates on schedule probabilities occur in this step. -/

namespace Erdos1110

/-- An expanding wing with row modulus `Q`, label multiplier `A` and
column moduli `P`. Index `j` refers to the state after `j` transitions. -/
structure GridWing where
  A : ℕ
  Q : ℕ
  n : ℕ
  P : ℕ → ℕ
  R : ℕ → ℕ
  posA : 0 < A
  posQ : 0 < Q
  posR : ∀ j ≤ n, 0 < R j
  dvdQ : A ∣ Q
  initial : R 0 = 1
  step : ∀ j < n, R (j + 1) = P j * R j

namespace GridWing

variable (w : GridWing)

/-- Full row modulus. -/
def B : ℕ := w.Q ^ w.n

/-- Denominator contribution, independent of the schedule order. -/
def denom (L : ℕ) : ℕ := w.A * w.Q ^ L

/-- Column multiplier, possibly dependent on the schedule order. -/
def mult (j : ℕ) : ℕ := w.A * w.R j

theorem mult_pos {j : ℕ} (hj : j ≤ w.n) : 0 < w.mult j := Nat.mul_pos w.posA (w.posR j hj)

theorem denom_dvd {L : ℕ} (hL : L < w.n) : w.denom L ∣ w.B := by
  exact dvd_trans (mul_dvd_mul w.dvdQ (dvd_refl (w.Q ^ L)))
    (by rw [← pow_succ']; exact pow_dvd_pow _ hL)

/-- A phase representative at frequency `k`, modulo an arbitrary integer. -/
def IsState (m k j : ℕ) (z : ℝ) : Prop :=
  ∃ b : ℤ, (w.mult j : ℝ) * k = (m : ℝ) * w.Q ^ j * (z + b)

variable {w} {m k j L K : ℕ} {z : ℕ → ℝ}

theorem isState_iff (hm : 0 < m) {x : ℝ} :
    w.IsState m k j x ↔ ∃ b : ℤ, x = (w.mult j : ℝ) * k / (m * (w.Q : ℝ) ^ j) - b := by
  have hQ := w.posQ
  have h : (m : ℝ) * w.Q ^ j ≠ 0 := by positivity
  unfold IsState
  apply exists_congr
  intro b
  rw [eq_sub_iff_add_eq, eq_div_iff h, mul_comm (x + (b : ℝ)), eq_comm]

/-- A zero-correction stretch with both endpoint congruences. The size
hypothesis is the finite form of the drift estimate used to choose `K`. -/
structure Retained (w : GridWing) (m k L K : ℕ) (z : ℕ → ℝ) : Prop where
  interior : L < w.n
  length : L ≤ w.n - L
  first : w.IsState m k L (z L)
  last : w.IsState m k (w.n - L) (z (w.n - L))
  zero : ∀ j, L ≤ j → j < w.n - L → (w.Q : ℝ) * z (j + 1) = (w.P j : ℝ) * z j
  bounded : |z (w.n - L)| ≤ 1
  scale : m * w.Q ^ (w.n - L) ≤ w.mult (w.n - L) * K

/-- Exact transport of the initial residual through any prefix of the run. -/
theorem Retained.propagate (h : w.Retained m k L K z) {c : ℝ}
    (hc : (w.mult L : ℝ) * (k - c) = (m : ℝ) * w.Q ^ L * z L)
    (hL : L ≤ j) (hj : j ≤ w.n - L) :
    (w.mult j : ℝ) * (k - c) = (m : ℝ) * w.Q ^ j * z j := by
  induction j, hL using Nat.le_induction with
  | base => exact hc
  | succ j hLj ih =>
    have hs : w.mult (j + 1) = w.P j * w.mult j := by
      unfold mult
      rw [w.step j (lt_of_lt_of_le hj (Nat.sub_le _ _))]
      ring
    rw [hs, Nat.cast_mul, mul_assoc, ih (Nat.le_of_succ_le hj), pow_succ]
    calc
      _ = (m : ℝ) * w.Q ^ j * ((w.P j : ℝ) * z j) := by ring
      _ = _ := by rw [← h.zero j hLj hj]; ring

/-- A single run gives a centre in the coarse lattice from its initial
state. Its terminal state proves both accuracy and a second lattice identity. -/
theorem Retained.centre (h : w.Retained m k L K z) :
    ∃ c : ℝ, (∃ t : ℤ, (w.mult L : ℝ) * c = m * (t : ℝ)) ∧
      |(k : ℝ) - c| ≤ K ∧
      ∃ b : ℤ, (w.mult (w.n - L) : ℝ) * c = (m : ℝ) * w.Q ^ (w.n - L) * b := by
  obtain ⟨b, hb⟩ := h.first
  let t : ℤ := (w.Q : ℤ) ^ L * b
  let c := (m : ℝ) * (t : ℝ) / w.mult L
  have hd : (w.mult L : ℝ) ≠ 0 := by
    exact_mod_cast (w.mult_pos h.interior.le).ne'
  have hc : (w.mult L : ℝ) * c = m * (t : ℝ) := mul_div_cancel₀ _ hd
  refine ⟨c, ⟨t, hc⟩, ?_⟩
  have hstart : (w.mult L : ℝ) * (k - c) = (m : ℝ) * w.Q ^ L * z L := by
    rw [mul_sub, hb, hc]
    unfold t
    push_cast
    ring
  have hlast := h.propagate hstart h.length le_rfl
  constructor
  · have hd' : (0 : ℝ) < w.mult (w.n - L) := by
      exact_mod_cast w.mult_pos (Nat.sub_le w.n L)
    apply le_of_mul_le_mul_left _ hd'
    calc
      _ = |(w.mult (w.n - L) : ℝ) * (k - c)| := by rw [abs_mul, abs_of_pos hd']
      _ = (m : ℝ) * w.Q ^ (w.n - L) * |z (w.n - L)| := by
        rw [hlast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m * (w.Q : ℝ) ^ (w.n - L))]
      _ ≤ (m : ℝ) * w.Q ^ (w.n - L) := mul_le_of_le_one_right (by positivity) h.bounded
      _ ≤ _ := by exact_mod_cast h.scale
  · obtain ⟨v, hv⟩ := h.last
    refine ⟨v, ?_⟩
    rw [mul_sub, hv, mul_add] at hlast
    exact (sub_eq_iff_eq_add.mp hlast).symm |> add_left_cancel

/-- Convert the terminal congruence to the full grid, optionally
multiplying the label by an extra denominator factor `D'`. -/
theorem late_multiple {c : ℝ} (hL : L ≤ w.n)
    (hc : ∃ b : ℤ, (w.mult (w.n - L) : ℝ) * c = (m : ℝ) * w.Q ^ (w.n - L) * b)
    (B' D' : ℕ) :
    ∃ u : ℤ, ((w.R (w.n - L) * B' : ℕ) : ℝ) * (((w.denom L * D' : ℕ) : ℝ) * c) =
      ((w.B * B' * m : ℕ) : ℝ) * u := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨b * D', ?_⟩
  have hpow : (w.Q : ℝ) ^ w.n = (w.Q : ℝ) ^ (w.n - L) * w.Q ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hL]
  unfold B denom
  push_cast
  calc
    _ = ((w.mult (w.n - L) : ℝ) * c) * (B' * (w.Q : ℝ) ^ L * D') := by
      unfold mult
      push_cast
      ring
    _ = _ := by rw [hb, hpow]; ring

end GridWing

/-- If the two runs survive, their centres coincide and the coprime
parts of the two late moduli cancel. This puts the actual frequency in
the fixed major arcs used by finite Fourier transfer. -/
theorem retained_mem_majorArcs {w₁ w₂ : GridWing} {m M L K : ℕ} [NeZero M]
    {k : ZMod M} {z₁ z₂ : ℕ → ℝ}
    (hM : M = w₁.B * w₂.B * m)
    (h₁ : w₁.Retained m k.val L K z₁) (h₂ : w₂.Retained m k.val L K z₂)
    (hsep : 2 * K * w₁.mult L * w₂.mult L < m)
    (hcop : Nat.Coprime (w₁.R (w₁.n - L) * w₂.B) (w₂.R (w₂.n - L) * w₁.B)) :
    k ∈ majorArcs M (w₁.denom L * w₂.denom L) K := by
  obtain ⟨c₁, hc₁, hk₁, hv₁⟩ := h₁.centre
  obtain ⟨c₂, hc₂, hk₂, hv₂⟩ := h₂.centre
  have he := grid_centres_eq (w₁.mult_pos h₁.interior.le) (w₂.mult_pos h₂.interior.le)
    hsep hc₁ hc₂ hk₁ hk₂
  subst c₂
  have hp := GridWing.late_multiple h₁.interior.le hv₁ w₂.B (w₂.denom L)
  have hq := GridWing.late_multiple h₂.interior.le hv₂ w₁.B (w₁.denom L)
  rw [Nat.mul_comm w₂.B w₁.B, Nat.mul_comm (w₂.denom L) (w₁.denom L)] at hq
  rw [← hM] at hp hq
  have hd : w₁.denom L * w₂.denom L ∣ M := by
    rw [hM]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (w₁.denom_dvd h₁.interior)
      (w₂.denom_dvd h₂.interior)) m
  exact mem_majorArcs_of_grid_centre hd (coprime_grid_multiple hcop hp hq) hk₁

/-- The coprimality for the previous lemma holds for arbitrary powers
of coprime bases. Neither base is required to be prime. -/
theorem coprime_cross_powers {p q : ℕ} (hpq : Nat.Coprime p q) (a b c d : ℕ) :
    Nat.Coprime (p ^ a * p ^ b) (q ^ c * q ^ d) := by
  rw [← pow_add, ← pow_add]
  exact hpq.pow _ _

end Erdos1110

end Centres

section MajorArcsSchedule

/-!
# Uniform half-tall schedules from one physical menu

Schedules index the expanding direction. The physical word reads the
same schedule backwards. This makes the multiplier at depth `j` depend
only on the first `j` height choices. All orderings have the same product.
-/

namespace Erdos1110

open Finset ZMod
noncomputable section

/-- The same physical digits fit the short and tall columns. -/
structure GridAlphabet (p q : ℕ) where
  h : ℕ
  step : ℕ
  w : ℕ
  A : ℕ
  D : Finset ℕ
  hp : 1 < p
  hq : 1 < q
  width : 0 < w
  tall : 0 < step
  posA : 0 < A
  dvdQ : A ∣ q ^ w
  expands : q ^ w < p ^ h
  nonempty : D.Nonempty
  small : ∀ d ∈ D, d < p ^ h
  boxes : ∀ d ∈ D, BoxRep p q h w d
  units : ∀ d ∈ D, Nat.Coprime d q
  balanced : ∃ K c : ℕ, Menu.Balanced A (q ^ w) K c D

namespace GridAlphabet

variable {p q n : ℕ} (G : GridAlphabet p q)

/-- One tall and one short column together. -/
def pairHeight := G.h + (G.h + G.step)

theorem expands_pair : q ^ (G.w * 2) < p ^ G.pairHeight := by
  rw [pairHeight, pow_mul, sq, pow_add]
  have hQ : 0 < q ^ G.w := Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  exact (Nat.mul_lt_mul_of_pos_right G.expands hQ).trans_le
    (Nat.mul_le_mul_left _ (G.expands.le.trans
      (Nat.pow_le_pow_right G.hp.le (Nat.le_add_right _ _))))

def tallSets (n : ℕ) := (range (2 * n)).powersetCard n

theorem tallSets_nonempty (n : ℕ) : (tallSets n).Nonempty :=
  powersetCard_nonempty.mpr (by rw [card_range]; omega)

def schedules (n : ℕ) := GridLaw.uniform (tallSets n) (tallSets_nonempty n)

theorem schedule_wt (n : ℕ) (t : Finset ℕ) :
    (schedules n).wt t = (((2 * n).choose n : ℕ) : ℝ)⁻¹ := by
  simp only [schedules, GridLaw.uniform, tallSets, card_powersetCard, card_range]

def height (t : Finset ℕ) (j : ℕ) := G.h + if j ∈ t then G.step else 0

def R (t : Finset ℕ) (j : ℕ) := ∏ i ∈ range j, p ^ G.height t i

theorem small_height (t : Finset ℕ) (j : ℕ) : G.h ≤ G.height t j :=
  Nat.le_add_right _ _

theorem large_height (t : Finset ℕ) (j : ℕ) : G.height t j ≤ G.h + G.step := by
  unfold height
  split <;> omega

theorem R_eq (t : Finset ℕ) (j : ℕ) :
    G.R t j = p ^ (G.h * j + G.step * ((range j).filter (· ∈ t)).card) := by
  rw [R, prod_pow_eq_pow_sum]
  simp only [height, sum_add_distrib, ← sum_filter, sum_const, card_range,
    smul_eq_mul, Nat.mul_comm G.h, Nat.mul_comm G.step]

theorem R_end {t : Finset ℕ} (ht : t ∈ tallSets n) :
    G.R t (2 * n) = p ^ (G.pairHeight * n) := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
  have eq : (range (2 * n)).filter (· ∈ t) = t := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  rw [R_eq, eq, hc, pairHeight]
  congr 1
  ring

/-- Physical digits are read in the opposite direction from the expanding
phases, so the first height in the reading is the last schedule bit. -/
def wordHeight (n : ℕ) (t : Finset ℕ) (i : ℕ) := G.height t (2 * n - 1 - i)

theorem total_height {t : Finset ℕ} (ht : t ∈ tallSets n) :
    (∏ i ∈ range (2 * n), p ^ G.wordHeight n t i) = p ^ (G.pairHeight * n) := by
  unfold wordHeight
  rw [prod_range_reflect (fun i => p ^ G.height t i)]
  exact G.R_end ht

def wing (hn : 0 < n) : PhysicalWing p q G.w (2 * n) (Finset ℕ) where
  length := by omega
  width := G.width
  schedules := schedules n
  height := G.wordHeight n
  digits _ _ := GridLaw.uniform G.D G.nonempty
  columns := p ^ (G.pairHeight * n)
  cap _ ht := (G.total_height ht).le
  expands t _ i _ := G.expands.trans_le (Nat.pow_le_pow_right G.hp.le (G.small_height t _))
  small t _ i d hd := (G.small d hd).le.trans
    (Nat.pow_le_pow_right G.hp.le (G.small_height t _))
  boxes t _ i d hd := (G.boxes d hd).mono (G.small_height t _) le_rfl
  units _ _ d hd := G.units d hd

theorem wing_balance (hn : 0 < n) : (G.wing hn).HasBalance G.A := by
  have : NeZero G.A := ⟨G.posA.ne'⟩
  have : NeZero q := ⟨(Nat.zero_lt_of_lt G.hq).ne'⟩
  obtain ⟨K, c, h⟩ := G.balanced
  exact fun _ _ _ => GridLaw.balanced_of_menu G.nonempty h

theorem wing_factor (hn : 0 < n) (t : Finset ℕ) (i : Fin (2 * n)) :
    (G.wing hn).factor t i = (q ^ G.w) ^ i.val * G.R t (2 * n - 1 - i.val) := by
  change (q ^ G.w) ^ i.val *
    (∏ j ∈ Ico (i.val + 1) (2 * n), p ^ G.height t (2 * n - 1 - j)) = _
  rw [prod_Ico_reflect (fun j => p ^ G.height t j) (i.val + 1)
    (m := 2 * n) (n := 2 * n - 1) (by omega),
    show 2 * n - 1 + 1 - 2 * n = 0 by omega,
    show 2 * n - 1 + 1 - (i.val + 1) = 2 * n - 1 - i.val by omega,
    Nat.Ico_zero_eq_range, R]

/-- A `GridWing` records exactly the products seen in `wing_factor`. -/
def expanding (n : ℕ) (t : Finset ℕ) : GridWing where
  A := G.A
  Q := q ^ G.w
  n := 2 * n
  P j := p ^ G.height t j
  R := G.R t
  posA := G.posA
  posQ := Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  posR j _ := prod_pos fun _ _ => Nat.pow_pos (Nat.zero_lt_of_lt G.hp)
  dvdQ := G.dvdQ
  initial := by simp [R]
  step j _ := by simp only [R, prod_range_succ, Nat.mul_comm]

/-- Physical denominator before any reduction of the root frequency. -/
def angle {m B : ℕ} (j : ZMod m) (u : ZMod B) : ℝ :=
  ((j.val + m * u.val : ℕ) : ℝ) / ((B * m : ℕ) : ℝ)

theorem mask_at_root {m B : ℕ} [NeZero m] [NeZero B]
    (P : GridLaw ℕ) (j : ZMod m) (u : ZMod B) (v : ℕ) :
    dft (P.law (B * m) id) ((v : ZMod (B * m)) * GridLaw.rootFreq j u) =
      P.mask (v * angle j u) := by
  unfold angle GridLaw.rootFreq
  rw [← Nat.cast_mul, ← GridLaw.mask_mod, Nat.cast_mul, mul_div_assoc]

def phase (n : ℕ) (t : Finset ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (G.R t i : ℝ) * ((q ^ G.w : ℕ) : ℝ) ^ (2 * n - 1 - i) * x

def maskProduct (n : ℕ) (t : Finset ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range (2 * n), ‖(GridLaw.uniform G.D G.nonempty).mask (G.phase n t x i)‖

theorem scheduleWeight_eq {m B : ℕ} [NeZero m] [NeZero B]
    (hn : 0 < n) (j : ZMod m) (u : ZMod B) (t : ↥(schedules n).outcomes) :
    (schedules n).scheduleWeight (G.wing hn).sample (G.wing hn).read j u t =
      (((2 * n).choose n : ℕ) : ℝ)⁻¹ * G.maskProduct n t (angle j u) := by
  refine ((G.wing hn).scheduleWeight_eq j u t).trans ?_
  rw [← schedule_wt n t.val, maskProduct,
    ← prod_range_reflect (fun i => ‖(GridLaw.uniform G.D G.nonempty).mask
      (G.phase n t (angle j u) i)‖), ← Fin.prod_univ_eq_prod_range]
  refine congrArg ((schedules n).wt t.val * ·) (prod_congr rfl ?_)
  intro i _
  rw [wing_factor, mask_at_root, phase, show 2 * n - 1 - (2 * n - 1 - i.val) = i.val by omega]
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (((q ^ G.w : ℕ) : ℝ) ^ i.val)]
  rfl

end GridAlphabet
end
end Erdos1110

end MajorArcsSchedule
