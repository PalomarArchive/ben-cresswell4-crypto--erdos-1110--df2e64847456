module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

section FiniteTransfer

/-! Finite Fourier transfer for the proposed density argument, independent of
the still-unverified estimates on the digit distributions. -/

open Finset ZMod
open scoped ComplexConjugate

namespace Erdos1110

variable {N : ℕ} [NeZero N]

theorem fourierSwap (a b : ZMod N → ℂ) :
    (∑ k, dft a k * b k) = ∑ j, a j * dft b j := by
  simp only [dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm k j]
  ring

/-- Counting measure, with the negative argument accounting for the DFT sign. -/
theorem fourierPair (a b : ZMod N → ℂ) :
    (∑ k, dft a k * dft b (-k)) = (N : ℂ) * ∑ j, a j * b j := by
  rw [fourierSwap a (fun k => dft b (-k)), dft_comp_neg, dft_dft, mul_sum]
  exact sum_congr rfl fun j _ => by
    simp only [neg_neg, smul_eq_mul]
    ring

theorem fourierEnergy (f : ZMod N → ℂ) :
    (∑ k, ‖dft f k‖ ^ 2) = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have eq (k : ZMod N) :
      dft (fun j => conj (f j)) (-k) = conj (dft f k) := by
    rw [dft_apply, dft_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul, map_mul, mul_neg, neg_neg]
    rw [← AddChar.map_neg_eq_conj, neg_neg]
  have h := fourierPair f (fun j => conj (f j))
  simp only [eq, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using h

theorem dftNormBound (a : ZMod N → ℂ) (k : ZMod N) :
    ‖dft a k‖ ≤ ∑ j, ‖a j‖ := by
  rw [dft_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [smul_eq_mul, norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul, le_refl]

/-- A finite version of the density squeeze. The measure has mass and total
variation one. The discrepancy is constant on its support and bounded by one
everywhere. Its transform need only be controlled on the selected frequencies.
The complementary Fourier energy is an unnormalised sum. -/
theorem finiteTransfer (μ f : ZMod N → ℂ) (s : Finset (ZMod N)) (gap : ℂ)
    (a e : ℝ) (he : 0 ≤ e)
    (mass : ∑ x, μ x = 1) (tv : ∑ x, ‖μ x‖ ≤ 1)
    (supp : ∀ x, μ x ≠ 0 → f x = gap)
    (bounded : ∀ x, ‖f x‖ ≤ 1)
    (small : ∀ k ∈ s, ‖dft f (-k)‖ ≤ N * a)
    (tail : ∑ k ∈ sᶜ, ‖dft μ k‖ ^ 2 ≤ e ^ 2) :
    ‖gap‖ ≤ s.card * a + e := by
  have p : (∑ x, μ x * f x) = gap := by
    calc
      _ = ∑ x, μ x * gap := sum_congr rfl fun x _ => by
        by_cases h : μ x = 0
        · simp [h]
        · rw [supp x h]
      _ = gap := by rw [← sum_mul, mass, one_mul]
  have major : (∑ k ∈ s, ‖dft μ k‖ * ‖dft f (-k)‖) ≤ s.card * ((N : ℝ) * a) := by
    calc
      _ ≤ ∑ _k ∈ s, (N : ℝ) * a := sum_le_sum fun k hk =>
        (mul_le_of_le_one_left (norm_nonneg _) ((dftNormBound μ k).trans tv)).trans (small k hk)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have energy : (∑ k ∈ sᶜ, ‖dft f (-k)‖ ^ 2) ≤ (N : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ k, ‖dft f (-k)‖ ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ∑ k, ‖dft f k‖ ^ 2 := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
      _ = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := fourierEnergy f
      _ ≤ (N : ℝ) * ∑ _j : ZMod N, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact sum_le_sum fun j _ => pow_le_one₀ (norm_nonneg _) (bounded j)
      _ = _ := by simp [ZMod.card, sq]
  have minor : (∑ k ∈ sᶜ, ‖dft μ k‖ * ‖dft f (-k)‖) ≤ e * N := by
    apply le_of_sq_le_sq _ (mul_nonneg he (Nat.cast_nonneg N))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq sᶜ (fun k => ‖dft μ k‖) (fun k => ‖dft f (-k)‖)).trans
      (mul_le_mul tail energy (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = ‖(N : ℂ) * gap‖ := by rw [norm_mul, Complex.norm_natCast]
    _ = ‖∑ k, dft μ k * dft f (-k)‖ := by rw [fourierPair, p]
    _ ≤ ∑ k, ‖dft μ k * dft f (-k)‖ := norm_sum_le _ _
    _ ≤ (s.card : ℝ) * (N * a) + e * N := by
      simp only [norm_mul]
      rw [← sum_add_sum_compl s]
      exact add_le_add major minor
    _ = _ := by ring

/-- At arbitrarily small tolerances it suffices to exhibit a single finite
instance. Its size, the selected modes and both functions may vary. -/
theorem gap_zero (gap : ℂ)
    (instances : ∀ η : ℝ, 0 < η →
      ∃ (M : ℕ) (_ : NeZero M) (μ f : ZMod M → ℂ) (s : Finset (ZMod M)) (a : ℝ),
        (∑ x, μ x) = 1 ∧ (∑ x, ‖μ x‖) ≤ 1 ∧
        (∀ x, μ x ≠ 0 → f x = gap) ∧ (∀ x, ‖f x‖ ≤ 1) ∧
        (∀ k ∈ s, ‖dft f (-k)‖ ≤ M * a) ∧
        (∑ k ∈ sᶜ, ‖dft μ k‖ ^ 2) ≤ η ^ 2 ∧ (s.card : ℝ) * a ≤ η) :
    gap = 0 := by
  by_contra ne
  have h := norm_pos_iff.mpr ne
  obtain ⟨M, inst, μ, f, s, a, hm, ht, hs, hb, hd, he, ha⟩ :=
    instances (‖gap‖ / 3) (by positivity)
  let : NeZero M := inst
  have bound := finiteTransfer μ f s gap a (‖gap‖ / 3) (by positivity) hm ht hs hb hd he
  linarith

end Erdos1110

end FiniteTransfer

section MajorArcsDefs

/-! Grid frequencies and residue-interval cells for finite Fourier transfer. -/

namespace Erdos1110

open Finset

/-- Frequencies on a grid of size `M` within `K` steps of a multiple of
`M / D`. Applications assume `D ∣ M`. Taking the image handles any overlap. -/
def majorArcs (M D K : ℕ) [NeZero M] : Finset (ZMod M) :=
  ((range D) ×ˢ Icc (-(K : ℤ)) (K : ℤ)).image fun p =>
    (p.1 : ZMod M) * ((M / D : ℕ) : ZMod M) + (p.2 : ZMod M)

theorem mem_majorArcs {M : ℕ} [NeZero M] {D K : ℕ} {k : ZMod M} :
    k ∈ majorArcs M D K ↔ ∃ a : ℕ, a < D ∧ ∃ r : ℤ, -(K : ℤ) ≤ r ∧ r ≤ K ∧
      (a : ZMod M) * ((M / D : ℕ) : ZMod M) + (r : ZMod M) = k := by
  simp only [majorArcs, mem_image, Prod.exists, mem_product, mem_range, mem_Icc]
  constructor
  · rintro ⟨a, r, ⟨ha, hr₁, hr₂⟩, hk⟩
    exact ⟨a, ha, r, hr₁, hr₂, hk⟩
  · rintro ⟨a, ha, r, hr₁, hr₂, hk⟩
    exact ⟨a, r, ⟨ha, hr₁, hr₂⟩, hk⟩

/-- The residue `b` and the `h`-th right-closed subinterval of `(0,Y]`. -/
def arcCell (Y D H b h : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter fun n => n % D = b ∧ h * Y < H * n ∧ H * n ≤ (h + 1) * Y

/-- Total absolute discrepancy on a fixed finite grid of cells. -/
noncomputable def cellError (Y D H : ℕ) (g : ℕ → ℂ) : ℝ :=
  ∑ b ∈ range D, ∑ h ∈ range H, ‖∑ n ∈ arcCell Y D H b h, g n‖

end Erdos1110

end MajorArcsDefs

section MajorArcs

/-!
# Finite Fourier transfer from discrepancies on residue-interval cells

At frequency `a * (M / D) + r` the first phase is constant on each residue
class. On one interval the second phase varies by at most `2π K / H`.
The argument works even when the arcs overlap or some cells are empty.
-/

namespace Erdos1110

open Finset ZMod
open scoped Real

variable {M : ℕ} [NeZero M] {Y D H K : ℕ}

theorem card_majorArcs_le (M D K : ℕ) [NeZero M] :
    (majorArcs M D K).card ≤ D * (2 * K + 1) := by
  unfold majorArcs
  refine card_image_le.trans ?_
  rw [card_product, card_range, Int.card_Icc]
  exact Nat.mul_le_mul_left D (by omega)

/-- The cells give an exact partition, including points on interval boundaries. -/
theorem sum_arcCell {A : Type*} [AddCommMonoid A] (g : ℕ → A)
    (hY : 0 < Y) (hD : 0 < D) (hH : 0 < H) :
    ∑ b ∈ range D, ∑ h ∈ range H, ∑ n ∈ arcCell Y D H b h, g n =
      ∑ n ∈ Icc 1 Y, g n := by
  let label (n : ℕ) := (n % D, (H * n - 1) / Y)
  have maps : ∀ n ∈ Icc 1 Y, label n ∈ range D ×ˢ range H := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hD), mem_range.mpr ?_⟩
    change (H * n - 1) / Y < H
    apply (Nat.div_lt_iff_lt_mul hY).mpr
    have := Nat.mul_le_mul_left H hn₂
    have := Nat.mul_pos hH hY
    omega
  have cells (b h : ℕ) : arcCell Y D H b h =
      (Icc 1 Y).filter fun n => label n = (b, h) := by
    apply filter_congr
    intro n hn
    have hn' : 0 < H * n := Nat.mul_pos hH (mem_Icc.mp hn).1
    simp only [label, Prod.mk.injEq]
    apply and_congr_right
    intro _
    have hlt : (H * n - 1) / Y < h + 1 ↔ (H * n - 1) / Y ≤ h := Nat.lt_succ_iff
    rw [le_antisymm_iff, ← hlt, Nat.div_lt_iff_lt_mul hY,
      Nat.le_div_iff_mul_le hY]
    omega
  simp_rw [cells]
  rw [← sum_product']
  exact sum_fiberwise_of_maps_to maps g

theorem cellError_nonneg (Y D H : ℕ) (g : ℕ → ℂ) : 0 ≤ cellError Y D H g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

/-- Restrict the cyclic sum to ordinary positive integers, using their
canonical representatives. The sign of the index cancels the DFT sign. -/
theorem dft_cut (f : ZMod M → ℂ) (k : ZMod M) (hYM : Y < M)
    (cut : ∀ x : ZMod M, x.val ∉ Icc 1 Y → f x = 0) :
    dft f (-k) = ∑ n ∈ Icc 1 Y, stdAddChar ((n : ZMod M) * k) * f n := by
  simp only [dft_apply, mul_neg, neg_neg, smul_eq_mul]
  symm
  apply sum_of_injOn (fun n : ℕ => (n : ZMod M))
  · intro n hn m hm eq
    have hnm : (n : ZMod M).val = (m : ZMod M).val := congrArg ZMod.val eq
    rwa [val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hYM),
      val_natCast_of_lt ((mem_Icc.mp hm).2.trans_lt hYM)] at hnm
  · exact fun _ _ => mem_univ _
  · intro x _ hx
    have h : x.val ∉ Icc 1 Y := fun hx' => hx ⟨x.val, hx', natCast_zmod_val x⟩
    rw [cut x h, mul_zero]
  · exact fun _ _ => rfl

noncomputable def unitPhase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

private lemma unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private lemma unitPhase_sub (s t : ℝ) : ‖unitPhase s - unitPhase t‖ ≤ |s - t| := by
  have factor : unitPhase s - unitPhase t = (unitPhase (s - t) - 1) * unitPhase t := by
    unfold unitPhase
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  rw [factor, norm_mul, unitPhase_norm, mul_one]
  generalize s - t = x
  rw [unitPhase, Complex.exp_mul_I, add_sub_right_comm]
  norm_cast
  rw [Complex.norm_add_mul_I, Real.sqrt_le_left (abs_nonneg _), sq_abs]
  linarith [Real.cos_sq_add_sin_sq x, Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma splitPhase (a n b : ℕ) (r : ℤ) (hDM : D ∣ M) (hb : n % D = b) :
    stdAddChar ((n : ZMod M) * ((a : ZMod M) * ((M / D : ℕ) : ZMod M) + (r : ZMod M))) =
      stdAddChar ((b : ZMod M) * ((a : ZMod M) * ((M / D : ℕ) : ZMod M))) *
        unitPhase (2 * π * r * n / M) := by
  have zero : (D : ZMod M) * ((M / D : ℕ) : ZMod M) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hDM, natCast_self]
  have reduce : (n : ZMod M) * ((a : ZMod M) * ((M / D : ℕ) : ZMod M)) =
      (b : ZMod M) * ((a : ZMod M) * ((M / D : ℕ) : ZMod M)) := by
    have hn : (n : ZMod M) = (b : ZMod M) + D * ((n / D : ℕ) : ZMod M) := by
      rw [← hb, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    rw [hn, add_mul]
    have hzero : (D : ZMod M) * ((n / D : ℕ) : ZMod M) * ((a : ZMod M) * ((M / D : ℕ) : ZMod M)) = 0 := by
      calc
        _ = (D : ZMod M) * ((M / D : ℕ) : ZMod M) *
            (((n / D : ℕ) : ZMod M) * a) := by ring
        _ = 0 := by rw [zero, zero_mul]
    rw [hzero, add_zero]
  rw [mul_add, AddChar.map_add_eq_mul, reduce]
  congr 1
  rw [show (n : ZMod M) * (r : ZMod M) = (((n : ℤ) * r : ℤ) : ZMod M) by simp,
    stdAddChar_coe, unitPhase]
  congr 1
  push_cast
  ring

omit [NeZero M] in
private lemma arcVariation {r : ℤ} {h n : ℕ} (hl : -(K : ℤ) ≤ r) (hr : r ≤ K)
    (hYM : Y < M) (hH : 0 < H) (left : h * Y < H * n) (right : H * n ≤ (h + 1) * Y) :
    |2 * π * r * n / (M : ℝ) - 2 * π * r * h * Y / ((M : ℝ) * H)| ≤ 2 * π * K / H := by
  have posH : (0 : ℝ) < H := by exact_mod_cast hH
  have posM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le Y).trans_lt hYM
  have pos : (h : ℝ) * Y < H * (n : ℝ) := by exact_mod_cast left
  have top : (H : ℝ) * n ≤ (h + (1 : ℝ)) * Y := by exact_mod_cast right
  have cap : (Y : ℝ) < M := by exact_mod_cast hYM
  have bound : |(r : ℝ)| ≤ K := abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  have eq : 2 * π * r * n / (M : ℝ) - 2 * π * r * h * Y / ((M : ℝ) * H) =
      2 * π * r * ((H : ℝ) * n - h * (Y : ℝ)) / (M * (H : ℝ)) := by
    field_simp
  rw [eq, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π),
    abs_of_pos (sub_pos.mpr pos), abs_of_pos (mul_pos posM posH)]
  calc
    _ ≤ 2 * π * K * (M : ℝ) / (M * (H : ℝ)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left bound (by positivity)) (by linarith)
          (sub_nonneg.mpr pos.le) (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- One constant phase per cell suffices for all of its summands. -/
theorem phase_on_arcCell (hYM : Y < M) (hDM : D ∣ M) (hH : 0 < H)
    {k : ZMod M} (hk : k ∈ majorArcs M D K) (b h : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ n ∈ arcCell Y D H b h,
      ‖stdAddChar ((n : ZMod M) * k) - z‖ ≤ 2 * π * K / H := by
  obtain ⟨a, _, r, hl, hr, rfl⟩ := mem_majorArcs.mp hk
  let z₀ := stdAddChar ((b : ZMod M) * ((a : ZMod M) * ((M / D : ℕ) : ZMod M)))
  have hz₀ : ‖z₀‖ = 1 := Circle.norm_coe _
  refine ⟨z₀ * unitPhase (2 * π * r * h * Y / ((M : ℝ) * H)), ?_, ?_⟩
  · rw [norm_mul, hz₀, unitPhase_norm, one_mul]
  intro n hn
  obtain ⟨_, hb, left, right⟩ := mem_filter.mp hn
  rw [splitPhase a n b r hDM hb, ← mul_sub, norm_mul, hz₀, one_mul]
  exact (unitPhase_sub _ _).trans (arcVariation hl hr hYM hH left right)

/-- A finite summation bound with a common phase and a pointwise error. -/
theorem norm_sum_mul_le_of_near {ι : Type*} (s : Finset ι) (p g : ι → ℂ)
    (z : ℂ) (e : ℝ) (hz : ‖z‖ = 1) (near : ∀ i ∈ s, ‖p i - z‖ ≤ e)
    (bounded : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ s, p i * g i‖ ≤ ‖∑ i ∈ s, g i‖ + ∑ _i ∈ s, e := by
  have split : (∑ i ∈ s, p i * g i) =
      z * (∑ i ∈ s, g i) + ∑ i ∈ s, (p i - z) * g i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [split]
  apply (norm_add_le _ _).trans
  rw [norm_mul, hz, one_mul]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (bounded i hi)).trans (near i hi)

/-- Each selected Fourier coefficient is controlled by the same cell sum. -/
theorem dft_majorArc_le (f : ZMod M → ℂ) (hY : 0 < Y) (hYM : Y < M)
    (hD : 0 < D) (hDM : D ∣ M) (hH : 0 < H)
    (bounded : ∀ x, ‖f x‖ ≤ 1) (cut : ∀ x : ZMod M, x.val ∉ Icc 1 Y → f x = 0)
    (k : ZMod M) (hk : k ∈ majorArcs M D K) :
    ‖dft f (-k)‖ ≤ M * (cellError Y D H (fun n => f n) / Y + 2 * π * K / H) := by
  let g (n : ℕ) := f n
  let p (n : ℕ) := stdAddChar ((n : ZMod M) * k)
  let e : ℝ := 2 * π * K / H
  have hpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc : 0 ≤ cellError Y D H g := cellError_nonneg ..
  have he : 0 ≤ e := by unfold e; positivity
  rw [dft_cut f k hYM cut, ← sum_arcCell _ hY hD hH]
  calc
    _ ≤ ∑ b ∈ range D, ∑ h ∈ range H, ‖∑ n ∈ arcCell Y D H b h, p n * g n‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun b _ => norm_sum_le _ _)
    _ ≤ ∑ b ∈ range D, ∑ h ∈ range H, (‖∑ n ∈ arcCell Y D H b h, g n‖ +
          ∑ _n ∈ arcCell Y D H b h, e) := by
      refine sum_le_sum fun b _ => sum_le_sum fun h _ => ?_
      obtain ⟨z, hz, near⟩ := phase_on_arcCell hYM hDM hH hk b h
      exact norm_sum_mul_le_of_near _ p g z e hz near (fun _ _ => bounded _)
    _ = cellError Y D H g + Y * e := by
      simp only [sum_add_distrib, cellError]
      rw [sum_arcCell (fun _ => e) hY hD hH, sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp
    _ = Y * (cellError Y D H g / Y + e) := by
      rw [mul_add, mul_div_cancel₀ _ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hYM.le)
      (add_nonneg (div_nonneg hc hpos.le) he)

/-- Finite major-arc transfer. The denominator `Y` lets the normalized
cell error be estimated independently of the Fourier grid size. -/
theorem majorArcTransfer (μ f : ZMod M → ℂ) (gap : ℂ) (e : ℝ) (he : 0 ≤ e)
    (hY : 0 < Y) (hYM : Y < M) (hD : 0 < D) (hDM : D ∣ M) (hH : 0 < H)
    (mass : ∑ x, μ x = 1) (tv : ∑ x, ‖μ x‖ ≤ 1)
    (supp : ∀ x, μ x ≠ 0 → f x = gap)
    (bounded : ∀ x, ‖f x‖ ≤ 1)
    (cut : ∀ x : ZMod M, x.val ∉ Icc 1 Y → f x = 0)
    (tail : ∑ k ∈ (majorArcs M D K)ᶜ, ‖dft μ k‖ ^ 2 ≤ e ^ 2) :
    ‖gap‖ ≤ (D : ℝ) * (2 * (K : ℝ) + 1) *
      (cellError Y D H (fun n => f n) / Y + 2 * π * K / H) + e := by
  have small := dft_majorArc_le (K := K) f hY hYM hD hDM hH bounded cut
  refine (finiteTransfer μ f _ gap _ e he mass tv supp bounded small tail).trans ?_
  have hc := cellError_nonneg Y D H (fun n => f n)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_majorArcs_le M D K) (by positivity)) le_rfl

end Erdos1110

end MajorArcs

section MajorArcsLaw

/-!
# Finitely supported probability laws on the cyclic grid

The law keeps a finite set of outcomes with real weights. Equal integer
readings are merged only when pushed forward onto the Fourier grid.
In a mixture the outer outcome is sampled first, then its inner law.
-/

namespace Erdos1110

open Finset ZMod

structure GridLaw (α : Type*) where
  outcomes : Finset α
  wt : α → ℝ
  nonneg : ∀ a ∈ outcomes, 0 ≤ wt a
  mass : ∑ a ∈ outcomes, wt a = 1

namespace GridLaw

noncomputable section

variable {α β : Type*} {M : ℕ} [NeZero M]

def uniform (s : Finset α) (hs : s.Nonempty) : GridLaw α where
  outcomes := s
  wt _ := (s.card : ℝ)⁻¹
  nonneg _ _ := by positivity
  mass := by
    have h : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

def prod (P : GridLaw α) (Q : GridLaw β) : GridLaw (α × β) where
  outcomes := P.outcomes ×ˢ Q.outcomes
  wt a := P.wt a.1 * Q.wt a.2
  nonneg _ ha := mul_nonneg (P.nonneg _ (mem_product.mp ha).1) (Q.nonneg _ (mem_product.mp ha).2)
  mass := by
    rw [sum_product]
    simp only [← mul_sum, Q.mass, mul_one, P.mass]

def mix {δ : α → Type*} (P : GridLaw α) (Q : ∀ a, GridLaw (δ a)) : GridLaw (Sigma δ) where
  outcomes := P.outcomes.sigma fun a => (Q a).outcomes
  wt x := P.wt x.1 * (Q x.1).wt x.2
  nonneg x hx := mul_nonneg (P.nonneg x.1 (mem_sigma.mp hx).1) ((Q x.1).nonneg _ (mem_sigma.mp hx).2)
  mass := by
    rw [sum_sigma]
    simp only [← mul_sum, GridLaw.mass, mul_one]

def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → Type*}
    (P : ∀ i, GridLaw (δ i)) : GridLaw (∀ i, δ i) where
  outcomes := Fintype.piFinset fun i => (P i).outcomes
  wt x := ∏ i, (P i).wt (x i)
  nonneg _ hx := prod_nonneg fun i _ => (P i).nonneg _ (Fintype.mem_piFinset.mp hx i)
  mass := by
    rw [← prod_univ_sum]
    simp only [GridLaw.mass, prod_const_one]

/-- The distribution of a reading, including all collisions modulo `M`. -/
def law (P : GridLaw α) (M : ℕ) (X : α → ℕ) (z : ZMod M) : ℂ :=
  ((∑ a ∈ P.outcomes, if (X a : ZMod M) = z then P.wt a else 0 : ℝ) : ℂ)

variable (P : GridLaw α) (X : α → ℕ)

theorem law_mass : ∑ z, P.law M X z = 1 := by
  unfold law
  rw [← Complex.ofReal_sum, sum_comm]
  simp [P.mass]

theorem law_tv : ∑ z, ‖P.law M X z‖ = 1 := by
  have aux (z : ZMod M) :
      0 ≤ ∑ a ∈ P.outcomes, if (X a : ZMod M) = z then P.wt a else 0 :=
    sum_nonneg fun a ha => by split <;> first | exact P.nonneg a ha | exact le_rfl
  simp only [law, Complex.norm_real, Real.norm_of_nonneg (aux _)]
  rw [sum_comm]
  simp [P.mass]

omit [NeZero M] in
theorem law_support {z : ZMod M} (hz : P.law M X z ≠ 0) :
    ∃ a ∈ P.outcomes, (X a : ZMod M) = z := by
  by_contra! h
  apply hz
  unfold law
  rw [sum_eq_zero (fun a ha => ite_eq_right (h a ha)), Complex.ofReal_zero]

omit [NeZero M] in
theorem law_support_val {Y : ℕ} (hYM : Y < M) (hX : ∀ a ∈ P.outcomes, X a ≤ Y)
    {z : ZMod M} (hz : P.law M X z ≠ 0) : ∃ a ∈ P.outcomes, X a = z.val := by
  obtain ⟨a, ha, rfl⟩ := P.law_support X hz
  exact ⟨a, ha, (val_natCast_of_lt ((hX a ha).trans_lt hYM)).symm⟩

/-- The Fourier transform of a finite distribution is the average character. -/
theorem dft_law (k : ZMod M) :
    dft (P.law M X) k =
      ∑ a ∈ P.outcomes, (P.wt a : ℂ) * stdAddChar (-((X a : ZMod M) * k)) := by
  simp only [dft_apply, law, smul_eq_mul, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (X a : ZMod M) (mem_univ _)]
  · simp [mul_comm]
  · intro z _ hz
    rw [ite_eq_right hz.symm, Complex.ofReal_zero, mul_zero]

theorem dft_norm_le (k : ZMod M) : ‖dft (P.law M X) k‖ ≤ 1 :=
  (dftNormBound _ _).trans (P.law_tv X).le

theorem dft_mix {δ : α → Type*} (Q : ∀ a, GridLaw (δ a)) (F : Sigma δ → ℕ) (k : ZMod M) :
    dft ((P.mix Q).law M F) k =
      ∑ a ∈ P.outcomes, (P.wt a : ℂ) * dft ((Q a).law M (fun x => F ⟨a, x⟩)) k := by
  simp only [dft_law, mix, sum_sigma, Complex.ofReal_mul, mul_sum, mul_assoc]

private lemma char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod M) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Independence factors the transform of a sum into one transform per coordinate. -/
theorem dft_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → Type*}
    (Q : ∀ i, GridLaw (δ i)) (F : ∀ i, δ i → ℕ) (k : ZMod M) :
    dft ((pi Q).law M (fun x => ∑ i, F i (x i))) k =
      ∏ i, dft ((Q i).law M (F i)) k := by
  simp only [dft_law, pi, prod_univ_sum, Complex.ofReal_prod, Nat.cast_sum, sum_mul,
    ← sum_neg_distrib, char_sum, prod_mul_distrib]

theorem dft_dilate (c : ℕ) (k : ZMod M) :
    dft (P.law M (fun a => c * X a)) k = dft (P.law M X) ((c : ZMod M) * k) := by
  rw [dft_law, dft_law]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul, mul_comm (c : ZMod M), mul_assoc]

theorem dft_prod (Q : GridLaw β) (Y : β → ℕ) (b c : ℕ) (k : ZMod M) :
    dft ((P.prod Q).law M (fun x => b * X x.1 + c * Y x.2)) k =
      dft (P.law M X) ((b : ZMod M) * k) * dft (Q.law M Y) ((c : ZMod M) * k) := by
  rw [← dft_dilate, ← dft_dilate]
  simp only [dft_law, prod, sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_add, add_mul, neg_add, AddChar.map_add_eq_mul, Complex.ofReal_mul]
  ring

/-- Restrict the standard character to a divisor of the grid modulus. -/
theorem dft_shrink {L C : ℕ} [NeZero L] [NeZero C] (h : M = C * L) (v : ℕ) :
    dft (P.law M X) ((C : ZMod M) * (v : ZMod M)) = dft (P.law L X) (v : ZMod L) := by
  rw [dft_law, dft_law]
  refine sum_congr rfl fun a _ => ?_
  have h₁ : -((X a : ZMod M) * ((C : ZMod M) * (v : ZMod M))) =
      (((-((X a : ℤ) * (C * (v : ℤ)))) : ℤ) : ZMod M) := by simp
  have h₂ : -((X a : ZMod L) * (v : ZMod L)) = (((-((X a : ℤ) * (v : ℤ))) : ℤ) : ZMod L) := by simp
  rw [h₁, h₂, stdAddChar_coe, stdAddChar_coe]
  have hC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hM : (M : ℂ) = C * (L : ℂ) := by exact_mod_cast h
  congr 2
  push_cast
  rw [hM]
  field_simp

/-- Replacing each schedule by the modulus of its own conditional transform
is valid before squaring. This leaves two independent draws of the schedule. -/
theorem dft_mix_bound {δ : α → Type*} (Q : ∀ a, GridLaw (δ a)) (F : Sigma δ → ℕ) (k : ZMod M) :
    ‖dft ((P.mix Q).law M F) k‖ ≤
      ∑ a ∈ P.outcomes, P.wt a * ‖dft ((Q a).law M (fun x => F ⟨a, x⟩)) k‖ := by
  rw [dft_mix]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg a ha)]

end
end GridLaw
end Erdos1110

end MajorArcsLaw

section FrontLaw

/-! Fourier criterion for equality of masses in one native class. -/

namespace Erdos1110.GridLaw
open ZMod

def KillsNonNative {α : Type*} (P : GridLaw α) (X : α → ℕ)
    (M A : ℕ) [NeZero M] : Prop :=
  ∀ k : ZMod M, ¬ M ∣ A * k.val → dft (P.law M X) k = 0

end Erdos1110.GridLaw

end FrontLaw
