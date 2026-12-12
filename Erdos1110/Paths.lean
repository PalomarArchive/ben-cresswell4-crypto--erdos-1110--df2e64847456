module

public import Erdos1110.Words
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section CentresShell

/-! Finite geometric summation of the deterministic estimates. -/

namespace Erdos1110
open Finset

/-- Summation by a nonnegative integral cost. The cap and the comparison
may both depend on the same fixed positive rate `t`. -/
theorem finite_cost_sum {ι : Type*} [Fintype ι] (n : ι → ℕ) (w u : ι → ℝ)
    {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t)
    (cap : ∀ N : ℕ, (∑ i with n i = N, w i) ≤ A * Real.exp (t * N))
    (pay : ∀ i, u i ≤ B * Real.exp (-(2 * t) * n i) * w i) :
    (∑ i, u i) ≤ B * A / (1 - Real.exp (-t)) := by
  let M := (∑ i, n i) + 1
  have hM (i : ι) (_ : i ∈ (univ : Finset ι)) : n i ∈ range M := by
    exact mem_range.mpr (Nat.lt_succ_of_le (single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _) (mem_univ i)))
  have he : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  calc
    _ = ∑ N ∈ range M, ∑ i with n i = N, u i := (sum_fiberwise_of_maps_to hM u).symm
    _ ≤ ∑ N ∈ range M, B * A * Real.exp (-t) ^ N := by
      refine sum_le_sum fun N _ => ?_
      calc
        _ ≤ ∑ i with n i = N, B * Real.exp (-(2 * t) * N) * w i := by
          refine sum_le_sum fun i hi => ?_
          simpa only [(mem_filter.mp hi).2] using pay i
        _ = B * Real.exp (-(2 * t) * N) * ∑ i with n i = N, w i := by rw [mul_sum]
        _ ≤ B * Real.exp (-(2 * t) * N) * (A * Real.exp (t * N)) :=
          mul_le_mul_of_nonneg_left (cap N) (by positivity)
        _ = _ := by
          rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_nat_mul]
          congr 2
          ring
    _ = B * A * ∑ N ∈ range M, Real.exp (-t) ^ N := by rw [mul_sum]
    _ ≤ _ := by
      rw [le_div_iff₀ he, mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- One shell accommodates both the occupied-slot count and the cost of
all but one longest run. -/
noncomputable def pressureRank (J : ℕ) (g : ℝ) : ℕ := J + ⌊g⌋₊ + 1

theorem pressureRank_bounds {J : ℕ} {g : ℝ} (hg : 0 ≤ g) :
    J ≤ pressureRank J g ∧
    (pressureRank J g : ℝ) ≤ J + g + 1 ∧
    (1 : ℝ) + J + g ≤ 2 * pressureRank J g := by
  unfold pressureRank
  have h₀ := Nat.floor_le hg
  have h₁ := Nat.lt_floor_add_one g
  push_cast
  exact ⟨by omega, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) J]⟩

/-- One pointwise comparison. Here `v` is the absolute original paired mask,
`w` is the deleted squared mask, and `ρ` is the deletion gain. -/
theorem pressureRank_pay {J : ℕ} {b g A D ρ σ μ t v w : ℝ}
    (hg : 0 ≤ g) (hb : b ≤ D * (1 + J)) (hw : 0 ≤ w)
    (hσ : 0 ≤ σ) (ht : 0 < t) (hμ : t ≤ μ) (hρ : 2 * σ * D + 2 * t ≤ ρ)
    (hv : v ^ 2 ≤ A * Real.exp (-ρ * J) * w) (hA : 0 ≤ A) :
    (v * Real.exp (-μ * g - -σ * b)) ^ 2 ≤
      A * Real.exp (2 * σ * D + 2 * t) * Real.exp (-(2 * t) * pressureRank J g) * w := by
  have hr := (pressureRank_bounds (J := J) hg).2.1
  have hcost : -ρ * J + 2 * (-μ * g - -σ * b) ≤
      2 * σ * D + 2 * t + -(2 * t) * pressureRank J g := by
    linarith [mul_le_mul_of_nonneg_left hb hσ, mul_le_mul_of_nonneg_right hμ hg,
      mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg J), mul_le_mul_of_nonneg_left hr ht.le]
  rw [mul_pow]
  calc
    _ ≤ (A * Real.exp (-ρ * J) * w) * Real.exp (-μ * g - -σ * b) ^ 2 :=
      mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ = A * Real.exp (-ρ * J + 2 * (-μ * g - -σ * b)) * w := by
      rw [Real.exp_add, two_mul, Real.exp_add]
      ring
    _ ≤ A * Real.exp (2 * σ * D + 2 * t + -(2 * t) * pressureRank J g) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) hA) hw
    _ = _ := by rw [Real.exp_add (2 * σ * D + 2 * t)]; ring

/-- Turn the subexponential deterministic cap into a uniform weighted
second moment. The cap is only needed for one fixed cost constant and one
fixed positive exponential rate. No joint splitting by two schedules occurs. -/
theorem deterministic_weighted_sum {ι : Type*} [Fintype ι] (J : ι → ℕ)
    (b g L v w : ι → ℝ) {A C D ρ σ μ t : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hσ : 0 ≤ σ) (ht : 0 < t) (hμ : t ≤ μ) (hρ : 2 * σ * D + 2 * t ≤ ρ)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, b i ≤ D * (1 + J i))
    (hL : ∀ i, L i ≤ D * (1 + J i + g i)) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, v i ^ 2 ≤ A * Real.exp (-ρ * J i) * w i)
    (cap : ∀ N : ℕ, (∑ i with J i ≤ N ∧ L i ≤ 2 * D * N, w i) ≤ C * Real.exp (t * N)) :
    (∑ i, (v i * Real.exp (-μ * g i - -σ * b i)) ^ 2) ≤
      A * Real.exp (2 * σ * D + 2 * t) * C / (1 - Real.exp (-t)) := by
  apply finite_cost_sum (fun i => pressureRank (J i) (g i)) w _ hC (by positivity) ht
  · intro N
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)) (cap N)
    intro i hi
    have hn := (mem_filter.mp hi).2
    obtain ⟨h₁, _, h₂⟩ := pressureRank_bounds (J := J i) (hg i)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← hn]
    exact ⟨h₁, (hL i).trans ((mul_le_mul_of_nonneg_left h₂ hD).trans_eq (by ring))⟩
  · intro i
    exact pressureRank_pay (hg i) (hb i) (hw i) hσ ht hμ hρ (hv i) hA

end Erdos1110

end CentresShell

section CentresMoment

/-!
# One-wing interpolation in place of the four-path decomposition

At each fixed residue, interpolate the two weighted root sums twice by
Cauchy–Schwarz. The exponent `(3*a-b)/4` is positive when `b < 3*a`.
The fourth moment of the resulting weighted sum is bounded uniformly.
CRT then gives a bound for the paired square at the same physical roots.
-/

namespace Erdos1110

open Finset
noncomputable section

/-- A single schedule at a single physical root. The weight includes the
probability of the schedule and the absolute conditional Fourier transform.
The two costs are the bad-state count and the log cost of all good runs
except one longest run. -/
structure PathScore where
  weight : ℝ
  bad : ℝ
  gaps : ℝ
  nonneg : 0 ≤ weight
  bad_nonneg : 0 ≤ bad
  gaps_nonneg : 0 ≤ gaps

namespace PathScore

variable {m B B₁ B₂ : ℕ} [NeZero m] [NeZero B] [NeZero B₁] [NeZero B₂]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Positive `a` rewards gaps. Positive `b` penalizes bad states. -/
def tilt (a b : ℝ) (x : PathScore) : ℝ :=
  x.weight * Real.exp (a * x.gaps - b * x.bad)

theorem tilt_nonneg (a b : ℝ) (x : PathScore) : 0 ≤ x.tilt a b :=
  mul_nonneg x.nonneg (Real.exp_pos _).le

@[simp] theorem tilt_zero (x : PathScore) : x.tilt 0 0 = x.weight := by simp [tilt]

theorem tilt_midpoint (x : PathScore) (a b c : ℝ) :
    (x.tilt ((a + b) / 2) c) ^ 2 = x.tilt a c * x.tilt b c := by
  unfold tilt
  rw [sq, mul_mul_mul_comm, mul_mul_mul_comm x.weight (Real.exp (a * x.gaps - c * x.bad)),
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- Interpolation takes place over all roots and schedules of one wing. -/
theorem sum_tilt_midpoint (f : ι → PathScore) (a b c : ℝ) :
    (∑ i, (f i).tilt ((a + b) / 2) c) ^ 2 ≤
      (∑ i, (f i).tilt a c) * ∑ i, (f i).tilt b c :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => (f i).tilt_nonneg _ _) (fun i _ => (f i).tilt_nonneg _ _)
    (fun i _ => ((f i).tilt_midpoint a b c).le)

/-- Absolute sum over schedules at one fixed root. -/
def root (p : ZMod m → ZMod B → ι → PathScore) (a c : ℝ) (j : ZMod m) (u : ZMod B) : ℝ :=
  ∑ i, (p j u i).tilt a c

omit [NeZero m] [NeZero B] in
theorem root_nonneg (p : ZMod m → ZMod B → ι → PathScore) (a c : ℝ) (j : ZMod m) (u : ZMod B) :
    0 ≤ root p a c j u := sum_nonneg fun _ _ => tilt_nonneg ..

/-- Absolute sum over the whole fibre. -/
def allRoots (p : ZMod m → ZMod B → ι → PathScore) (a c : ℝ) (j : ZMod m) : ℝ :=
  ∑ u, root p a c j u

omit [NeZero m] in
theorem allRoots_nonneg (p : ZMod m → ZMod B → ι → PathScore) (a c : ℝ) (j : ZMod m) :
    0 ≤ allRoots p a c j := sum_nonneg fun _ _ => root_nonneg ..

omit [NeZero m] in
theorem roots_midpoint (p : ZMod m → ZMod B → ι → PathScore) (a b c : ℝ) (j : ZMod m) :
    (allRoots p ((a + b) / 2) c j) ^ 2 ≤ allRoots p a c j * allRoots p b c j := by
  simpa only [Fintype.sum_prod_type, allRoots, root] using
    sum_tilt_midpoint (fun z : ZMod B × ι => p j z.1 z.2) a b c

/-- Two one-wing estimates: an upper bound on every weighted fibre and
an upper bound on the total mass with the opposite gap tilt. -/
structure OneWing (p : ZMod m → ZMod B → ι → PathScore) (a b c C : ℝ) : Prop where
  fibre : ∀ j, allRoots p a c j ≤ C
  total : (∑ j, allRoots p (-b) c j) ≤ C

theorem OneWing.fourth {p : ZMod m → ZMod B → ι → PathScore} {a b c C : ℝ}
    (h : OneWing p a b c C) :
    (∑ j, (allRoots p ((3 * a - b) / 4) c j) ^ 4) ≤ C ^ 4 := by
  have hC := (allRoots_nonneg p a c 0).trans (h.fibre 0)
  calc
    _ ≤ ∑ j, C ^ 3 * allRoots p (-b) c j := by
      refine sum_le_sum fun j _ => ?_
      have h₁ := roots_midpoint p a ((a + -b) / 2) c j
      have h₂ := roots_midpoint p a (-b) c j
      rw [show (3 * a - b) / 4 = (a + (a + -b) / 2) / 2 by ring]
      calc
        _ = ((allRoots p ((a + (a + -b) / 2) / 2) c j) ^ 2) ^ 2 := by ring
        _ ≤ (allRoots p a c j * allRoots p ((a + -b) / 2) c j) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h₁ _
        _ ≤ (allRoots p a c j) ^ 2 * (allRoots p a c j * allRoots p (-b) c j) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
        _ = (allRoots p a c j) ^ 3 * allRoots p (-b) c j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (allRoots_nonneg ..) (h.fibre j) _) (allRoots_nonneg ..)
    _ = C ^ 3 * ∑ j, allRoots p (-b) c j := by rw [mul_sum]
    _ ≤ C ^ 3 * C := mul_le_mul_of_nonneg_left h.total (by positivity)
    _ = _ := by ring

/-- Keep the physical root fixed while taking the two schedule averages. -/
def paired (p : ZMod m → ZMod B₁ → ι → PathScore) (q : ZMod m → ZMod B₂ → κ → PathScore)
    (a c : ℝ) (k : ZMod (B₁ * B₂ * m)) : ℝ :=
  root p a c (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.1 *
  root q a c (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.2

theorem paired_nonneg (p : ZMod m → ZMod B₁ → ι → PathScore)
    (q : ZMod m → ZMod B₂ → κ → PathScore) (a c : ℝ) (k : ZMod (B₁ * B₂ * m)) :
    0 ≤ paired p q a c k := mul_nonneg (root_nonneg ..) (root_nonneg ..)

/-- Cauchy–Schwarz on the common base grid after bounding the root sums.
There is no extra factor depending on the grid size. -/
theorem paired_fourth {p : ZMod m → ZMod B₁ → ι → PathScore}
    {q : ZMod m → ZMod B₂ → κ → PathScore} {a b c C : ℝ}
    (hcop : Nat.Coprime B₁ B₂) (hp : OneWing p a b c C) (hq : OneWing q a b c C) :
    (∑ k, (paired p q ((3 * a - b) / 4) c k) ^ 2) ≤ C ^ 4 := by
  let d := (3 * a - b) / 4
  unfold paired
  rw [sum_gridLabels (m := m) hcop (fun j u v => (root p d c j u * root q d c j v) ^ 2)]
  simp_rw [mul_pow, ← mul_sum, ← sum_mul]
  calc
    _ ≤ ∑ j, (allRoots p d c j) ^ 2 * (allRoots q d c j) ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      exact mul_le_mul (sum_sq_le_sq_sum_of_nonneg fun _ _ => root_nonneg ..)
        (sum_sq_le_sq_sum_of_nonneg fun _ _ => root_nonneg ..)
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity : 0 ≤ C ^ 4)
      have h := sum_mul_sq_le_sq_mul_sq univ (fun j => (allRoots p d c j) ^ 2)
        (fun j => (allRoots q d c j) ^ 2)
      simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by rfl] at h
      rw [sq (C ^ 4)]
      exact h.trans (mul_le_mul hp.fourth hq.fourth
        (sum_nonneg fun _ _ => by positivity) (by positivity))

end PathScore
end
end Erdos1110

end CentresMoment

section CentresTail

/-!
# Fourier tails from two weighted moments

Both moments concern one pair of schedules. An off-arc frequency forces high
cost in every contributing pair. The two exponential weights have opposite
signs, and the finite determinant inequality shows that one weight must
dominate. This avoids splitting the four paths into separate sectors.
-/

namespace Erdos1110.PathScore

open Finset
noncomputable section

variable {m B₁ B₂ : ℕ} [NeZero m] [NeZero B₁] [NeZero B₂]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {p : ZMod m → ZMod B₁ → ι → PathScore} {q : ZMod m → ZMod B₂ → κ → PathScore}

/-- The two wings have independent weights and additive costs. -/
def join (x y : PathScore) : PathScore where
  weight := x.weight * y.weight
  bad := x.bad + y.bad
  gaps := x.gaps + y.gaps
  nonneg := mul_nonneg x.nonneg y.nonneg
  bad_nonneg := add_nonneg x.bad_nonneg y.bad_nonneg
  gaps_nonneg := add_nonneg x.gaps_nonneg y.gaps_nonneg

theorem tilt_join (x y : PathScore) (a c : ℝ) :
    (join x y).tilt a c = x.tilt a c * y.tilt a c := by
  simp only [tilt, join]
  rw [mul_mul_mul_comm x.weight (Real.exp _) y.weight, ← Real.exp_add]
  congr 2
  ring

/-- A schedule pair seen at the two roots of the same grid frequency. -/
def atom (p : ZMod m → ZMod B₁ → ι → PathScore) (q : ZMod m → ZMod B₂ → κ → PathScore)
    (k : ZMod (B₁ * B₂ * m)) (s : ι × κ) : PathScore :=
  join (p (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.1 s.1)
    (q (gridLabels m B₁ B₂ k).1 (gridLabels m B₁ B₂ k).2.2 s.2)

theorem paired_eq_sum (p : ZMod m → ZMod B₁ → ι → PathScore)
    (q : ZMod m → ZMod B₂ → κ → PathScore) (a c : ℝ) (k : ZMod (B₁ * B₂ * m)) :
    paired p q a c k = ∑ s, (atom p q k s).tilt a c := by
  simp only [paired, root, atom, tilt_join, Fintype.sum_prod_type]
  rw [sum_mul]
  simp only [mul_sum]

/-- Either the positive gap tilt or the positive bad-state tilt pays for
the discarded pair. This is a two-variable linear inequality. -/
theorem weight_le_two_tilts (x : PathScore) {d c μ σ R : ℝ}
    (hd : 0 < d + c) (hs : 0 < σ + μ)
    (h : (σ + μ + d + c) * R ≤ (d * σ - c * μ) * (x.gaps + x.bad)) :
    Real.exp R * x.weight ≤ x.tilt d c + x.tilt (-μ) (-σ) := by
  have he : R ≤ d * x.gaps - c * x.bad ∨ R ≤ -μ * x.gaps - -σ * x.bad := by
    by_contra! hlt
    have h₁ := mul_lt_mul_of_pos_left hlt.1 hs
    have h₂ := mul_lt_mul_of_pos_left hlt.2 hd
    linarith
  rw [mul_comm]
  rcases he with h₁ | h₂
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) x.nonneg).trans
      (le_add_of_nonneg_right (x.tilt_nonneg _ _))
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) x.nonneg).trans
      (le_add_of_nonneg_left (x.tilt_nonneg _ _))

theorem paired_le_two_tilts {d c μ σ R : ℝ} {k : ZMod (B₁ * B₂ * m)}
    (hd : 0 < d + c) (hs : 0 < σ + μ)
    (h : ∀ s, (σ + μ + d + c) * R ≤
      (d * σ - c * μ) * ((atom p q k s).gaps + (atom p q k s).bad)) :
    Real.exp R * paired p q 0 0 k ≤ paired p q d c k + paired p q (-μ) (-σ) k := by
  simp only [paired_eq_sum, tilt_zero, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => weight_le_two_tilts _ hd hs (h i)

/-- The total squared modulus on any set of discarded frequencies.
The supplied second moment retains the original physical roots throughout. -/
theorem outside_square {d c μ σ R A E : ℝ}
    (S : Finset (ZMod (B₁ * B₂ * m)))
    (hd : 0 < d + c) (hs : 0 < σ + μ)
    (hcost : ∀ k ∈ S, ∀ s, (σ + μ + d + c) * R ≤
      (d * σ - c * μ) * ((atom p q k s).gaps + (atom p q k s).bad))
    (hA : (∑ k, paired p q d c k ^ 2) ≤ A)
    (hE : (∑ k, paired p q (-μ) (-σ) k ^ 2) ≤ E) :
    Real.exp R ^ 2 * (∑ k ∈ S, paired p q 0 0 k ^ 2) ≤ 2 * (A + E) := by
  calc
    _ = ∑ k ∈ S, Real.exp R ^ 2 * paired p q 0 0 k ^ 2 := by rw [mul_sum]
    _ ≤ ∑ k ∈ S, 2 * (paired p q d c k ^ 2 + paired p q (-μ) (-σ) k ^ 2) := by
      refine sum_le_sum fun k hk => ?_
      calc
        _ = (Real.exp R * paired p q 0 0 k) ^ 2 := (mul_pow ..).symm
        _ ≤ (paired p q d c k + paired p q (-μ) (-σ) k) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (paired_nonneg ..))
            (paired_le_two_tilts hd hs (hcost k hk)) _
        _ ≤ _ := by nlinarith [sq_nonneg (paired p q d c k - paired p q (-μ) (-σ) k)]
    _ ≤ ∑ k, 2 * (paired p q d c k ^ 2 + paired p q (-μ) (-σ) k ^ 2) :=
      sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hA hE) (by norm_num)

/-- A useful quantitative version with the fourth moment obtained directly
from the one-wing estimates. `E` is the deterministic moment bound. -/
theorem outside_le {a b c μ σ R C E e : ℝ}
    (S : Finset (ZMod (B₁ * B₂ * m)))
    (hcop : Nat.Coprime B₁ B₂) (hp : OneWing p a b c C) (hq : OneWing q a b c C)
    (hd : 0 < (3 * a - b) / 4 + c) (hs : 0 < σ + μ)
    (hcost : ∀ k ∈ S, ∀ s, (σ + μ + (3 * a - b) / 4 + c) * R ≤
      ((3 * a - b) / 4 * σ - c * μ) * ((atom p q k s).gaps + (atom p q k s).bad))
    (hE : (∑ k, paired p q (-μ) (-σ) k ^ 2) ≤ E)
    (he : 2 * (C ^ 4 + E) ≤ Real.exp R ^ 2 * e ^ 2) :
    (∑ k ∈ S, paired p q 0 0 k ^ 2) ≤ e ^ 2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.exp R ^ 2)
  exact (outside_square S hd hs hcost (paired_fourth hcop hp hq) hE).trans he

end
end Erdos1110.PathScore

end CentresTail

section CentresProfiles

/-!
# The deterministic estimate at a fixed pair of profiles

The cap is applied before mixing schedules. The square of the mixture
is controlled by the mean of squares at the very same pair of roots.
No independence of root labels between two copies is needed.
-/

namespace Erdos1110.PathScore
open Finset

variable {m B₁ B₂ : ℕ} [NeZero m] [NeZero B₁] [NeZero B₂]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {p : ZMod m → ZMod B₁ → ι → PathScore} {q : ZMod m → ZMod B₂ → κ → PathScore}

private theorem average_square_le (P f : ι → ℝ) (hP : ∀ i, 0 ≤ P i) (hm : ∑ i, P i = 1) :
    (∑ i, P i * f i) ^ 2 ≤ ∑ i, P i * (f i) ^ 2 := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => P i * f i) (f := P) (g := fun i => P i * (f i) ^ 2)
    (fun i _ => hP i) (fun i _ => mul_nonneg (hP i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  simpa only [hm, one_mul] using h

/-- Convexity of the square allows us to estimate any single fixed pair
of schedules uniformly before taking the mixture. -/
theorem paired_square_le {a c E : ℝ} (P : ι × κ → ℝ)
    (v : ι × κ → ZMod (B₁ * B₂ * m) → ℝ)
    (hP : ∀ s, 0 ≤ P s) (hm : ∑ s, P s = 1)
    (hv : ∀ s k, (atom p q k s).weight = P s * v s k)
    (h : ∀ s, (∑ k, (v s k *
        Real.exp (a * (atom p q k s).gaps - c * (atom p q k s).bad)) ^ 2) ≤ E) :
    (∑ k, paired p q a c k ^ 2) ≤ E := by
  let f (s : ι × κ) (k : ZMod (B₁ * B₂ * m)) :=
    v s k * Real.exp (a * (atom p q k s).gaps - c * (atom p q k s).bad)
  calc
    _ ≤ ∑ k, ∑ s, P s * (f s k) ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      rw [paired_eq_sum]
      simp only [tilt, hv, mul_assoc]
      exact average_square_le P (fun s => f s k) hP hm
    _ = ∑ s, P s * ∑ k, (f s k) ^ 2 := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ s, P s * E := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hP s)
    _ = E := by rw [← sum_mul, hm, one_mul]

/-- The profile input for a single finite grid. `raw` omits the schedule
probability. `deleted` is the once-deleted product of squared masks,
`slots` counts occupied slots, and `cost` excludes one longest slot gap. -/
structure ProfileBounds (p : ZMod m → ZMod B₁ → ι → PathScore)
    (q : ZMod m → ZMod B₂ → κ → PathScore) (A C D ρ t : ℝ) where
  prob : ι × κ → ℝ
  raw : ι × κ → ZMod (B₁ * B₂ * m) → ℝ
  deleted : ι × κ → ZMod (B₁ * B₂ * m) → ℝ
  slots : ι × κ → ZMod (B₁ * B₂ * m) → ℕ
  cost : ι × κ → ZMod (B₁ * B₂ * m) → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  mass : ∑ s, prob s = 1
  weight : ∀ s k, (atom p q k s).weight = prob s * raw s k
  del_nonneg : ∀ s k, 0 ≤ deleted s k
  bad_bound : ∀ s k, (atom p q k s).bad ≤ D * (1 + slots s k)
  cost_bound : ∀ s k, cost s k ≤ D * (1 + slots s k + (atom p q k s).gaps)
  saving : ∀ s k, raw s k ^ 2 ≤ A * Real.exp (-ρ * slots s k) * deleted s k
  cap : ∀ s (N : ℕ), (∑ k with slots s k ≤ N ∧ cost s k ≤ 2 * D * N,
    deleted s k) ≤ C * Real.exp (t * N)

theorem ProfileBounds.weighted {A C D ρ t σ μ : ℝ} (h : ProfileBounds p q A C D ρ t)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hσ : 0 ≤ σ) (ht : 0 < t) (hμ : t ≤ μ) (hρ : 2 * σ * D + 2 * t ≤ ρ) :
    (∑ k, paired p q (-μ) (-σ) k ^ 2) ≤
      A * Real.exp (2 * σ * D + 2 * t) * C / (1 - Real.exp (-t)) := by
  refine paired_square_le h.prob h.raw h.nonneg h.mass h.weight (fun s => ?_)
  exact deterministic_weighted_sum (h.slots s)
    (fun k => (atom p q k s).bad) (fun k => (atom p q k s).gaps)
    (h.cost s) (h.raw s) (h.deleted s) hA hC hD hσ ht hμ hρ
    (fun k => (atom p q k s).gaps_nonneg) (h.bad_bound s) (h.cost_bound s)
    (h.del_nonneg s) (h.saving s) (h.cap s)

end Erdos1110.PathScore

end CentresProfiles

section CentresPhysical

/-! From the physical root labels and a long good run to the finite
major-arc criterion. We use the product of the nonexceptional run costs,
which is the exponential of their total logarithmic cost. -/

namespace Erdos1110

open Finset

/-- An integer version of the run-cost bound, with no logarithms. -/
theorem sum_runs_lt_prod_succ {ι : Type*} (s : Finset ι) (l : ι → ℕ) :
    (∑ i ∈ s, l i) < ∏ i ∈ s, (l i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp : 1 ≤ ∏ i ∈ s, (l i + 1) := by omega
    have hmul := Nat.mul_le_mul_left (l a) hp
    rw [add_mul, one_mul]
    omega

/-- The exceptional run need not even be a longest run. A bound on all
the remaining lengths and bad states already controls both endpoint margins. -/
theorem good_central_interval {ι : Type*} {n L start len bad : ℕ}
    {good : ℕ → Prop} (s : Finset ι) (l : ι → ℕ)
    (hcount : n = bad + len + ∑ i ∈ s, l i)
    (hloc : start + len ≤ n)
    (hrun : ∀ j, start ≤ j → j < start + len → good j)
    (hcost : bad + (∏ i ∈ s, (l i + 1)) ≤ L) :
    ∀ j, L ≤ j → j ≤ n - L → good j := by
  have hsum := sum_runs_lt_prod_succ s l
  intro j hj hlast
  apply hrun j <;> omega

namespace GridWing

variable {w : GridWing} {j m k : ℕ}

/-- The label used in the finite grid, without any rounding convention. -/
noncomputable def rootPhase (m B k : ℕ) : ℝ :=
  ((k % m : ℕ) + (m : ℝ) * (k / m % B : ℕ)) / (m * (B : ℝ))

theorem rootPhase_lift (hm : 0 < m) {B : ℕ} (hB : 0 < B) :
    ∃ t : ℤ, (k : ℝ) = m * (B : ℝ) * (rootPhase m B k + t) := by
  refine ⟨(k / m / B : ℕ), ?_⟩
  have ht : k = k % m + m * (k / m % B) + m * B * (k / m / B) := by
    calc
      _ = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
      _ = k % m + m * (k / m % B + B * (k / m / B)) := by
        rw [Nat.mod_add_div (k / m) B]
      _ = _ := by ring
  unfold rootPhase
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (m : ℝ) * B ≠ 0), Int.cast_natCast]
  exact_mod_cast ht

/-- Translate the physical phase `A Rⱼ Q^(n-j) θ` to its grid-index form. -/
theorem isState_of_rootPhase {x : ℝ} (hm : 0 < m) (hj : j ≤ w.n)
    (hz : ∃ b : ℤ, x = (w.mult j : ℝ) * w.Q ^ (w.n - j) * rootPhase m w.B k - b) :
    w.IsState m k j x := by
  obtain ⟨b, hb⟩ := hz
  obtain ⟨t, ht⟩ := rootPhase_lift (k := k) hm (pow_pos w.posQ w.n)
  refine ⟨b + (w.mult j : ℤ) * w.Q ^ (w.n - j) * t, ?_⟩
  rw [hb, ht]
  unfold B
  push_cast
  have hp : (w.Q : ℝ) ^ w.n = (w.Q : ℝ) ^ j * w.Q ^ (w.n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hp]
  ring

/-- Consecutive phase representatives always have integral correction. -/
theorem integral_correction {x y : ℝ} (hm : 0 < m) (hj : j < w.n)
    (hx : w.IsState m k j x) (hy : w.IsState m k (j + 1) y) :
    ∃ r : ℤ, (w.P j : ℝ) * x - (w.Q : ℝ) * y = r := by
  obtain ⟨a, ha⟩ := (isState_iff hm).mp hx
  obtain ⟨b, hb⟩ := (isState_iff hm).mp hy
  refine ⟨w.Q * b - w.P j * a, ?_⟩
  have hQ := w.posQ
  rw [ha, hb]
  unfold mult
  rw [w.step j hj, pow_succ]
  push_cast
  field_simp
  ring

variable {U : ℕ} {τ : ℝ}

/-- Small consecutive states force an exact zero correction. -/
theorem zero_of_good {x y : ℝ} (hm : 0 < m) (hj : j < w.n)
    (hx : w.IsState m k j x) (hy : w.IsState m k (j + 1) y)
    (hsx : |x| ≤ τ) (hsy : |y| ≤ τ)
    (hU : w.P j ≤ U) (hτ : ((U : ℝ) + w.Q) * τ < 1) :
    (w.Q : ℝ) * y = (w.P j : ℝ) * x := by
  obtain ⟨r, hr⟩ := integral_correction hm hj hx hy
  have hr' : |(r : ℝ)| < 1 := by
    calc
      _ = |(w.P j : ℝ) * x - (w.Q : ℝ) * y| := by rw [hr]
      _ ≤ |(w.P j : ℝ) * x| + |(w.Q : ℝ) * y| := abs_sub _ _
      _ = (w.P j : ℝ) * |x| + (w.Q : ℝ) * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ w.P j),
          abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ w.Q)]
      _ ≤ (U : ℝ) * τ + (w.Q : ℝ) * τ :=
        add_le_add (mul_le_mul (by exact_mod_cast hU) hsx (abs_nonneg x) (by positivity))
          (mul_le_mul_of_nonneg_left hsy (by positivity))
      _ < 1 := by rw [← add_mul]; exact hτ
  have he : r = 0 := by
    by_contra hr0
    exact (not_le.mpr hr') (by exact_mod_cast Int.one_le_abs hr0)
  rw [he, Int.cast_zero] at hr
  exact (sub_eq_zero.mp hr).symm

/-- A fixed bound on column moduli controls every suffix of fixed length. -/
theorem R_growth (hU : ∀ i < w.n, w.P i ≤ U) {s : ℕ} (hs : j + s ≤ w.n) :
    w.R (j + s) ≤ U ^ s * w.R j := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hj : j + s < w.n := by omega
    rw [← Nat.add_assoc, w.step (j + s) hj, pow_succ', mul_assoc]
    exact Nat.mul_le_mul (hU _ hj) (ih hj.le)

theorem mult_le (hU : ∀ i < w.n, w.P i ≤ U) (hj : j ≤ w.n) :
    w.mult j ≤ w.A * U ^ j := by
  apply Nat.mul_le_mul_left
  simpa [w.initial] using R_growth (j := 0) (s := j) hU (by omega)

variable {L K S : ℕ} {z : ℕ → ℝ}

/-- The terminal scale bound loses at most a factor `U^L` on shortening
the word by `L` columns. -/
theorem scale_prefix (hU : ∀ i < w.n, w.P i ≤ U) (hL : L ≤ w.n)
    (hs : m * w.B ≤ S * w.R w.n) (hK : S * U ^ L ≤ K) :
    m * w.Q ^ (w.n - L) ≤ w.mult (w.n - L) * K := by
  have hr := R_growth (j := w.n - L) (s := L) hU (by omega)
  rw [Nat.sub_add_cancel hL] at hr
  calc
    _ ≤ m * w.Q ^ w.n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w.posQ (Nat.sub_le _ _))
    _ ≤ _ := hs
    _ ≤ S * (U ^ L * w.R (w.n - L)) := Nat.mul_le_mul_left _ hr
    _ = w.R (w.n - L) * (S * U ^ L) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ w.posA) hK

/-- The data of the finite good-run test on one wing. The parameters
`U, S, L, K` can be chosen independently of the ordering of the columns. -/
structure GoodRun (w : GridWing) (m k L K U S : ℕ) (τ : ℝ) (z : ℕ → ℝ) : Prop where
  width : 0 < L
  length : 2 * L ≤ w.n
  modulus : ∀ i < w.n, w.P i ≤ U
  scale : m * w.B ≤ S * w.R w.n
  radius : S * U ^ L ≤ K
  threshold : ((U : ℝ) + w.Q) * τ < 1
  small : τ ≤ 1
  phase : ∀ j ≤ w.n, ∃ b : ℤ,
    z j = (w.mult j : ℝ) * w.Q ^ (w.n - j) * rootPhase m w.B k - b
  good : ∀ j, L ≤ j → j ≤ w.n - L → |z j| ≤ τ

theorem GoodRun.retained (h : w.GoodRun m k L K U S τ z) (hm : 0 < m) :
    w.Retained m k L K z := by
  have hw := h.width
  have hl := h.length
  have hs (i : ℕ) (hi : i ≤ w.n) := isState_of_rootPhase hm hi (h.phase i hi)
  refine ⟨by omega, by omega, hs _ (by omega), hs _ (by omega), ?_,
    (h.good _ (by omega) le_rfl).trans h.small, scale_prefix h.modulus (by omega) h.scale h.radius⟩
  intro i hi hi'
  exact zero_of_good hm (by omega) (hs i (by omega)) (hs (i + 1) (by omega))
    (h.good i hi hi'.le) (h.good _ (by omega) hi') (h.modulus i (by omega)) h.threshold

end GridWing

/-- Schedule-uniform version of the retained-index theorem. The separation
threshold depends only on the menus, the common cut and the radius. -/
theorem goodRuns_mem_majorArcs {w₁ w₂ : GridWing} {m M L K U₁ U₂ S₁ S₂ : ℕ}
    [NeZero M] {k : ZMod M} {z₁ z₂ : ℕ → ℝ} {τ₁ τ₂ : ℝ}
    (hM : M = w₁.B * w₂.B * m)
    (h₁ : w₁.GoodRun m k.val L K U₁ S₁ τ₁ z₁) (h₂ : w₂.GoodRun m k.val L K U₂ S₂ τ₂ z₂)
    (hsep : 2 * K * (w₁.A * U₁ ^ L) * (w₂.A * U₂ ^ L) < m)
    (hcop : Nat.Coprime (w₁.R (w₁.n - L) * w₂.B) (w₂.R (w₂.n - L) * w₁.B)) :
    k ∈ majorArcs M (w₁.denom L * w₂.denom L) K := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hsep
  have hL₁ := h₁.length
  have hL₂ := h₂.length
  apply retained_mem_majorArcs hM (h₁.retained hm) (h₂.retained hm) _ hcop
  exact lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (GridWing.mult_le h₁.modulus (by omega)))
    (GridWing.mult_le h₂.modulus (by omega))) hsep

end Erdos1110

end CentresPhysical

section CentresLocal

/-! The geometry of the fixed major arcs for families of schedules. -/

namespace Erdos1110

open Finset
noncomputable section

/-- Fixed parameters of a menu whose row base is `q`. These quantities
do not vary with the grid size or with the ordering of the columns. -/
structure GridMenu (q : ℕ) where
  A : ℕ
  Q : ℕ
  U : ℕ
  S : ℕ
  τ : ℝ
  posA : 0 < A
  posQ : 0 < Q
  dvdQ : A ∣ Q
  row : ∃ w : ℕ, Q = q ^ w
  threshold : ((U : ℝ) + Q) * τ < 1
  small : τ ≤ 1

namespace GridMenu

variable {p q : ℕ}

/-- One menu's contribution to the fixed denominator. -/
def denom (M : GridMenu q) (L : ℕ) : ℕ := M.A * M.Q ^ L

theorem denom_pos (M : GridMenu q) (L : ℕ) : 0 < M.denom L :=
  Nat.mul_pos M.posA (pow_pos M.posQ _)

theorem denom_dvd (M : GridMenu q) (L : ℕ) : ∃ u : ℕ, M.denom L ∣ q ^ u := by
  obtain ⟨w, hw⟩ := M.row
  refine ⟨w * (L + 1), ?_⟩
  rw [pow_mul, ← hw, pow_succ']
  exact mul_dvd_mul M.dvdQ (dvd_refl _)

theorem denom_pair_dvd (M : GridMenu q) (N : GridMenu p) (L : ℕ) :
    ∃ r : ℕ, M.denom L * N.denom L ∣ (p * q) ^ r := by
  obtain ⟨u, hu⟩ := M.denom_dvd L
  obtain ⟨v, hv⟩ := N.denom_dvd L
  refine ⟨u + v, ?_⟩
  rw [mul_pow, Nat.mul_comm (M.denom L)]
  exact mul_dvd_mul (dvd_trans hv (pow_dvd_pow _ (by omega)))
    (dvd_trans hu (pow_dvd_pow _ (by omega)))

end GridMenu

namespace PathScore

variable {p q m B B₁ B₂ : ℕ}
variable {ι κ : Type*}

/-- A physical realization of one finite collection of scores. The integer
`k` is a lift of the full grid index. The witness uses the same labels
as the transform at that frequency. -/
structure Geometry (p : ℕ) (M : GridMenu q) (f : ZMod m → ZMod B → ι → PathScore) where
  wing : ι → GridWing
  z : ℕ → ι → ℕ → ℝ
  width : ∀ i, (wing i).B = B
  label : ∀ i, (wing i).A = M.A
  modulus : ∀ i, (wing i).Q = M.Q
  columns : ∀ i j, j < (wing i).n → ∃ h : ℕ, (wing i).P j = p ^ h
  upper : ∀ i j, j < (wing i).n → (wing i).P j ≤ M.U
  scale : ∀ i, m * B ≤ M.S * (wing i).R (wing i).n
  phase : ∀ k i j, j ≤ (wing i).n → ∃ b : ℤ, z k i j =
    ((wing i).mult j : ℝ) * M.Q ^ ((wing i).n - j) * GridWing.rootPhase m B k - b
  run : ∀ (k : ℕ) i, ∃ a l : ℕ, a + l ≤ (wing i).n ∧
    (∀ j, a ≤ j → j < a + l → |z k i j| ≤ M.τ) ∧
    ((wing i).n : ℝ) < l + (f k (k / m : ℕ) i).bad + Real.exp (f k (k / m : ℕ) i).gaps

namespace Geometry

variable {M : GridMenu q} {f : ZMod m → ZMod B → ι → PathScore}
variable (g : Geometry p M f)

theorem denom_eq (i : ι) (L : ℕ) : (g.wing i).denom L = M.denom L := by
  rw [GridWing.denom, g.label, g.modulus, GridMenu.denom]

include g in
theorem row_power (i : ι) : ∃ e : ℕ, B = q ^ e := by
  obtain ⟨u, hu⟩ := M.row
  refine ⟨u * (g.wing i).n, (g.width i).symm.trans ?_⟩
  rw [GridWing.B, g.modulus, hu, pow_mul]

theorem col_power (i : ι) {j : ℕ} (hj : j ≤ (g.wing i).n) :
    ∃ e : ℕ, (g.wing i).R j = p ^ e := by
  induction j with
  | zero => exact ⟨0, by rw [(g.wing i).initial, pow_zero]⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := g.columns i j hj
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hj)
    exact ⟨u + v, by rw [(g.wing i).step j hj, hu, hv, pow_add]⟩

include g in
theorem denom_dvd (i : ι) {L : ℕ} (hL : L < (g.wing i).n) : M.denom L ∣ B := by
  have h := (g.wing i).denom_dvd hL
  rw [g.denom_eq, g.width] at h
  exact h

theorem goodRun {L K k : ℕ} {H : ℝ} {i : ι} (hL : 0 < L)
    (hn : 2 * L ≤ (g.wing i).n) (hH : H + Real.exp H ≤ L) (hK : M.S * M.U ^ L ≤ K)
    (hx : (f k (k / m : ℕ) i).gaps + (f k (k / m : ℕ) i).bad ≤ H) :
    (g.wing i).GoodRun m k L K M.U M.S M.τ (g.z k i) := by
  refine ⟨hL, hn, g.upper i, ?_, hK, ?_, M.small, ?_, ?_⟩
  · rw [g.width]; exact g.scale i
  · rw [g.modulus]; exact M.threshold
  · rw [g.width, g.modulus]; exact g.phase k i
  · obtain ⟨a, l, ha, hgood, hmargin⟩ := g.run k i
    let x := f (k : ZMod m) ((k / m : ℕ) : ZMod B) i
    have hg : x.gaps ≤ H := le_trans (le_add_of_nonneg_right x.bad_nonneg) hx
    have hb : x.bad ≤ H := le_trans (le_add_of_nonneg_left x.gaps_nonneg) hx
    have hlen : (g.wing i).n < l + L := by
      change ((g.wing i).n : ℝ) < l + x.bad + Real.exp x.gaps at hmargin
      have h : ((g.wing i).n : ℝ) < l + (L : ℝ) := by
        linarith [Real.exp_le_exp.mpr hg]
      exact_mod_cast h
    intro j hj hj'
    apply hgood j <;> omega

end Geometry

variable [NeZero m] [NeZero B₁] [NeZero B₂]
variable {M : GridMenu q} {N : GridMenu p}
variable {f : ZMod m → ZMod B₁ → ι → PathScore} {g : ZMod m → ZMod B₂ → κ → PathScore}

/-- A single pair of contributing schedules at an off-arc index must
have large combined cost. No assumption is made on a second copy. -/
theorem outside_cost (hpq : Nat.Coprime p q)
    (X : Geometry p M f) (Y : Geometry q N g)
    {L K : ℕ} {H : ℝ} (hL : 0 < L)
    (hx : ∀ i, 2 * L ≤ (X.wing i).n) (hy : ∀ i, 2 * L ≤ (Y.wing i).n)
    (hH : H + Real.exp H ≤ L) (hK₁ : M.S * M.U ^ L ≤ K) (hK₂ : N.S * N.U ^ L ≤ K)
    (hsep : 2 * K * (M.A * M.U ^ L) * (N.A * N.U ^ L) < m)
    {k : ZMod (B₁ * B₂ * m)} (hk : k ∉ majorArcs _ (M.denom L * N.denom L) K)
    (s : ι × κ) : H < (atom f g k s).gaps + (atom f g k s).bad := by
  by_contra! h
  let x := f (k.val : ZMod m) ((k.val / m : ℕ) : ZMod B₁) s.1
  let y := g (k.val : ZMod m) ((k.val / m : ℕ) : ZMod B₂) s.2
  change x.gaps + y.gaps + (x.bad + y.bad) ≤ H at h
  have h₁ : x.gaps + x.bad ≤ H := by linarith [y.gaps_nonneg, y.bad_nonneg]
  have h₂ : y.gaps + y.bad ≤ H := by linarith [x.gaps_nonneg, x.bad_nonneg]
  have hX := X.goodRun (k := k.val) hL (hx s.1) hH hK₁ h₁
  have hY := Y.goodRun (k := k.val) hL (hy s.2) hH hK₂ h₂
  have hM : B₁ * B₂ * m = (X.wing s.1).B * (Y.wing s.2).B * m := by
    rw [X.width, Y.width]
  apply hk
  rw [← X.denom_eq s.1, ← Y.denom_eq s.2]
  refine goodRuns_mem_majorArcs hM hX hY ?_ ?_
  · rw [X.label, Y.label]
    exact hsep
  · obtain ⟨u, hu⟩ := X.col_power s.1 (Nat.sub_le (X.wing s.1).n L)
    obtain ⟨v, hv⟩ := Y.col_power s.2 (Nat.sub_le (Y.wing s.2).n L)
    obtain ⟨a, ha⟩ := X.row_power s.1
    obtain ⟨b, hb⟩ := Y.row_power s.2
    have hA := (X.width s.1).trans ha
    have hB := (Y.width s.2).trans hb
    rw [hu, hv, hA, hB]
    exact coprime_cross_powers hpq u b v a

end PathScore
end
end Erdos1110

/-!
# A uniform Fourier tail for physical schedules

Choose two tilt parameters before the deterministic cap. Then one radius
and one denominator work for every sufficiently long profile and every
sufficiently fine grid, with no dependence on the ordering of the columns.
-/

namespace Erdos1110.PathScore

open Finset
noncomputable section

/-- Any positive deletion gain suffices. The deterministic estimate will be
used at a single small positive rate `t`. -/
theorem exists_tilt_rates {d c D ρ : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hD : 0 ≤ D) (hρ : 0 < ρ) :
    ∃ σ t : ℝ, 0 < σ ∧ 0 < t ∧ 2 * σ * D + 2 * t ≤ ρ ∧ 0 < d * σ - c * t := by
  let σ := ρ / (4 * (D + 1))
  have hs : 0 < σ := by unfold σ; positivity
  have hse : σ * (4 * (D + 1)) = ρ := div_mul_cancel₀ _ (by positivity)
  let t := min (ρ / 4) (d * σ / (2 * (c + 1)))
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ ρ / 4 := min_le_left _ _
  have ht₂ : t * (2 * (c + 1)) ≤ d * σ :=
    (le_div_iff₀ (by positivity : 0 < 2 * (c + 1))).mp (min_le_right _ _)
  exact ⟨σ, t, hs, ht, by linarith, by linarith [mul_pos hd hs]⟩

/-- Parameters common to all sufficiently large grids. `C` bounds the
two one-wing sums. `E` is the prefactor in the deterministic deleted cap
at rate `t`. -/
structure Rates where
  a : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  A : ℝ
  E : ℝ
  D : ℝ
  ρ : ℝ
  σ : ℝ
  t : ℝ
  nonnegA : 0 ≤ A
  nonnegE : 0 ≤ E
  nonnegD : 0 ≤ D
  gain : 0 < (3 * a - b) / 4 + c
  posσ : 0 < σ
  post : 0 < t
  pays : 2 * σ * D + 2 * t ≤ ρ
  transverse : 0 < (3 * a - b) / 4 * σ - c * t

def Rates.pairBound (r : Rates) : ℝ :=
  r.A * Real.exp (2 * r.σ * r.D + 2 * r.t) * r.E / (1 - Real.exp (-r.t))

variable {p q : ℕ} {M : GridMenu q} {N : GridMenu p}

/-- Parameters chosen at a prescribed tolerance `e`, before the grid.
`L` is the cut length, `K` the arc radius, `H` the total cost threshold,
and `R` the corresponding logarithmic weight. -/
structure Cut (M : GridMenu q) (N : GridMenu p) (r : Rates) (e : ℝ) where
  L : ℕ
  K : ℕ
  H : ℝ
  R : ℝ
  pos : 0 < L
  large : H + Real.exp H ≤ L
  left : M.S * M.U ^ L ≤ K
  right : N.S * N.U ^ L ≤ K
  cost : (r.σ + r.t + (3 * r.a - r.b) / 4 + r.c) * R ≤
    ((3 * r.a - r.b) / 4 * r.σ - r.c * r.t) * H
  tol : 2 * (r.C ^ 4 + r.pairBound) ≤ Real.exp R ^ 2 * e ^ 2

theorem cut_exists (M : GridMenu q) (N : GridMenu p) (r : Rates) {e : ℝ} (he : 0 < e) :
    Nonempty (Cut M N r e) := by
  let R := max 0 (2 * (r.C ^ 4 + r.pairBound) / e ^ 2)
  have hR : 0 ≤ R := le_max_left _ _
  have ht : 2 * (r.C ^ 4 + r.pairBound) ≤ Real.exp R ^ 2 * e ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < e ^ 2)).mp
    refine (le_max_right (0 : ℝ) _).trans ?_
    have h := Real.add_one_le_exp R
    have h₁ : 1 ≤ Real.exp R := by linarith
    exact (show R ≤ Real.exp R by linarith).trans (by nlinarith)
  let H := (r.σ + r.t + (3 * r.a - r.b) / 4 + r.c) * R /
    ((3 * r.a - r.b) / 4 * r.σ - r.c * r.t)
  obtain ⟨L, hL⟩ := exists_nat_gt (max 0 (H + Real.exp H))
  have h₀ : 0 < L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hL)
  refine ⟨⟨L, max (M.S * M.U ^ L) (N.S * N.U ^ L), H, R, h₀,
    (le_max_right _ _).trans hL.le, le_max_left _ _, le_max_right _ _, ?_, ht⟩⟩
  exact (mul_div_cancel₀ _ r.transverse.ne').symm.le

namespace Cut

variable {r : Rates} {e : ℝ}

def denom (c : Cut M N r e) : ℕ := M.denom c.L * N.denom c.L

def mesh (c : Cut M N r e) : ℕ :=
  2 * c.K * (M.A * M.U ^ c.L) * (N.A * N.U ^ c.L)

theorem native (c : Cut M N r e) :
    0 < c.denom ∧ ∃ n : ℕ, c.denom ∣ (p * q) ^ n :=
  ⟨Nat.mul_pos (M.denom_pos _) (N.denom_pos _), M.denom_pair_dvd N _⟩

variable {m B₁ B₂ : ℕ} [NeZero m] [NeZero B₁] [NeZero B₂]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {f : ZMod m → ZMod B₁ → ι → PathScore} {g : ZMod m → ZMod B₂ → κ → PathScore}

/-- This bound and the divisibility assertion use the same fixed `c` at
every grid. The only growing lower bounds are on the two lengths and `m`. -/
theorem major (c : Cut M N r e) (hpq : Nat.Coprime p q)
    (X : Geometry p M f) (Y : Geometry q N g)
    (hx : ∀ i, 2 * c.L ≤ (X.wing i).n) (hy : ∀ i, 2 * c.L ≤ (Y.wing i).n)
    (hm : c.mesh < m)
    (hf : OneWing f r.a r.b r.c r.C) (hg : OneWing g r.a r.b r.c r.C)
    (h : ProfileBounds f g r.A r.E r.D r.ρ r.t) :
    c.denom ∣ B₁ * B₂ * m ∧
    (∑ k ∈ (majorArcs (B₁ * B₂ * m) c.denom c.K)ᶜ, paired f g 0 0 k ^ 2) ≤ e ^ 2 := by
  have hne : (univ : Finset (ι × κ)).Nonempty := by
    by_contra hem
    have hmass := h.mass
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hmass
    exact zero_ne_one hmass
  obtain ⟨s, _⟩ := hne
  have hpos := c.pos
  have h₁ := hx s.1
  have h₂ := hy s.2
  constructor
  · exact dvd_mul_of_dvd_left
      (mul_dvd_mul (X.denom_dvd s.1 (L := c.L) (by omega))
        (Y.denom_dvd s.2 (L := c.L) (by omega))) m
  · obtain ⟨u, hu⟩ := X.row_power s.1
    obtain ⟨v, hv⟩ := Y.row_power s.2
    have hcop : Nat.Coprime B₁ B₂ := by rw [hu, hv]; exact hpq.symm.pow u v
    have hE := h.weighted r.nonnegA r.nonnegE r.nonnegD r.posσ.le r.post le_rfl r.pays
    refine outside_le _ hcop hf hg r.gain (add_pos r.posσ r.post) ?_ hE c.tol
    intro k hk s'
    have hhigh := outside_cost hpq X Y c.pos hx hy c.large c.left c.right hm
      (k := k) (mem_compl.mp hk) s'
    exact c.cost.trans (mul_le_mul_of_nonneg_left hhigh.le r.transverse.le)

end Cut

end
end Erdos1110.PathScore

end CentresLocal

section InverseLayout

/-! Ordered lengths of the good runs of a path. -/

namespace Erdos1110.Inverse

open Finset
noncomputable section

/-- There is one more good run than the number of bad states. Lengths can
be zero. One run, usually a longest, is omitted from the gap charge. -/
structure RunLayout (n : ℕ) where
  count : ℕ
  len : ℕ → ℕ
  omitIdx : ℕ
  omit_le : omitIdx ≤ count
  total : count + ∑ i ∈ range (count+1), len i = n

namespace RunLayout

variable {n b : ℕ} (u v : RunLayout n)

/-- End of the i-th run, with the terminal endpoint at i = count. -/
def pos (i : ℕ) := i + ∑ j ∈ range (i+1), u.len j

def short (i : ℕ) : ℕ := if i = u.omitIdx then 0 else u.len i

def gaps : ℝ := ∑ i ∈ range (u.count+1), Real.log (1 + (u.short i : ℝ))

/-- All interpreted lengths lie in the range of the physical time grid. -/
theorem len_le (i : ℕ) (hi : i ≤ u.count) : u.len i ≤ n := by
  have h := single_le_sum (f := u.len) (fun _ _ => Nat.zero_le _)
    (show i ∈ range (u.count+1) from mem_range.mpr (Nat.lt_succ_of_le hi))
  have := u.total
  omega

theorem short_le (i : ℕ) (hi : i ≤ u.count) : u.short i ≤ n := by
  unfold short
  split
  · exact Nat.zero_le n
  · exact u.len_le i hi

theorem count_le : u.count ≤ n := by have := u.total; omega

theorem last : u.pos u.count = n := u.total

theorem pos_strictMono : StrictMono u.pos := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold pos
  rw [sum_range_succ _ (i+1)]
  omega

theorem gaps_nonneg : 0 ≤ u.gaps := by
  exact sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem total_short : u.count + (∑ i ∈ range (u.count+1), u.short i) +
    u.len u.omitIdx = n := by
  have hmem : u.omitIdx ∈ range (u.count+1) := mem_range.mpr (Nat.lt_succ_of_le u.omit_le)
  have h : (∑ i ∈ range (u.count+1), u.short i) + u.len u.omitIdx =
      ∑ i ∈ range (u.count+1), u.len i := by
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ u.len hmem]
    simp only [short, ite_true, add_zero]
    exact congrArg (· + u.len u.omitIdx)
      (sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1)
  rw [add_assoc, h, u.total]

theorem len_eq (hc : u.count = v.count) (hr : u.omitIdx = v.omitIdx)
    (hh : ∀ j ≤ u.count, u.short j = v.short j) (i : ℕ) (hi : i ≤ u.count) :
    u.len i = v.len i := by
  by_cases he : i = u.omitIdx
  · subst i
    have heq : (∑ j ∈ range (u.count+1), u.short j) =
        ∑ j ∈ range (v.count+1), v.short j := by
      rw [← hc]
      exact sum_congr rfl fun i hi => hh i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hu := u.total_short
    rw [heq, hc] at hu
    have hv := v.total_short
    rw [← hr] at hv
    exact Nat.add_left_cancel (hu.trans hv.symm)
  · have he' : i ≠ v.omitIdx := hr ▸ he
    simpa only [short, ite_eq_right he, ite_eq_right he'] using hh i hi

theorem pos_eq (hc : u.count = v.count) (hr : u.omitIdx = v.omitIdx)
    (hh : ∀ j ≤ u.count, u.short j = v.short j) (i : ℕ) (hi : i ≤ u.count) :
    u.pos i = v.pos i := by
  unfold pos
  congr 1
  apply sum_congr rfl
  intro j hj
  exact u.len_eq v hc hr hh j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hi)

end RunLayout
end
end Erdos1110.Inverse

end InverseLayout

section CentresBad

/-!
# Bad states charged by telescoping

A zero correction gives `|zⱼ| ≤ Q (|zⱼ₊₁| - |zⱼ|)` because the column
modulus is at least `Q+1`. At a jump adding `Q+1` suffices. Summing
immediately controls every bad state, including those at the ends.
-/

namespace Erdos1110
open Finset

variable {n Q J C : ℕ} {z : ℕ → ℝ} {P : ℕ → ℕ}

/-- Telescoping controls the sum of the magnitudes of *all* states. -/
theorem state_sum_le_jumps (S : Finset ℕ) (hP : ∀ j < n, Q < P j)
    (hz : ∀ j ≤ n, |z j| ≤ 1)
    (hstep : ∀ j < n, j ∉ S → (Q : ℝ) * z (j + 1) = (P j : ℝ) * z j) :
    (∑ j ∈ range n, |z j|) ≤ Q + ((Q : ℝ) + 1) * S.card := by
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h (j : ℕ) (hj : j < n) : |z j| ≤
      (Q : ℝ) * (|z (j + 1)| - |z j|) + if j ∈ S then (Q : ℝ) + 1 else 0 := by
    by_cases hs : j ∈ S
    · rw [ite_eq_left hs]
      have h₁ := hz j hj.le
      have h₂ := mul_le_mul_of_nonneg_left h₁ hq
      linarith only [h₁, h₂, mul_nonneg hq (abs_nonneg (z (j + 1)))]
    · rw [ite_eq_right hs, add_zero]
      have he := congrArg abs (hstep j hj hs)
      rw [abs_mul, abs_mul, abs_of_nonneg hq,
        abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ P j)] at he
      have hp : (Q : ℝ) + 1 ≤ P j := by exact_mod_cast hP j hj
      linarith only [he, mul_le_mul_of_nonneg_right hp (abs_nonneg (z j))]
  have hsum := sum_le_sum (s := range n) (fun j hj => h j (mem_range.mp hj))
  rw [sum_add_distrib, ← mul_sum, sum_range_sub (fun j => |z j|),
    ← sum_filter, sum_const, nsmul_eq_mul] at hsum
  have hcount : ((range n).filter (· ∈ S)).card ≤ S.card :=
    card_le_card (fun i hi => (mem_filter.mp hi).2)
  apply hsum.trans
  apply add_le_add
  · exact mul_le_of_le_one_right hq ((sub_le_self _ (abs_nonneg _)).trans (hz n le_rfl))
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)

/-- J occupied slots, each containing at most C transitions. -/
theorem jumps_le_slots (S : Finset ℕ) (x slot : ℕ → ℕ)
    (hc : ∀ j ∈ S, ∃ r < J, slot j = x r)
    (hm : ∀ r < J, (S.filter fun j => slot j = x r).card ≤ C) :
    S.card ≤ J * C := by
  have h : S ⊆ (range J).biUnion (fun r => S.filter fun j => slot j = x r) := by
    intro j hj
    obtain ⟨r, hr, he⟩ := hc j hj
    exact mem_biUnion.mpr ⟨r, mem_range.mpr hr, mem_filter.mpr ⟨hj, he⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun r hr => hm r (mem_range.mp hr)).trans_eq (by simp)

namespace Inverse.RunLayout

variable (u : RunLayout n) {τ : ℝ}

/-- The omitted good run covers every state except the two short margins. -/
theorem margin :
    (n : ℝ) < (u.len u.omitIdx : ℝ) + u.count + Real.exp u.gaps := by
  have he : Real.exp u.gaps =
      ((∏ i ∈ range (u.count + 1), (u.short i + 1) : ℕ) : ℝ) := by
    rw [gaps, Real.exp_sum, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.exp_log (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  rw [he]
  have h := sum_runs_lt_prod_succ (range (u.count + 1)) u.short
  have hc := u.total_short
  exact_mod_cast (show n < u.len u.omitIdx + u.count +
    ∏ i ∈ range (u.count + 1), (u.short i + 1) by omega)

/-- A lower bound at the bad positions is enough. -/
theorem count_mul_le (hb : ∀ j < u.count, τ ≤ |z (u.pos j)|) :
    (u.count : ℝ) * τ ≤ ∑ j ∈ range n, |z j| := by
  calc
    _ = ∑ _ ∈ range u.count, τ := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range u.count, |z (u.pos j)| := sum_le_sum fun _ hj => hb _ (mem_range.mp hj)
    _ = ∑ j ∈ (range u.count).image u.pos, |z j| := by
      rw [sum_image u.pos_strictMono.injective.injOn]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => abs_nonneg _)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr ((u.pos_strictMono (mem_range.mp hi)).trans_eq u.last)

/-- The precise bad-state comparison needed for the deterministic tilt.
The coefficient is fixed once the menu, the slot convention and the
small-state threshold have been fixed. -/
theorem count_le_slots (S : Finset ℕ) (hP : ∀ j < n, Q < P j)
    (hz : ∀ j ≤ n, |z j| ≤ 1)
    (hstep : ∀ j < n, j ∉ S → (Q : ℝ) * z (j + 1) = (P j : ℝ) * z j)
    (hb : ∀ j < u.count, τ ≤ |z (u.pos j)|)
    (hτ : 0 < τ) (hS : S.card ≤ J * C) :
    (u.count : ℝ) ≤ (((Q : ℝ) + 1) * (C + 1) / τ) * (1 + J) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  apply (u.count_mul_le hb).trans
  apply (state_sum_le_jumps S hP hz hstep).trans
  have hj : (S.card : ℝ) ≤ J * (C : ℝ) := by exact_mod_cast hS
  have hx := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ Q + 1)
  have hy : (0 : ℝ) ≤ ((Q : ℝ) + 1) * (C + (J : ℝ)) := by positivity
  linarith only [hx, hy]

end Inverse.RunLayout

end Erdos1110

end CentresBad

section InverseGrid

/-!
Finite inverse images of a complete correction word. The grid variable
is j/m and its physical root is (j/m + u)/B. A fixed word determines
the point up to a tag of size (A+1)(2S+1)A, where m B ≤ S R_n.
There is only one factor A for all the inverse transitions together.
-/

namespace Erdos1110.Inverse

open Finset
noncomputable section

/-- The phase congruences and the correction recurrence along a grid path. -/
structure GridPath (w : GridWing) (m B : ℕ) (x : ZMod m × ZMod B) where
  z : ℕ → ℝ
  corr : ℕ → ℤ
  small : ∀ i ≤ w.n, |z i| < 1
  phase : ∀ i ≤ w.n, w.IsState m (x.1.val + m * x.2.val) i (z i)
  step : ∀ i < w.n, (w.P i : ℝ) * z i - (w.Q : ℝ) * z (i + 1) = corr i

variable {w : GridWing} {m B S : ℕ} [NeZero m] [NeZero B]
variable {x y : ZMod m × ZMod B}

namespace GridPath

/-- Every bounded phase sequence on the physical grid gives an integer code. -/
def ofStates (w : GridWing) (x : ZMod m × ZMod B) (z : ℕ → ℝ)
    (hs : ∀ i ≤ w.n, |z i| < 1)
    (hp : ∀ i ≤ w.n, w.IsState m (x.1.val + m * x.2.val) i (z i)) :
    GridPath w m B x := by
  have hc (i : ℕ) (hi : i < w.n) :=
    GridWing.integral_correction (NeZero.pos m) hi (hp i hi.le) (hp (i+1) hi)
  exact ⟨z, fun i => if hi : i < w.n then (hc i hi).choose else 0,
    hs, hp, fun i hi => by simpa only [dite_eq_left hi] using (hc i hi).choose_spec⟩

variable (p : GridPath w m B x) (q : GridPath w m B y)

omit [NeZero B] in
theorem wrap_exists :
    ∃ r : Fin (w.A + 1), (w.A : ℝ) * x.1.val = m * (p.z 0 + (r.val : ℝ)) := by
  obtain ⟨b,hb⟩ := p.phase 0 (Nat.zero_le _)
  let r : ℤ := b - w.A * x.2.val
  simp only [GridWing.mult, w.initial, mul_one, Nat.cast_add, Nat.cast_mul, pow_zero] at hb
  have hr : (w.A : ℝ) * x.1.val = m * (p.z 0 + r) := by
    unfold r
    push_cast
    linarith only [hb]
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hz := abs_lt.mp (p.small 0 (Nat.zero_le _))
  have hr₀ : 0 ≤ r := by
    have h : (-1 : ℝ) < (r : ℝ) := by
      apply lt_of_mul_lt_mul_left _ hm.le
      have h₀ : 0 ≤ (w.A : ℝ) * x.1.val := by positivity
      linarith only [hr, h₀, mul_lt_mul_of_pos_left hz.2 hm]
    have : (-1 : ℤ) < r := by exact_mod_cast h
    omega
  have hr₁ : r < (w.A : ℤ) + 1 := by
    have h : (r : ℝ) < w.A + 1 := by
      apply lt_of_mul_lt_mul_left _ hm.le
      have hx : (x.1.val : ℝ) ≤ m := by exact_mod_cast x.1.val_lt.le
      linarith only [hr, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg w.A),
        mul_lt_mul_of_pos_left hz.1 hm]
    exact_mod_cast h
  refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  change (w.A : ℝ) * x.1.val = m * (p.z 0 + (r.toNat : ℝ))
  rw [← Int.cast_natCast r.toNat, Int.toNat_of_nonneg hr₀, hr]

omit [NeZero m] [NeZero B] in
theorem propagate (hword : ∀ i < w.n, p.corr i = q.corr i)
    (j : ℕ) (hj : j ≤ w.n) :
    (w.R j : ℝ) * (p.z 0 - q.z 0) = (w.Q : ℝ)^j * (p.z j - q.z j) := by
  induction j with
  | zero => simp [w.initial]
  | succ j ih =>
    have h : (w.P j : ℝ) * (p.z j - q.z j) = (w.Q : ℝ) * (p.z (j+1) - q.z (j+1)) := by
      have hp := p.step j hj
      rw [hword j hj] at hp
      linarith only [hp, q.step j hj]
    rw [w.step j hj, Nat.cast_mul, mul_assoc, ih (by omega), pow_succ]
    rw [mul_left_comm, h, mul_assoc]

/- A word and its initial wrap restrict the grid input to a bounded interval. -/
omit [NeZero B] in
theorem grid_close (hB : B = w.B) (hscale : m * B ≤ S * w.R w.n)
    (hword : ∀ i < w.n, p.corr i = q.corr i)
    (hr : p.wrap_exists.choose = q.wrap_exists.choose) :
    |(x.1.val : ℝ) - y.1.val| ≤ 2 * S := by
  have hx := p.wrap_exists.choose_spec
  have hy := q.wrap_exists.choose_spec
  rw [hr] at hx
  have h : (w.A : ℝ) * (x.1.val - (y.1.val : ℝ)) = m * (p.z 0 - q.z 0) := by
    linarith only [hx, hy]
  have ht := p.propagate q hword w.n le_rfl
  have hmul : (w.R w.n : ℝ) * (w.A : ℝ) * (x.1.val - (y.1.val : ℝ)) =
      (m : ℝ) * B * (p.z w.n - q.z w.n) := by
    have hQ : (w.Q : ℝ)^w.n = B := by rw [hB, GridWing.B, Nat.cast_pow]
    rw [mul_assoc, h, mul_left_comm, ht, hQ, mul_assoc]
  have hpos : (0 : ℝ) < w.R w.n * (w.A : ℝ) := by
    exact_mod_cast Nat.mul_pos (w.posR w.n le_rfl) w.posA
  have hbound : (m : ℝ) * B ≤ (w.R w.n : ℝ) * w.A * S := by
    have h₁ := Nat.mul_le_mul_left S (Nat.le_mul_of_pos_right (w.R w.n) w.posA)
    exact_mod_cast hscale.trans (h₁.trans_eq (Nat.mul_comm S _))
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = |(w.R w.n : ℝ) * w.A * (x.1.val - (y.1.val : ℝ))| := by rw [abs_mul, abs_of_pos hpos]
    _ = (m : ℝ) * B * |p.z w.n - q.z w.n| := by
      rw [hmul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m * (B : ℝ))]
    _ ≤ (w.R w.n : ℝ) * w.A * S * 2 := by
      have hd : |p.z w.n - q.z w.n| ≤ 2 := (abs_sub _ _).trans
        (by linarith only [p.small w.n le_rfl, q.small w.n le_rfl])
      exact mul_le_mul hbound hd (abs_nonneg _) (by positivity)
    _ = _ := by ring

/- At one grid point, equal terminal states force equality of the
normalised root labels. The unreduced physical labels can differ. -/
omit [NeZero B] in
theorem root_mod (hB : B = w.B) (hcop : Nat.Coprime (w.R w.n) B)
    (hx : x.1 = y.1) (hz : p.z w.n = q.z w.n) :
    w.A * x.2.val % B = w.A * y.2.val % B := by
  obtain ⟨a,ha⟩ := p.phase w.n le_rfl
  obtain ⟨b,hb⟩ := q.phase w.n le_rfl
  rw [hx, hz] at ha
  have hQ : (w.Q : ℝ) ^ w.n = B := by rw [hB, GridWing.B, Nat.cast_pow]
  simp only [GridWing.mult, Nat.cast_mul, Nat.cast_add, hQ] at ha hb
  have h : (w.R w.n : ℝ) * (w.A * (x.2.val : ℝ) - w.A * (y.2.val : ℝ)) =
      B * ((a : ℝ) - b) := by
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne m) : (m : ℝ) ≠ 0)
    linarith only [ha, hb]
  have hZ : (w.R w.n : ℤ) * (w.A * (x.2.val : ℤ) - w.A * (y.2.val : ℤ)) =
      B * (a - b) := by exact_mod_cast h
  have hM := congrArg (fun v : ℤ => (v : ZMod B)) hZ
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_self,
    zero_mul] at hM
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_mul]
  exact sub_eq_zero.mp (((ZMod.isUnit_iff_coprime _ _).mpr hcop).mul_right_eq_zero.mp hM)

omit [NeZero m] in
theorem root_div_lt (w : GridWing) (a : ZMod B) : w.A * a.val / B < w.A := by
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos B)]
  exact Nat.mul_lt_mul_of_pos_left a.val_lt w.posA

abbrev Tag (A S : ℕ) := Fin (A + 1) × Fin (2*S + 1) × Fin A

/-- The input residue and the inverse-root sheet are separate finite tags. -/
def tag (S : ℕ) : Tag w.A S :=
  (p.wrap_exists.choose, ⟨x.1.val % (2*S+1), Nat.mod_lt _ (by omega)⟩,
    ⟨w.A * x.2.val / B, root_div_lt w _⟩)

private theorem eq_of_close_mod {u v : ℕ}
    (hc : |(u : ℝ) - (v : ℝ)| ≤ 2 * S) (hd : u % (2*S+1) = v % (2*S+1)) :
    u = v := by
  have h₁ : u ≤ v + 2*S := by
    exact_mod_cast (show (u : ℝ) ≤ v + 2*S by linarith [(abs_le.mp hc).2])
  have h₂ : v ≤ u + 2*S := by
    exact_mod_cast (show (v : ℝ) ≤ u + 2*S by linarith [(abs_le.mp hc).1])
  have hu := Nat.mod_add_div u (2*S+1)
  have hv := Nat.mod_add_div v (2*S+1)
  by_cases h : u / (2*S+1) = v / (2*S+1)
  · rw [hd,h] at hu
    omega
  rcases lt_or_gt_of_ne h with hl | hl
  · have hh := Nat.mul_le_mul_left (2*S+1) (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at hh
    omega
  · have hh := Nat.mul_le_mul_left (2*S+1) (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at hh
    omega

/-- A full correction code needs at most (A+1)(2S+1)A possible grid points
including the root label, uniformly in the number of transitions. -/
theorem eq_of_tag (hB : B = w.B) (hcop : Nat.Coprime (w.R w.n) B)
    (hscale : m * B ≤ S * w.R w.n)
    (hword : ∀ i < w.n, p.corr i = q.corr i) (htag : p.tag S = q.tag S) :
    x = y := by
  have hr := congrArg Prod.fst htag
  have hu := congrArg (fun t => t.2.1.val) htag
  have hv := congrArg (fun t => t.2.2.val) htag
  have hx := eq_of_close_mod (p.grid_close q hB hscale hword hr) hu
  have h₀ := p.wrap_exists.choose_spec
  rw [show p.wrap_exists.choose = q.wrap_exists.choose from hr, hx] at h₀
  have hz₀ : p.z 0 = q.z 0 := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    exact add_right_cancel (mul_left_cancel₀ hm (h₀.symm.trans q.wrap_exists.choose_spec))
  have ht := p.propagate q hword w.n le_rfl
  have hz : p.z w.n = q.z w.n := by
    have hp : (w.Q : ℝ)^w.n ≠ 0 := by exact_mod_cast (pow_pos w.posQ w.n).ne'
    rw [hz₀, sub_self, mul_zero] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hp)
  have hd := p.root_mod q hB hcop (ZMod.val_injective _ hx) hz
  have hh := Nat.mod_add_div (w.A * x.2.val) B
  rw [hd, show w.A * x.2.val / B = w.A * y.2.val / B from hv,
    Nat.mod_add_div] at hh
  exact Prod.ext (ZMod.val_injective _ hx)
    (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left w.posA hh.symm))

end GridPath
end
end Erdos1110.Inverse

end InverseGrid

section InverseCode

/-! Realising a run layout from any set of bad states. -/

namespace Erdos1110.Inverse.RunLayout

open Finset

variable {n : ℕ} (u : RunLayout n)

/-- A layout contains precisely the bad positions. The endpoint n is
excluded from the count and included in the correction code. -/
def Marks (bad : ℕ → Prop) : Prop :=
  ∀ i < n, bad i ↔ ∃ j < u.count, u.pos j = i

def Longest : Prop := ∀ j ≤ u.count, u.len j ≤ u.len u.omitIdx

theorem exists_of_finset (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
    ∃ u : RunLayout n, u.Longest ∧ u.count = s.card ∧
      ∀ i, i ∈ s ↔ ∃ j < u.count, u.pos j = i := by
  let b := s.card
  let p : ℕ → ℕ := fun j => if h : j < b then s.orderEmbOfFin rfl ⟨j,h⟩ else n
  have hlast : p b = n := by simp [p]
  have hstep (i : ℕ) (hi : i < b) : p i < p (i+1) := by
    by_cases h : i+1 < b
    · simp only [p, dite_eq_left hi, dite_eq_left h]
      exact (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    · simp only [p, dite_eq_left hi, dite_eq_right h]
      exact hs _ (orderEmbOfFin_mem s rfl _)
  let l : ℕ → ℕ := fun i => if i = 0 then p 0 else p i - (p (i-1) + 1)
  have hp (i : ℕ) (hi : i ≤ b) : i + ∑ j ∈ range (i+1), l j = p i := by
    induction i with
    | zero => simp [l]
    | succ i ih =>
      have h := hstep i hi
      have he := ih (Nat.le_of_lt hi)
      rw [sum_range_succ _ (i+1)]
      have hh : l (i+1) = p (i+1) - (p i + 1) := by simp [l]
      rw [hh]
      omega
  obtain ⟨r, hr, hm⟩ := exists_max_image (range (b+1)) l
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  let v : RunLayout n := ⟨b,l,r,Nat.le_of_lt_succ (mem_range.mp hr),(hp b le_rfl).trans hlast⟩
  refine ⟨v, fun j hj => hm j (mem_range.mpr (Nat.lt_succ_of_le hj)), rfl, ?_⟩
  intro i
  constructor
  · intro hi
    have hh : i ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [s.range_orderEmbOfFin]
      exact hi
    obtain ⟨j,hj⟩ := hh
    refine ⟨j.val,j.isLt,(hp j.val j.isLt.le).trans ?_⟩
    simp only [p, dite_eq_left (show j.val < b from j.isLt), hj]
  · rintro ⟨j,hj,rfl⟩
    change j < b at hj
    change j + ∑ a ∈ range (j+1), l a ∈ s
    rw [hp j hj.le]
    simp only [p, dite_eq_left hj]
    exact orderEmbOfFin_mem s rfl _

theorem exists_marking (n : ℕ) (bad : ℕ → Prop) :
    ∃ u : RunLayout n, u.Longest ∧ u.Marks bad := by
  classical
  obtain ⟨v, hv, _, hm⟩ := exists_of_finset (n := n) ((range n).filter bad)
    (fun i hi => mem_range.mp (mem_filter.mp hi).1)
  exact ⟨v,hv,fun i hi => by simpa only [mem_filter, mem_range, hi, true_and] using hm i⟩

theorem pos_lt {j : ℕ} (hj : j < u.count) : u.pos j < n :=
  (u.pos_strictMono hj).trans_eq u.last

theorem pos_succ (i : ℕ) : u.pos (i+1) = u.pos i + 1 + u.len (i+1) := by
  unfold pos
  rw [sum_range_succ _ (i+1)]
  omega

/-- The j-th run occupies [pos j - len j, pos j). -/
theorem good_run {bad : ℕ → Prop} (hm : u.Marks bad) {j i : ℕ}
    (hj : j ≤ u.count) (hl : u.pos j - u.len j ≤ i) (hr : i < u.pos j) :
    ¬ bad i := by
  have hn := hr.trans_le ((u.pos_strictMono.monotone hj).trans_eq u.last)
  intro hbad
  obtain ⟨k,hk,hki⟩ := (hm i hn).mp hbad
  have ht := u.pos_strictMono.lt_iff_lt.mp (hki.trans_lt hr)
  cases j with
  | zero => omega
  | succ j =>
    have hh := u.pos_strictMono.monotone (Nat.le_of_lt_succ ht)
    rw [u.pos_succ] at hl
    omega

end Erdos1110.Inverse.RunLayout

/-!
# Encoding the correction word

A nonzero correction must touch a bad state or the terminal endpoint.
For each run we store its length (zero for the omitted run) and the two
signed corrections touching its endpoint. Together with the omitted
index and the bounded grid tag, this recovers the physical grid point.
-/

namespace Erdos1110.Inverse

open Finset
noncomputable section

/-- Finite alphabet for an integer in [-D,D]. -/
abbrev Letter (D : ℕ) := Fin (2*D+1)

def letter (D : ℕ) (a : ℤ) : Letter D :=
  ⟨(a+D).toNat % (2*D+1), Nat.mod_lt _ (by omega)⟩

theorem eq_of_letter {a b : ℤ} {D : ℕ} (ha : |a| ≤ D) (hb : |b| ≤ D)
    (h : letter D a = letter D b) : a = b := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  have hv := congrArg Fin.val h
  change (a+D).toNat % (2*D+1) = (b+D).toNat % (2*D+1) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

abbrev Entry (n D : ℕ) := Fin (n+1) × Letter D × Letter D

abbrev Key (A S n D b : ℕ) :=
  GridPath.Tag A S × Fin (b+1) × (Fin (b+1) → Entry n D)

namespace GridPath

variable {w : GridWing} {m B S U D b : ℕ} {τ : ℝ}
variable {x y : ZMod m × ZMod B}

variable (p : GridPath w m B x) (q : GridPath w m B y)
variable (u v : RunLayout w.n)

/-- A correction is supported on the endpoints of the layout and
their immediate predecessors. -/
def Supported : Prop :=
  ∀ i < w.n, p.corr i ≠ 0 → ∃ j ≤ u.count, u.pos j = i ∨ u.pos j = i+1

theorem corr_bound (hP : ∀ i < w.n, w.P i + w.Q ≤ D) (i : ℕ) (hi : i < w.n) :
    |p.corr i| ≤ D := by
  have h₁ : |(w.P i : ℝ) * p.z i| ≤ w.P i := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (p.small i hi.le).le
  have h₂ : |(w.Q : ℝ) * p.z (i+1)| ≤ w.Q := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (p.small (i+1) hi).le
  have h : |(p.corr i : ℝ)| ≤ D := by
    rw [← p.step i hi]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by exact_mod_cast hP i hi))
  exact_mod_cast h

theorem supported_of_marks [NeZero m] (hP : ∀ i < w.n, w.P i ≤ U)
    (hτ : ((U : ℝ) + w.Q) * τ < 1) (hu : u.Marks (fun i => τ < |p.z i|)) :
    p.Supported u := by
  intro i hi hn
  by_cases h : τ < |p.z i|
  · obtain ⟨j,hj,hij⟩ := (hu i hi).mp h
    exact ⟨j,hj.le,Or.inl hij⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hf | hf
  · exact ⟨u.count, le_rfl, Or.inr (u.last.trans hf.symm)⟩
  by_cases h' : τ < |p.z (i+1)|
  · obtain ⟨j,hj,hij⟩ := (hu (i+1) hf).mp h'
    exact ⟨j,hj.le,Or.inr hij⟩
  have he := GridWing.zero_of_good (NeZero.pos m) hi (p.phase i hi.le) (p.phase (i+1) hi)
    (not_lt.mp h) (not_lt.mp h') (hP i hi) hτ
  have hc := p.step i hi
  rw [he, sub_self] at hc
  exact False.elim (hn (by exact_mod_cast hc.symm))

variable [NeZero m] [NeZero B]

def code (S D b : ℕ) (hb : u.count = b) : Key w.A S w.n D b :=
  (p.tag S, ⟨u.omitIdx, Nat.lt_succ_of_le (u.omit_le.trans_eq hb)⟩,
    fun j => ⟨⟨u.short j.val, Nat.lt_succ_of_le (u.short_le _
      ((Nat.le_of_lt_succ j.isLt).trans_eq hb.symm))⟩,
      letter D (p.corr (u.pos j.val)), letter D (p.corr (u.pos j.val - 1))⟩)

theorem eq_of_code (hB : B = w.B) (hcop : Nat.Coprime (w.R w.n) B)
    (hscale : m * B ≤ S * w.R w.n) (hP : ∀ i < w.n, w.P i + w.Q ≤ D)
    (hu : p.Supported u) (hv : q.Supported v) (hb : u.count = b) (hb' : v.count = b)
    (h : p.code u S D b hb = q.code v S D b hb') : x = y := by
  apply p.eq_of_tag q hB hcop hscale _ (congrArg Prod.fst h)
  have hc := hb.trans hb'.symm
  have ho : u.omitIdx = v.omitIdx := congrArg (fun z => z.2.1.val) h
  have he (j : ℕ) (hj : j ≤ u.count) := congrFun (congrArg (fun z => z.2.2) h)
    (⟨j,Nat.lt_succ_of_le (hj.trans_eq hb)⟩ : Fin (b+1))
  have hl (j : ℕ) (hj : j ≤ u.count) : u.short j = v.short j :=
    congrArg (fun z => z.1.val) (he j hj)
  have hp := u.pos_eq v hc ho hl
  intro i hi
  by_cases hm : ∃ j ≤ u.count, u.pos j = i ∨ u.pos j = i+1
  · obtain ⟨j,hj,hpos⟩ := hm
    have hg : (letter D (p.corr (u.pos j)), letter D (p.corr (u.pos j - 1))) =
        (letter D (q.corr (v.pos j)), letter D (q.corr (v.pos j - 1))) :=
      congrArg Prod.snd (he j hj)
    rw [← hp j hj] at hg
    apply eq_of_letter (p.corr_bound hP i hi) (q.corr_bound hP i hi)
    rcases hpos with hpos | hpos
    · rw [hpos] at hg
      exact congrArg Prod.fst hg
    · rw [hpos, Nat.add_sub_cancel] at hg
      exact congrArg Prod.snd hg
  · have hz : p.corr i = 0 := Classical.byContradiction fun hn => hm (hu i hi hn)
    have hz' : q.corr i = 0 := by
      by_contra hn
      obtain ⟨j,hj,hp'⟩ := hv i hi hn
      have hj' := hj.trans_eq hc.symm
      exact hm ⟨j,hj',by rw [hp j hj']; exact hp'⟩
    exact hz.trans hz'.symm

end GridPath
end
end Erdos1110.Inverse

end InverseCode

section CentresPaths

/-! Connect the inverse paths, their marked good runs and the grid geometry. -/

namespace Erdos1110

open Finset Inverse
noncomputable section

namespace Inverse.RunLayout

variable {n : ℕ} (u : RunLayout n) {τ : ℝ} {z : ℕ → ℝ}

/-- The omitted run supplies both the precise interval and the margin
for the frequency localisation test. -/
theorem omitted_interval (hm : u.Marks (fun j => τ < |z j|)) :
    ∃ a l : ℕ, a + l ≤ n ∧ (∀ j, a ≤ j → j < a + l → |z j| ≤ τ) ∧
      (n : ℝ) < l + (u.count : ℝ) + Real.exp u.gaps := by
  let o := u.omitIdx
  have hlen : u.len o ≤ u.pos o := by
    unfold pos
    rw [sum_range_succ]
    omega
  have hpos : u.pos o ≤ n :=
    (u.pos_strictMono.monotone u.omit_le).trans_eq u.last
  refine ⟨u.pos o - u.len o, u.len o, ?_, ?_, u.margin⟩
  · rwa [Nat.sub_add_cancel hlen]
  · intro j hj hj'
    rw [Nat.sub_add_cancel hlen] at hj'
    exact not_lt.mp (u.good_run hm u.omit_le hj hj')

end Inverse.RunLayout

namespace GridWing

variable {m B j k : ℕ} [NeZero m] [NeZero B] {w : GridWing} {z : ℝ}

/-- A phase at the reduced physical root represents the full grid index. -/
theorem rootPhase_of_isState (hB : w.B = B) (hj : j ≤ w.n)
    (h : w.IsState m ((k : ZMod m).val + m * (((k / m : ℕ) : ZMod B).val)) j z) :
    ∃ b : ℤ, z = (w.mult j : ℝ) * w.Q ^ (w.n - j) * rootPhase m B k - b := by
  obtain ⟨b, hb⟩ := (isState_iff (NeZero.pos m)).mp h
  refine ⟨b, ?_⟩
  rw [hb, rootPhase, ZMod.val_natCast, ZMod.val_natCast]
  push_cast
  have hQ : (w.Q : ℝ) ^ j * w.Q ^ (w.n - j) = B := by
    rw [← pow_add, Nat.add_sub_of_le hj]
    exact_mod_cast hB
  have hm := NeZero.pos m
  have hp := NeZero.pos B
  have hq := w.posQ
  congr 1
  field_simp
  rw [← hQ]
  ring

end GridWing

namespace PathScore.Geometry

variable {p q m B : ℕ} [NeZero m] [NeZero B]
variable {ι : Type*} {M : GridMenu q} {f : ZMod m → ZMod B → ι → PathScore}

/-- Build the physical realization from paths in the same root coordinates
as the two one-wing estimates. -/
def ofPaths (w : ι → GridWing)
    (P : ∀ i (j : ZMod m) (u : ZMod B), GridPath (w i) m B (j, u))
    (layout : ∀ i, ZMod m → ZMod B → RunLayout (w i).n)
    (width : ∀ i, (w i).B = B)
    (label : ∀ i, (w i).A = M.A)
    (modulus : ∀ i, (w i).Q = M.Q)
    (columns : ∀ i j, j < (w i).n → ∃ h : ℕ, (w i).P j = p ^ h)
    (upper : ∀ i j, j < (w i).n → (w i).P j ≤ M.U)
    (scale : ∀ i, m * B ≤ M.S * (w i).R (w i).n)
    (marks : ∀ i j u, (layout i j u).Marks (fun l => M.τ < |(P i j u).z l|))
    (bad : ∀ i j u, (f j u i).bad = (layout i j u).count)
    (gaps : ∀ i j u, (f j u i).gaps = (layout i j u).gaps) :
    Geometry p M f where
  wing := w
  z k i := (P i k (k / m : ℕ)).z
  width := width
  label := label
  modulus := modulus
  columns := columns
  upper := upper
  scale := scale
  phase k i j hj := by
    rw [← modulus i]
    exact GridWing.rootPhase_of_isState (width i) hj ((P i k (k / m : ℕ)).phase j hj)
  run k i := by
    rw [bad, gaps]
    exact (layout i k (k / m : ℕ)).omitted_interval (marks i _ _)

end PathScore.Geometry

namespace Inverse.GridPath

variable {w : GridWing} {m B J C : ℕ} {x : ZMod m × ZMod B} {τ : ℝ}
variable (P : GridPath w m B x) (u : RunLayout w.n)

/-- A path's bad-state bound from the slots touched by its nonzero corrections. -/
theorem bad_count (hP : ∀ j < w.n, w.Q < w.P j)
    (hm : u.Marks (fun j => τ < |P.z j|)) (hτ : 0 < τ) (slots rank : ℕ → ℕ)
    (covered : ∀ j < w.n, P.corr j ≠ 0 → ∃ i < J, slots j = rank i)
    (capacity : ∀ i < J, ((range w.n).filter fun j => slots j = rank i).card ≤ C) :
    (u.count : ℝ) ≤ (((w.Q : ℝ) + 1) * (C + 1) / τ) * (1 + J) := by
  let S := (range w.n).filter fun j => P.corr j ≠ 0
  refine u.count_le_slots S hP (fun j hj => (P.small j hj).le) ?_ ?_ hτ ?_
  · intro j hj hs
    have hc : P.corr j = 0 := by
      by_contra hn
      exact hs (mem_filter.mpr ⟨mem_range.mpr hj, hn⟩)
    have he := P.step j hj
    rw [hc, Int.cast_zero] at he
    exact (sub_eq_zero.mp he).symm
  · intro i hi
    exact ((hm _ (u.pos_lt hi)).mpr ⟨i, hi, rfl⟩).le
  · refine jumps_le_slots S rank slots ?_ ?_
    · intro j hj
      exact covered j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
    · intro i hi
      refine (card_le_card ?_).trans (capacity i hi)
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩

end Inverse.GridPath
end
end Erdos1110

end CentresPaths

section MajorArcsPaths

/-! A translated interval of representatives for physical phases. -/

namespace Erdos1110.GridAlphabet
noncomputable section

def rep (α x : ℝ) : ℝ := x - ⌊x + 1 - α⌋

variable {α x y : ℝ}

theorem rep_range : α - 1 ≤ rep α x ∧ rep α x < α := by
  unfold rep
  constructor
  · linarith only [Int.floor_le (x + 1 - α)]
  · linarith only [Int.lt_floor_add_one (x + 1 - α)]

theorem abs_rep_le : |rep α x| ≤ max (1 - α) α := by
  obtain ⟨h, h'⟩ := rep_range (α := α) (x := x)
  refine abs_le.mpr ⟨?_, h'.le.trans (le_max_right _ _)⟩
  linarith only [h, le_max_left (1 - α) α]

theorem rep_eq : ∃ k : ℤ, x = rep α x + k :=
  ⟨⌊x + 1 - α⌋, (sub_add_cancel _ _).symm⟩

theorem rep_congr (h : ∃ k : ℤ, x = y + k) : rep α x = rep α y := by
  obtain ⟨k, rfl⟩ := h
  unfold rep
  rw [show y + (k : ℝ) + 1 - α = (y + 1 - α) + k by linarith,
    Int.floor_add_intCast, Int.cast_add]
  linarith

end
end Erdos1110.GridAlphabet

/-!
# The physical paths and run scores at a grid frequency

The representatives are chosen before the schedule is read. In particular
their argument at time i depends only on the preceding i schedule bits.
The same representatives feed both the geometric and the inverse estimates.
-/

namespace Erdos1110.GridAlphabet

open Finset Inverse
noncomputable section

variable {p q n m : ℕ} (G : GridAlphabet p q)

/-- Number of roots over a common grid point. -/
abbrev B (n : ℕ) := q ^ (G.w * (2 * n))

/-- Upper bound for each signed correction, independently of the schedule. -/
def correctionBound := p ^ (G.h + G.step) + q ^ G.w

theorem expanding_B (t : Finset ℕ) : (G.expanding n t).B = G.B n :=
  (pow_mul q G.w (2 * n)).symm

/-- Cut and threshold used to mark the exceptional phases. -/
structure Settings where
  α : ℝ
  τ : ℝ
  α_pos : 0 < α
  α_lt : α < 1
  τ_pos : 0 < τ
  threshold : (((p ^ (G.h + G.step) : ℕ) : ℝ) + ((q ^ G.w : ℕ) : ℝ)) * τ < 1
  small : τ ≤ 1

namespace Settings
variable {G} (μ : Settings G)

def menu (S : ℕ) : GridMenu q where
  A := G.A
  Q := q ^ G.w
  U := p ^ (G.h + G.step)
  S := S
  τ := μ.τ
  posA := G.posA
  posQ := Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  dvdQ := G.dvdQ
  row := ⟨G.w, rfl⟩
  threshold := μ.threshold
  small := μ.small

def state (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) (i : ℕ) : ℝ :=
  rep μ.α (((G.expanding n t).mult i : ℝ) * ((q ^ G.w : ℕ) : ℝ) ^ (2 * n - i) * angle j u)

/-- The current physical mask phase determines the current state modulo one. -/
theorem phase_state (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) (i : ℕ)
    (hi : i < 2 * n) :
    ∃ k : ℤ, ((G.A * q ^ G.w : ℕ) : ℝ) * G.phase n t (angle j u) i =
      μ.state j u t i + k := by
  have eq : ((G.A * q ^ G.w : ℕ) : ℝ) * G.phase n t (angle j u) i =
      ((G.expanding n t).mult i : ℝ) * ((q ^ G.w : ℕ) : ℝ) ^ (2 * n - i) * angle j u := by
    rw [phase, show 2 * n - i = 2 * n - 1 - i + 1 by omega, pow_succ,
      show (G.expanding n t).mult i = G.A * G.R t i by rfl]
    push_cast
    ring
  rw [eq]
  exact rep_eq (α := μ.α)

/-- The same mask phase also determines the following state. -/
theorem phase_state_succ (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) (i : ℕ)
    (_hi : i < 2 * n) :
    ∃ k : ℤ, ((p ^ G.height t i : ℕ) : ℝ) * (G.A * G.phase n t (angle j u) i) =
      μ.state j u t (i + 1) + k := by
  have eq : ((p ^ G.height t i : ℕ) : ℝ) * (G.A * G.phase n t (angle j u) i) =
      ((G.expanding n t).mult (i + 1) : ℝ) * ((q ^ G.w : ℕ) : ℝ) ^ (2 * n - (i+1)) *
        angle j u := by
    rw [phase, show 2 * n - (i+1) = 2 * n - 1 - i by omega,
      show (G.expanding n t).mult (i + 1) = G.A * G.R t (i + 1) by rfl,
      show G.R t (i + 1) = G.R t i * p ^ G.height t i by simp only [R, prod_range_succ]]
    push_cast
    ring
  rw [eq]
  exact rep_eq (α := μ.α)

theorem rep_state [NeZero m] {w : GridWing} {B : ℕ} [NeZero B] (hB : w.B = B)
    (j : ZMod m) (u : ZMod B) (α : ℝ) (i : ℕ) (hi : i ≤ w.n) :
    w.IsState m (j.val + m * u.val) i
      (rep α ((w.mult i : ℝ) * w.Q ^ (w.n - i) * angle j u)) := by
  apply (GridWing.isState_iff (NeZero.pos m)).mpr
  refine ⟨⌊(w.mult i : ℝ) * w.Q ^ (w.n - i) * angle j u + 1 - α⌋, ?_⟩
  unfold rep angle
  congr 1
  push_cast
  have hQ : (w.Q : ℝ) ^ i * w.Q ^ (w.n - i) = B := by
    rw [← pow_add, Nat.add_sub_of_le hi]
    exact_mod_cast hB
  have hm := NeZero.pos m
  have hp := NeZero.pos B
  have hq := w.posQ
  field_simp
  rw [← hQ]
  ring

def path [NeZero q] [NeZero m] (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) :
    GridPath (G.expanding n t) m (G.B n) (j,u) :=
  GridPath.ofStates _ _ (μ.state j u t)
    (fun _ _ => abs_rep_le.trans_lt (max_lt (by linarith only [μ.α_pos]) μ.α_lt))
    (fun i hi => rep_state (G.expanding_B t) j u μ.α i hi)

def layout (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) :
    RunLayout (2 * n) :=
  (RunLayout.exists_marking (2 * n) (fun i => μ.τ < |μ.state j u t i|)).choose

theorem longest (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) :
    (μ.layout j u t).Longest :=
  (RunLayout.exists_marking (2 * n) (fun i => μ.τ < |μ.state j u t i|)).choose_spec.1

theorem marks (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) :
    (μ.layout j u t).Marks (fun i => μ.τ < |μ.state j u t i|) :=
  (RunLayout.exists_marking (2 * n) (fun i => μ.τ < |μ.state j u t i|)).choose_spec.2

variable [NeZero q] [NeZero m]

def scores (j : ZMod m) (u : ZMod (G.B n)) (t : ↥(tallSets n)) : PathScore where
  weight := (schedules n).wt t * G.maskProduct n t (angle j u)
  bad := (μ.layout j u t).count
  gaps := (μ.layout j u t).gaps
  nonneg := by
    rw [schedule_wt]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (prod_nonneg fun _ _ => norm_nonneg _)
  bad_nonneg := Nat.cast_nonneg _
  gaps_nonneg := (μ.layout j u t).gaps_nonneg

theorem weight_eq (hn : 0 < n) (j : ZMod m) (u : ZMod (G.B n)) (t : ↥(tallSets n)) :
    (μ.scores j u t).weight =
      (schedules n).scheduleWeight (G.wing hn).sample (G.wing hn).read j u t := by
  rw [G.scheduleWeight_eq hn j u t]
  exact congrArg (· * G.maskProduct n t (angle j u)) (schedule_wt n t)

def geometry (S : ℕ) (scale : m * G.B n ≤ S * p ^ (G.pairHeight * n)) :
    PathScore.Geometry p (μ.menu S) (μ.scores (m := m) (n := n)) :=
  PathScore.Geometry.ofPaths (fun t => G.expanding n t)
    (fun t j u => μ.path j u t)
    (fun t j u => μ.layout j u t)
    (fun t => G.expanding_B t) (fun _ => rfl) (fun _ => rfl)
    (fun t j _ => ⟨G.height t j, rfl⟩)
    (fun t j _ => Nat.pow_le_pow_right G.hp.le (G.large_height t j))
    (fun t => by
      change m * G.B n ≤ S * G.R t (2 * n)
      rw [G.R_end t.property]
      exact scale)
    (fun t j u => μ.marks j u t)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem geometry_length (S : ℕ) (scale : m * G.B n ≤ S * p ^ (G.pairHeight * n))
    (t : ↥(tallSets n)) :
    ((μ.geometry S scale).wing t).n = 2 * n := rfl

end Settings
end
end Erdos1110.GridAlphabet

end MajorArcsPaths
