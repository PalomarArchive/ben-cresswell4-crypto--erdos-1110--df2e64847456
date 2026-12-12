module

public import Erdos1110.Antichains
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section UnitDefs

/-! The leading residues that can occur on a represented unit. -/

namespace Erdos1110
open Filter Topology
open scoped Classical

def unitSet (p q n : ℕ) : Prop := Allowed p q n ∧ Allowed q p n

def UnitFull (p q : ℕ) : Prop :=
  Tendsto (fun Y : ℕ => (((Finset.Icc 1 Y).filter
    (fun n => unitSet p q n ∧ ¬ Representable p q n)).card : ℝ) / Y) atTop (𝓝 0)

end Erdos1110

end UnitDefs

section LiftCore

/-!
# Lifting a density bound from units

Every missed eligible integer is either a missed unit or one of two
dilates of a smaller miss. Overlapping dilates are harmless since the
sum of the reciprocal dilation factors is at most 5/6.
-/

open Finset Filter Topology
open scoped Classical

namespace Erdos1110

variable {p q : ℕ}

/-- Iterating the upper bound a fixed number of times avoids an infinite
sum over valuation strata. The number of iterations depends only on ε. -/
theorem two_scale_vanishing (F G : ℕ → ℕ) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (bound : ∀ n, F n ≤ n)
    (step : ∀ n, F n ≤ G n + F (n / p) + F (n / q))
    (small : Tendsto (fun n : ℕ => (G n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have trunc (k : ℕ) : ∀ᶠ n : ℕ in atTop,
      (F n : ℝ) ≤ (ε / 2 + (5/6 : ℝ)^k) * n := by
    induction k with
    | zero =>
      refine Eventually.of_forall fun n => ?_
      rw [pow_zero, add_mul, one_mul]
      exact le_trans (by exact_mod_cast bound n) (le_add_of_nonneg_left (by positivity))
    | succ k ih =>
      filter_upwards [small.eventually (gt_mem_nhds (show (0:ℝ) < ε/12 by positivity)),
        (Nat.tendsto_div_const_atTop (by omega : p ≠ 0)).eventually ih,
        (Nat.tendsto_div_const_atTop (by omega : q ≠ 0)).eventually ih,
        eventually_gt_atTop 0] with n hg hfp hfq hn
      have g := (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hg
      let c := ε / 2 + (5/6 : ℝ)^k
      have hc : 0 ≤ c := by unfold c; positivity
      have a : (F (n / p) : ℝ) * 2 ≤ c * n := by
        have h : (↑(n / p) : ℝ) * 2 ≤ n :=
          by exact_mod_cast (Nat.mul_le_mul_left (n / p) hp).trans (Nat.div_mul_le_self n p)
        exact (mul_le_mul_of_nonneg_right hfp (by norm_num : (0:ℝ) ≤ 2)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hc)
      have b : (F (n / q) : ℝ) * 3 ≤ c * n := by
        have h : (↑(n / q) : ℝ) * 3 ≤ n :=
          by exact_mod_cast (Nat.mul_le_mul_left (n / q) hq).trans (Nat.div_mul_le_self n q)
        exact (mul_le_mul_of_nonneg_right hfq (by norm_num : (0:ℝ) ≤ 3)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hc)
      have hs : (F n : ℝ) ≤ G n + (F (n / p) : ℝ) + F (n / q) := by exact_mod_cast step n
      unfold c at a b
      rw [pow_succ]
      linarith only [hs, g, a, b]
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num : (5:ℝ)/6 < 1)).eventually
      (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [trunc k, eventually_gt_atTop 0] with n h hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt ((div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr h)
  change (5/6:ℝ)^k < ε / 2 at hk
  linarith

/-- The eligible integers up to a cutoff that lack a representation. -/
noncomputable def eligibleMisses (p q : ℕ) (E : ℕ → Prop) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => E n ∧ ¬ Representable p q n)

theorem eligibleMisses_step (E : ℕ → Prop)
    (split : ∀ n, 0 < n → E n → unitSet p q n ∨ (p ∣ n ∧ E (n/p)) ∨ (q ∣ n ∧ E (n/q)))
    (left : ∀ n, Representable p q n → Representable p q (p*n))
    (right : ∀ n, Representable p q n → Representable p q (q*n))
    (N : ℕ) :
    (eligibleMisses p q E N).card ≤ (eligibleMisses p q (unitSet p q) N).card +
      (eligibleMisses p q E (N/p)).card + (eligibleMisses p q E (N/q)).card := by
  let M := eligibleMisses p q E
  let U := eligibleMisses p q (unitSet p q) N
  have cover : M N ⊆ U ∪ (M (N/p)).image (p * ·) ∪ (M (N/q)).image (q * ·) := by
    intro n hn
    obtain ⟨hI, he, hr⟩ := mem_filter.mp hn
    obtain ⟨h1, hN⟩ := mem_Icc.mp hI
    have image (a : ℕ) (ha : a ∣ n) (he' : E (n/a))
        (liftRep : ∀ x, Representable p q x → Representable p q (a*x)) :
        n ∈ (M (N/a)).image (a * ·) := by
      have heq := Nat.mul_div_cancel' ha
      have pos : 0 < n / a := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, mul_zero] at heq
        omega
      refine mem_image.mpr ⟨n / a, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨pos, Nat.div_le_div_right hN⟩, he', ?_⟩, heq⟩
      intro hx
      exact hr (heq ▸ liftRep _ hx)
    rcases split n h1 he with h | ⟨ha, he'⟩ | ⟨ha, he'⟩
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hI, h, hr⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (image p ha he' left))))
    · exact mem_union.mpr (Or.inr (image q ha he' right))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      card_image_le))

theorem UnitFull.eligible_misses (h : UnitFull p q) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (E : ℕ → Prop)
    (split : ∀ n, 0 < n → E n → unitSet p q n ∨ (p ∣ n ∧ E (n/p)) ∨ (q ∣ n ∧ E (n/q)))
    (left : ∀ n, Representable p q n → Representable p q (p*n))
    (right : ∀ n, Representable p q n → Representable p q (q*n)) :
    Tendsto (fun N : ℕ => ((eligibleMisses p q E N).card : ℝ) / N) atTop (𝓝 0) := by
  apply two_scale_vanishing _ _ hp hq _ (eligibleMisses_step E split left right) h
  intro n
  exact (card_filter_le _ _).trans (by simp)

theorem density_of_eligible_misses {E : ℕ → Prop} {d : ℝ}
    (sub : ∀ n, 0 < n → Representable p q n → E n)
    (dens : Tendsto (fun N : ℕ => (((Icc 1 N).filter E).card : ℝ) / N) atTop (𝓝 d))
    (miss : Tendsto (fun N : ℕ => ((eligibleMisses p q E N).card : ℝ) / N) atTop (𝓝 0)) :
    HasRepresentedDensity p q d := by
  have he (N : ℕ) : count p q N + (eligibleMisses p q E N).card = ((Icc 1 N).filter E).card := by
    have hf : ((Icc 1 N).filter E).filter (Representable p q) =
        (Icc 1 N).filter (Representable p q) := by
      rw [filter_filter]
      exact filter_congr fun n hn =>
        and_iff_right_of_imp fun hr => sub n (mem_Icc.mp hn).1 hr
    have hh := ((Icc 1 N).filter E).card_filter_add_card_filter_not (Representable p q)
    rw [hf, filter_filter] at hh
    exact hh
  have ht := dens.sub miss
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  dsimp
  rw [← sub_div, ← he N, Nat.cast_add, add_sub_cancel_right]

end Erdos1110

end LiftCore

/-! # Density after adjoining powers of both bases

The allowed unit set is periodic with period pq. Adjoining all powers
of k multiplies its density by k/(k−1) whenever the resulting layers
are disjoint. We prove the latter fact by an elementary count recurrence.
-/

namespace Erdos1110.UniformLift

open Finset Filter Topology
open scoped Classical

def layer (k : ℕ) (P : ℕ → Prop) (n : ℕ) : Prop := ∃ i u : ℕ, P u ∧ n = k ^ i * u

def eligible (p q : ℕ) := layer q (layer p (unitSet p q))

noncomputable def tally (P : ℕ → Prop) (N : ℕ) := ((Icc 1 N).filter P).card

/-- Count the allowed units in one period by finite computation. -/
def unitCount (p q : ℕ) : ℕ :=
  ((Icc 1 (p*q)).filter (fun n => Allowed p q n ∧ Allowed q p n)).card

theorem layer_iff {k n : ℕ} {P : ℕ → Prop} :
    layer k P n ↔ P n ∨ ∃ m, n = k*m ∧ layer k P m := by
  constructor
  · rintro ⟨i, u, hu, rfl⟩
    cases i with
    | zero => exact Or.inl (by simpa)
    | succ i => exact Or.inr ⟨k^i*u, by rw [pow_succ', mul_assoc], i, u, hu, rfl⟩
  · rintro (h | ⟨m, rfl, i, u, hu, rfl⟩)
    · exact ⟨0, n, h, by simp⟩
    · exact ⟨i+1, u, hu, by rw [pow_succ', mul_assoc]⟩

private theorem tally_layer {k : ℕ} (hk : 0 < k) {P : ℕ → Prop} (hP : ∀ n, P n → ¬ k ∣ n)
    (N : ℕ) : tally (layer k P) N = tally P N + tally (layer k P) (N/k) := by
  let S := (Icc 1 (N/k)).filter (layer k P)
  let T := (Icc 1 N).filter P
  have bounds (m : ℕ) : k*m ∈ Icc 1 N ↔ m ∈ Icc 1 (N/k) := by
    rw [mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hk, Nat.mul_comm m k]
    exact and_congr (Nat.mul_pos_iff_of_pos_left hk) Iff.rfl
  have union : (Icc 1 N).filter (layer k P) = T ∪ S.image (k * ·) := by
    ext n
    rw [mem_filter, layer_iff, mem_union, mem_filter, mem_image]
    constructor
    · rintro ⟨hn, h | ⟨m, rfl, hm⟩⟩
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨m, mem_filter.mpr ⟨(bounds m).mp hn, hm⟩, rfl⟩
    · rintro (⟨hn, h⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨hn, Or.inl h⟩
      · exact ⟨(bounds m).mpr (mem_filter.mp hm).1, Or.inr ⟨m, rfl, (mem_filter.mp hm).2⟩⟩
  have hd : Disjoint T (S.image (k * ·)) := by
    rw [disjoint_left]
    intro n hn h
    obtain ⟨m, _, rfl⟩ := mem_image.mp h
    exact hP _ (mem_filter.mp hn).2 (dvd_mul_right _ _)
  unfold tally
  rw [union, card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hk)]

private theorem tally_period (p q N : ℕ) :
    tally (unitSet p q) (N+p*q) = unitCount p q + tally (unitSet p q) N := by
  let U := unitSet p q
  let T := (Icc 1 (p*q)).filter U
  let S := (Icc 1 N).filter U
  have ht : T.card = unitCount p q := by
    apply congrArg Finset.card
    ext n
    simp [T, U, unitSet]
  have period (n : ℕ) : U (n+p*q) ↔ U n :=
    and_congr (Allowed.congr (Nat.add_mul_mod_self_left n p q))
      (Allowed.congr (Nat.add_mul_mod_self_right n p q))
  have union : (Icc 1 (N+p*q)).filter U = T ∪ S.image (· + p*q) := by
    ext n
    simp only [T, S, mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hn, hu⟩
      by_cases h : n ≤ p*q
      · exact Or.inl ⟨⟨hn.1, h⟩, hu⟩
      · refine Or.inr ⟨n-p*q, ⟨by omega, (period _).mp ?_⟩, by omega⟩
        rwa [Nat.sub_add_cancel (by omega : p*q ≤ n)]
    · rintro (⟨hn, hu⟩ | ⟨m, ⟨hm, hu⟩, rfl⟩)
      · exact ⟨by omega, hu⟩
      · exact ⟨by omega, (period m).mpr hu⟩
  have hd : Disjoint T (S.image (· + p*q)) := by
    rw [disjoint_left]
    intro n hn h
    simp only [T, S, mem_filter, mem_Icc, mem_image] at hn h
    obtain ⟨m, hm, rfl⟩ := h
    omega
  unfold tally
  rw [union, card_union_of_disjoint hd, ht, card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)]

/-- A linear main term with arbitrary positive relative error and a constant remainder. -/
private def Estimate (P : ℕ → Prop) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, |(tally P n : ℝ) - a*n| ≤ ε*n + C

private theorem tally_le (P : ℕ → Prop) (N : ℕ) : tally P N ≤ N := by
  unfold tally
  exact (card_filter_le _ _).trans (by simp)

private theorem crude (P : ℕ → Prop) (a : ℝ) (n : ℕ) :
    |(tally P n : ℝ) - a*n| ≤ (1+|a|)*n := by
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, Nat.abs_cast, add_mul, one_mul]
  exact add_le_add (by exact_mod_cast tally_le P n) le_rfl

private theorem unit_estimate {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Estimate (unitSet p q) ((unitCount p q : ℝ) / (↑(p*q) : ℝ)) := by
  let a := (unitCount p q : ℝ) / (↑(p*q) : ℝ)
  have h : 0 < p*q := by positivity
  have he : a * (↑(p*q) : ℝ) = unitCount p q :=
    div_mul_cancel₀ _ (by positivity)
  intro ε hε
  refine ⟨(1+|a|) * ↑(p*q), ?_⟩
  intro n
  change |(tally (unitSet p q) n : ℝ) - a*n| ≤ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p*q
    · refine (crude _ _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) (by positivity)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
      rw [add_comm] at hm
      subst n
      have hprev := ih m (by omega)
      rw [tally_period, Nat.cast_add, Nat.cast_add, mul_add a, he,
        add_comm (unitCount p q : ℝ), add_sub_add_right_eq_sub, mul_add ε]
      linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (p*q))]

/-- The count at n is the old count plus the new count at ⌊n/k⌋.
The inductive error there costs at most εn/2, leaving εn/4 each
for the old error and for the fixed remainder including rounding. -/
private theorem extend {P : ℕ → Prop} {a d : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hP : ∀ n, P n → n.Coprime k) (h : Estimate P a) (hd : d = a + d/k) :
    Estimate (layer k P) d := by
  have hnd : ∀ n, P n → ¬ k ∣ n :=
    fun n hn hkn => (show k ≠ 1 by omega) (Nat.eq_one_of_dvd_coprimes (hP n hn) hkn dvd_rfl)
  have hk' : (0:ℝ) < k := by positivity
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε/4) (by positivity)
  have hc : 0 ≤ C := by simpa [tally] using hC 0
  refine ⟨(1+|d|)*((C+|d|)/(ε/4)), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : (n:ℝ) ≤ (C+|d|)/(ε/4)
    · refine (crude _ _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) (lt_of_not_ge hn)
    have hprev := ih _ (Nat.div_lt_self (by exact_mod_cast hn') hk)
    have small := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp (lt_of_not_ge hn)
    have hhalf : (↑(n/k) : ℝ)*2 ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_left (n/k) hk).trans (Nat.div_mul_le_self n k)
    have herr : |a*n + d*↑(n/k) - d*n| ≤ |d| := by
      rw [show a*n + d*↑(n/k) - d*n = d * ((↑(n/k):ℝ) - n/k) by
        rw [show d*n = (a + d/k)*n by rw [← hd]]; ring, abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have lo : (↑(n/k):ℝ) ≤ n/k := (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self n k)
      have hi : (n:ℝ)/k < ↑(n/k) + 1 := by
        rw [div_lt_iff₀ hk', mul_comm]
        exact_mod_cast Nat.lt_mul_div_succ n (show 0 < k by omega)
      rw [abs_le]
      constructor <;> linarith only [lo, hi]
    specialize hC n
    rw [tally_layer (by omega) hnd, Nat.cast_add]
    rw [abs_le] at hC hprev herr ⊢
    constructor <;> linarith only [hC, hprev, herr, small, mul_le_mul_of_nonneg_left hhalf hε.le]

private theorem limit {P : ℕ → Prop} {a : ℝ} (h : Estimate P a) :
    Tendsto (fun n : ℕ => (tally P n : ℝ) / n) atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε/2))
  refine ⟨N+1, fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ n by omega) : (N:ℝ) ≤ n))
  rw [Real.dist_eq, div_sub' hp.ne', mul_comm (n:ℝ) a, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  linarith only [hn', hC n]

/-- The period contributes a denominator pq. Adjoining powers of p
and then q replaces each factor by its predecessor. -/
theorem density {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) :
    Tendsto (fun N : ℕ => (tally (eligible p q) N : ℝ) / N) atTop
      (𝓝 ((unitCount p q : ℝ) / (((p-1)*(q-1) : ℕ) : ℝ))) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have h₁ : Estimate (layer p (unitSet p q)) ((unitCount p q : ℝ) / (((p:ℝ)-1)*q)) := by
    refine extend hp (fun _ h => h.1.1) (unit_estimate hp hq) ?_
    rw [Nat.cast_mul]
    field_simp
    ring
  apply limit
  refine extend hq ?_ h₁ ?_
  · rintro _ ⟨i, u, hu, rfl⟩
    exact Nat.coprime_mul_iff_left.mpr ⟨hc.pow_left i, hu.2.1⟩
  · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_one]
    field_simp
    ring

end Erdos1110.UniformLift

namespace Erdos1110.UniformLift

variable {p q : ℕ}

/-- In either orientation the leading term determines an allowed residue.
Coprimality lets us remove both common powers at once. -/
theorem sub (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q)
    (n : ℕ) (hn : 0 < n) (hr : Representable p q n) : eligible p q n := by
  obtain ⟨i, x, hx, ha⟩ := hr.leading_allowed hn hp hq hc
  obtain ⟨j, y, hy, hb⟩ := hr.swap.leading_allowed hn hq hp hc.symm
  have hd : q ^ j ∣ p ^ i * x := ⟨y, hx.symm.trans hy⟩
  obtain ⟨u, rfl⟩ := (hc.symm.pow j i).dvd_mul_left.mp hd
  have he : y = p ^ i * u := by
    apply Nat.mul_left_cancel (show 0 < q ^ j from Nat.pow_pos (by omega))
    rw [← hy, hx, mul_left_comm]
  rw [he] at hb
  exact ⟨j, y, ⟨i, u, ⟨(Allowed.mul_pow_iff hc j u).mp ha,
    (Allowed.mul_pow_iff hc.symm i u).mp hb⟩, he⟩, hy⟩

private theorem descend {k n : ℕ} {P : ℕ → Prop} (hk : 2 ≤ k) (h : layer k P n) :
    P n ∨ (k ∣ n ∧ layer k P (n / k)) := by
  obtain ⟨i, u, hu, rfl⟩ := h
  cases i with
  | zero => exact Or.inl (by simpa)
  | succ i =>
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
    exact Or.inr ⟨dvd_mul_right _ _, i, u, hu, rfl⟩

theorem split (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) (_ : 0 < n) (h : eligible p q n) :
    unitSet p q n ∨ (p ∣ n ∧ eligible p q (n / p)) ∨ (q ∣ n ∧ eligible p q (n / q)) := by
  rcases descend hq h with h | h
  · rcases descend hp h with hu | ⟨hd, ht⟩
    · exact Or.inl hu
    · exact Or.inr (Or.inl ⟨hd, 0, n / p, ht, by simp⟩)
  · exact Or.inr (Or.inr h)

end Erdos1110.UniformLift

section Lift

/-! Passing from the allowed units to the full set of eligible integers. -/

open Finset Filter Topology
open scoped Classical

namespace Erdos1110

theorem UnitFull.density_of_split {p q : ℕ} {E : ℕ → Prop} {d : ℝ}
    (h : UnitFull p q) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (split : ∀ n, 0 < n → E n → unitSet p q n ∨ (p ∣ n ∧ E (n/p)) ∨ (q ∣ n ∧ E (n/q)))
    (sub : ∀ n, 0 < n → Representable p q n → E n)
    (dens : Tendsto (fun N : ℕ => (((Icc 1 N).filter E).card : ℝ) / N) atTop (𝓝 d)) :
    HasRepresentedDensity p q d := by
  apply density_of_eligible_misses sub dens
  apply h.eligible_misses hp hq E split
  · intro n hr
    simpa using hr.scale hp (by omega) 1 0
  · intro n hr
    simpa using hr.scale hp (by omega) 0 1

/-- The numerator counts allowed units in one period. The two factors in
the denominator come from adjoining all powers of each base. -/
theorem UnitFull.density {p q : ℕ} (h : UnitFull p q) (hp : 2 ≤ p)
    (hq : 3 ≤ q) (hc : p.Coprime q) :
    HasRepresentedDensity p q
      ((UniformLift.unitCount p q : ℝ) / (((p-1)*(q-1) : ℕ) : ℝ)) :=
  h.density_of_split (E := UniformLift.eligible p q) hp hq
    (UniformLift.split hp (by omega)) (UniformLift.sub hp (by omega) hc)
    (UniformLift.density hp (by omega) hc)

end Erdos1110

end Lift
