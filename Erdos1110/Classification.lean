module

public import Erdos1110.Alphabets
public import Erdos1110.Centres

@[expose] public section

/-!
# Densities of sums of divisibility antichains

The five exceptional cases follow from a common criterion. Two finite
alphabets give the Fourier estimate, the front sets supply progressions,
and the count of allowed units in one period gives the limiting density.
The complete pair and the zero-density range follow from elementary counts.
-/

namespace Erdos1110

open Filter Topology Finset
open scoped Classical

theorem unitFull_of_supplies {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (loc : Localisation p q) (left : PivotSupply p q) (right : PivotSupply q p) :
    UnitFull p q :=
  unitFull_of_localisation loc (unitEnvelope_of_search hp hq hc
    (left.hasSearch hp hq hc) (right.hasSearch hq hp hc.symm))

section Criteria

variable {p q r s : ℕ} [NeZero p] [NeZero q]

noncomputable def centred (G : GridAlphabet p q) : G.Settings where
  α := 1/2
  τ := 1 / ((((p ^ (G.h + G.step) : ℕ) : ℝ) + ((q ^ G.w : ℕ) : ℝ)) + 1)
  α_pos := by norm_num
  α_lt := by norm_num
  τ_pos := by positivity
  threshold := by
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  small := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

theorem PricedAlphabets.matched (h : PricedAlphabets p q r s) (hc : Nat.Coprime p q) :
    MatchedEstimates p q r s := by
  obtain ⟨G, H, K, L, d, e, hG, hH, slack⟩ := h
  obtain ⟨F⟩ := hG.flip
  obtain ⟨E⟩ := hH.flip
  let μ := centred G
  let ν := centred H
  exact μ.matched_of_pressure ν hc hG.dvd hH.dvd hG.fast hH.fast rfl rfl
    (μ.fibreBound_of_coprime hc) (ν.fibreBound_of_coprime hc.symm)
    (μ.pressureBound_of_price ν F E hc rfl rfl hG hH slack)

end Criteria

theorem PricedAlphabets.unitFull {p q r s : ℕ} [NeZero p] [NeZero q]
    (h : PricedAlphabets p q r s)
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (f : FrontBasis p q r) (g : FrontBasis q p s) :
    UnitFull p q := by
  have law := (h.matched hc).localise hp hq hc
  exact unitFull_of_supplies hp hq hc law.localisation
    (law.pivotSupplyLeft hp hq hc hr f) (law.pivotSupplyRight hp hq hc hs g)

/-- A sufficient finite criterion for the leading residue conditions to
give the exact ordinary density. -/
theorem PricedAlphabets.density {p q r s : ℕ} [NeZero p] [NeZero q]
    (h : PricedAlphabets p q r s)
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hc : p.Coprime q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (f : FrontBasis p q r) (g : FrontBasis q p s) :
    HasRepresentedDensity p q
      ((UniformLift.unitCount p q : ℝ) / (((p-1)*(q-1) : ℕ) : ℝ)) :=
  (h.unitFull hp (by omega) hc hr hs f g).density hp hq hc

theorem density_25 : HasRepresentedDensity 2 5 1 := by
  have h := priced_alphabets_25.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis25 frontBasis52
  rw [show UniformLift.unitCount 2 5 = 4 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_27 : HasRepresentedDensity 2 7 (1 / 2) := by
  have h := priced_alphabets_27.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis27 frontBasis72
  rw [show UniformLift.unitCount 2 7 = 3 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_29 : HasRepresentedDensity 2 9 (3 / 4) := by
  have h := priced_alphabets_29.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis29 frontBasis92
  rw [show UniformLift.unitCount 2 9 = 6 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_34 : HasRepresentedDensity 3 4 (1 / 3) := by
  have h := priced_alphabets_34.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis34 frontBasis43
  rw [show UniformLift.unitCount 3 4 = 2 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_35 : HasRepresentedDensity 3 5 1 := by
  have h := priced_alphabets_35.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis35 frontBasis53
  rw [show UniformLift.unitCount 3 5 = 8 by decide +kernel] at h
  convert h using 1
  norm_num

theorem jointDensity : JointDensity := ⟨density_29, density_35⟩

/-- The limiting proportion for bases listed in increasing order. -/
noncomputable def orderedDensity (p q : ℕ) : ℝ :=
  if p = 2 then
    if q = 3 ∨ q = 5 then 1 else if q = 7 then 1 / 2 else if q = 9 then 3 / 4 else 0
  else if p = 3 then
    if q = 4 then 1 / 3 else if q = 5 then 1 else 0
  else 0

/-- The limiting proportion, symmetric in the two bases. -/
noncomputable def densityValue (p q : ℕ) : ℝ := orderedDensity (min p q) (max p q)

variable {p q : ℕ}

theorem density_ordered (hp : 2 ≤ p) (hpq : p ≤ q) (hc : p.Coprime q) :
    HasRepresentedDensity p q (orderedDensity p q) := by
  by_cases h2 : p = 2
  · subst p
    by_cases h11 : 11 ≤ q
    · have : orderedDensity 2 q = 0 := by
        simp [orderedDensity, show q ≠ 3 by omega, show q ≠ 5 by omega,
          show q ≠ 7 by omega, show q ≠ 9 by omega]
      rw [this]
      exact density_zero hc (.inl ⟨hp,h11⟩)
    have h : ¬2 ∣ q := Nat.prime_two.coprime_iff_not_dvd.mp hc
    rcases show q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 by omega with rfl | rfl | rfl | rfl
    · exact density_23
    · exact density_25
    · exact density_27
    · exact density_29
  by_cases h3 : p = 3
  · subst p
    by_cases h7 : 7 ≤ q
    · have : orderedDensity 3 q = 0 := by
        simp [orderedDensity, show q ≠ 4 by omega, show q ≠ 5 by omega]
      rw [this]
      exact density_zero hc (.inr (.inl ⟨le_rfl,h7⟩))
    have h : ¬3 ∣ q := Nat.prime_three.coprime_iff_not_dvd.mp hc
    rcases show q = 4 ∨ q = 5 by omega with rfl | rfl
    · exact density_34
    · exact density_35
  have hneq : p ≠ q := by
    rintro rfl
    have : p = 1 := Nat.eq_one_of_dvd_coprimes hc dvd_rfl dvd_rfl
    omega
  rw [show orderedDensity p q = 0 by simp [orderedDensity,h2,h3]]
  exact density_zero hc (.inr (.inr ⟨by omega,by omega⟩))

/-- Complete classification of the ordinary represented density. -/
theorem density_classification (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) :
    HasRepresentedDensity p q (densityValue p q) := by
  rcases le_total p q with h|h
  · rw [densityValue, min_eq_left h, max_eq_right h]
    exact density_ordered hp h hc
  · rw [densityValue, min_eq_right h, max_eq_left h]
    exact (density_ordered hq h hc.symm).swap

/-- The density of nonrepresentable integers, in the form asked by Erdős and Lewin. -/
theorem nonrepresentable_density (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter fun n => ¬ Representable p q n).card : ℝ) / N)
      atTop (𝓝 (1 - densityValue p q)) := by
  have h := density_classification hp hq hc
  unfold HasRepresentedDensity at h
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hsum : count p q N + ((Icc 1 N).filter fun n => ¬ Representable p q n).card = N := by
    rw [count, card_filter_add_card_filter_not]
    simp
  have he : (count p q N : ℝ) + ((Icc 1 N).filter fun n => ¬ Representable p q n).card = N :=
    by exact_mod_cast hsum
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, he, div_self (by positivity)]

end Erdos1110
