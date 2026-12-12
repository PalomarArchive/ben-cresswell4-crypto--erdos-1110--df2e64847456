module

public import Erdos1110.Shifts
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section FrontLocalDefs

/-! A common physical law for the Fourier estimate and both finite searches. -/

namespace Erdos1110

open Finset Filter ZMod

def PhysicalLocalisedAt (p q r s Y D K k : ℕ) (e : ℝ) [NeZero p] [NeZero q] : Prop :=
  ∃ (α : Type) (P : GridLaw α) (X : α → ℕ) (M : ℕ) (_ : NeZero M),
    Y < M ∧ D ∣ M ∧
    (∀ a ∈ P.outcomes, X a ∈ Icc 1 Y ∧ unitSet p q (X a) ∧ Representable p q (X a)) ∧
    (∑ j ∈ (majorArcs M D K)ᶜ, ‖dft (P.law M X) j‖^2) ≤ e^2 ∧
    P.KillsNonNative X (p^(r+k)) (p^r) ∧ P.KillsNonNative X (q^(s+k)) (q^s)

/-- The major frequencies must be fixed before the native precision k.
The threshold on the cutoff may depend on k. -/
def PhysicalLocalisation (p q r s : ℕ) [NeZero p] [NeZero q] : Prop :=
  ∀ e : ℝ, 0 < e → ∃ D K : ℕ, Native p q D ∧
    ∀ k : ℕ, 1 ≤ k → ∀ᶠ Y : ℕ in atTop, PhysicalLocalisedAt p q r s Y D K k e

end Erdos1110

end FrontLocalDefs

section FrontMass

/-!
# Collision bound for a family of fronts

It is unnecessary to assemble the uniform mixture explicitly. For each
requested residue, it suffices that one front sends enough mass there.
We sum these lower bounds before applying Cauchy–Schwarz to the pairs.
-/

namespace Erdos1110

open Finset Filter
open scoped Classical

/-- Finite input for the search supply. A single native class suffices.
The measure need not be a probability, and can vary with the depth. -/
def NativeSupply (p q r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ᶠ Y : ℕ in atTop,
    let T := (Icc 1 Y).filter (Representable p q)
    ∃ (c : ℕ) (μ : ℕ → ℝ),
      (∀ n ∈ T, 0 ≤ μ n) ∧ (∑ n ∈ T, (μ n)^2) * Y ≤ C ∧
      ∀ x : ℕ, x ≡ c [MOD p^r] →
        1 ≤ (∑ n ∈ T.filter (fun n => n ≡ x [MOD p^(r+k)]), μ n) * (p^(r+k) : ℕ)

/-- All front maps are injective separately. No disjointness across
different fronts, or independence of the choices of a front, is required. -/
theorem front_count (D T V S : Finset ℕ) (μ : ℕ → ℝ) (f : ℕ × ℕ → ℕ)
    (tag : ℕ → ℕ) {Y L : ℕ} {C : ℝ}
    (nonneg : ∀ n ∈ T, 0 ≤ μ n) (energy : (∑ n ∈ T, (μ n)^2) * Y ≤ C)
    (inj : ∀ d : ℕ, Function.Injective (fun n => f (d,n)))
    (maps : ∀ z ∈ D ×ˢ T, tag (f z) ∈ S → f z ∈ V)
    (cover : ∀ s ∈ S, ∃ d ∈ D, ∃ U ⊆ T, 1 ≤ (∑ n ∈ U, μ n) * L ∧
        ∀ n ∈ U, tag (f (d,n)) = s) :
    (S.card : ℝ)^2 * Y ≤ V.card * (D.card : ℝ)^2 * C * (L : ℝ)^2 := by
  let g (z : ℕ × ℕ) := tag (f z)
  let G := (D ×ˢ T).filter fun z => g z ∈ S
  let w (z : ℕ × ℕ) := μ z.2
  have hsub : G ⊆ D ×ˢ T := filter_subset _ _
  have hg (z) (hz : z ∈ G) : g z ∈ S := (mem_filter.mp hz).2
  have card : G.card ≤ D.card * V.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun z => (z.1, f z)) ?_ ?_
    · intro z hz
      have h := hsub hz
      exact mem_product.mpr ⟨(mem_product.mp h).1, maps z h (hg z hz)⟩
    · rintro ⟨d,n⟩ _ ⟨e,m⟩ _ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      dsimp only at h₁
      subst e
      exact congrArg (Prod.mk d) (inj d h₂)
  have low : (S.card : ℝ) ≤ (∑ z ∈ G, w z) * L := by
    rw [← sum_fiberwise_of_maps_to hg w, sum_mul]
    calc
      _ = ∑ _s ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro s hs
        obtain ⟨d, hd, U, hU, hu, he⟩ := cover s hs
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hsub' : U.image (Prod.mk d) ⊆ G.filter (fun z => g z = s) := by
          intro z hz
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
          have hh : g (d,n) = s := he n hn
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hd, hU hn⟩, hh ▸ hs⟩, hh⟩
        calc
          _ = ∑ z ∈ U.image (Prod.mk d), w z := by
            rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub' fun z hz _ =>
            nonneg _ (mem_product.mp (hsub (mem_filter.mp hz).1)).2
  have hi : (∑ z ∈ G, w z ^ 2) * Y ≤ D.card * C := by
    calc
      _ ≤ (∑ z ∈ D ×ˢ T, w z ^ 2) * Y := mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ = D.card * ((∑ n ∈ T, μ n ^ 2) * Y) := by
        rw [sum_product]
        simp [w, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _)
  have total : (∑ z ∈ G, w z)^2 * Y ≤ (D.card * V.card : ℝ) * (D.card * C) := by
    calc
      _ ≤ (G.card : ℝ) * ((∑ z ∈ G, w z ^ 2) * Y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul (by exact_mod_cast card) hi (by positivity) (by positivity)
  calc
    _ ≤ ((∑ z ∈ G, w z) * L)^2 * Y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) low 2) (Nat.cast_nonneg _)
    _ = ((∑ z ∈ G, w z)^2 * Y) * (L : ℝ)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right total (sq_nonneg (L : ℝ))).trans_eq (by ring)

end Erdos1110

end FrontMass

section FrontFourier

/-!
# Obtaining a native supply from the same finite Fourier laws

The total Fourier energy controls the collision count. At each fixed
native precision the forbidden Fourier coefficients vanish, so all
subclasses of a given coarse residue have equal probability. Only
one such coarse residue needs to attain at least the average.
-/

namespace Erdos1110

open Finset Filter ZMod
open scoped Classical

namespace GridLaw

variable {α : Type*} {P : GridLaw α} {X : α → ℕ} {M A R : ℕ} [NeZero M] [NeZero R]

theorem KillsNonNative.eq_of_modEq (h : P.KillsNonNative X M A)
    {x y : ℕ} (hxy : x ≡ y [MOD A]) :
    P.law M X (x : ZMod M) = P.law M X (y : ZMod M) := by
  have hf : dft.symm (dft (P.law M X)) (x : ZMod M) =
      dft.symm (dft (P.law M X)) (y : ZMod M) := by
    rw [invDFT_apply, invDFT_apply]
    apply congrArg ((M : ℂ)⁻¹ • ·)
    refine sum_congr rfl fun k _ => ?_
    by_cases hd : M ∣ A * k.val
    · have heq : k * (x : ZMod M) = k * (y : ZMod M) := by
        have hk := (hxy.mul_left' k.val).of_dvd (show M ∣ k.val * A by rw [mul_comm]; exact hd)
        simpa only [Nat.cast_mul, natCast_zmod_val] using
          (ZMod.natCast_eq_natCast_iff _ _ M).mpr hk
      rw [heq]
    · rw [h k hd, smul_zero, smul_zero]
  simpa using hf

/-- The largest atom at level M yields the whole required class.
No global consistency of the class across scales is needed. -/
theorem KillsNonNative.heavy_class (h : P.KillsNonNative X M A) :
    ∃ c : ℕ, ∀ x : ℕ, x ≡ c [MOD A] → 1 ≤ ‖P.law M X (x : ZMod M)‖ * M := by
  obtain ⟨z, _, hz⟩ := exists_max_image univ (fun w => ‖P.law M X w‖) univ_nonempty
  refine ⟨z.val, fun x hx => ?_⟩
  rw [h.eq_of_modEq hx, natCast_zmod_val]
  calc
    _ = ∑ w, ‖P.law M X w‖ := (P.law_tv X).symm
    _ ≤ ∑ _w : ZMod M, ‖P.law M X z‖ := sum_le_sum hz
    _ = _ := by simp [ZMod.card, mul_comm]

noncomputable def atom (P : GridLaw α) (X : α → ℕ) (n : ℕ) : ℝ :=
  ∑ a ∈ P.outcomes.filter (fun a => X a = n), P.wt a

theorem atom_nonneg (P : GridLaw α) (X : α → ℕ) (n : ℕ) : 0 ≤ P.atom X n :=
  sum_nonneg fun _ ha => P.nonneg _ (mem_filter.mp ha).1

omit [NeZero M] in
theorem norm_law_residue (P : GridLaw α) (X : α → ℕ) (x : ℕ) :
    ‖P.law M X (x : ZMod M)‖ =
      ∑ a ∈ P.outcomes.filter (fun a => X a ≡ x [MOD M]), P.wt a := by
  unfold law
  simp only [ZMod.natCast_eq_natCast_iff, ← sum_filter, Complex.norm_real]
  exact Real.norm_of_nonneg (sum_nonneg fun a ha => P.nonneg a (mem_filter.mp ha).1)

omit [NeZero M] in
theorem atom_residue_sum (P : GridLaw α) (X : α → ℕ) (T : Finset ℕ)
    (hs : ∀ a ∈ P.outcomes, X a ∈ T) (x : ℕ) :
    (∑ n ∈ T.filter (fun n => n ≡ x [MOD M]), P.atom X n) =
      ‖P.law M X (x : ZMod M)‖ := by
  rw [norm_law_residue]
  have hm (a) (ha : a ∈ P.outcomes.filter (fun a => X a ≡ x [MOD M])) :
      X a ∈ T.filter (fun n => n ≡ x [MOD M]) :=
    mem_filter.mpr ⟨hs a (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  rw [← sum_fiberwise_of_maps_to hm P.wt]
  refine sum_congr rfl fun n hn => ?_
  unfold atom
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ (mem_filter.mp hn).2⟩, h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

theorem atomic_energy (P : GridLaw α) (X : α → ℕ) (T : Finset ℕ)
    (hs : ∀ a ∈ P.outcomes, X a ∈ T) {Y : ℕ}
    (hT : ∀ n ∈ T, n ≤ Y) (hY : Y < M) :
    (∑ n ∈ T, P.atom X n ^ 2) * Y ≤ ∑ k, ‖dft (P.law M X) k‖ ^ 2 := by
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod M)) (T : Set ℕ) := by
    intro n hn m hm h
    exact ((ZMod.natCast_eq_natCast_iff _ _ M).mp h).eq_of_lt_of_lt
      ((hT _ hn).trans_lt hY) ((hT _ hm).trans_lt hY)
  have heq (n : ℕ) (hn : n ∈ T) : P.atom X n = ‖P.law M X (n : ZMod M)‖ := by
    rw [norm_law_residue]
    unfold atom
    refine sum_congr (filter_congr fun a ha => ?_) fun _ _ => rfl
    exact ⟨fun he => he ▸ Nat.ModEq.rfl, fun he =>
      he.eq_of_lt_of_lt ((hT _ (hs a ha)).trans_lt hY) ((hT _ hn).trans_lt hY)⟩
  have hsum : (∑ n ∈ T, P.atom X n ^ 2) ≤ ∑ z, ‖P.law M X z‖^2 := by
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := T.image (fun n : ℕ => (n : ZMod M)))
        (fun _ => sq_nonneg _))
    rw [sum_image hinj]
    exact le_of_eq (sum_congr rfl fun n hn => by rw [heq n hn])
  rw [fourierEnergy, mul_comm]
  exact mul_le_mul (Nat.cast_le.mpr hY.le) hsum
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem energy_of_major_arcs (P : GridLaw α) (X : α → ℕ) {D K : ℕ} {e : ℝ}
    (ht : (∑ k ∈ (majorArcs M D K)ᶜ, ‖dft (P.law M X) k‖^2) ≤ e^2) :
    (∑ k, ‖dft (P.law M X) k‖^2) ≤ (D : ℝ) * (2 * K + 1) + e^2 := by
  rw [← sum_add_sum_compl (majorArcs M D K)]
  refine add_le_add ?_ ht
  calc
    _ ≤ ∑ _k ∈ majorArcs M D K, (1 : ℝ) :=
      sum_le_sum fun k _ => pow_le_one₀ (norm_nonneg _) (P.dft_norm_le X k)
    _ = ((majorArcs M D K).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_majorArcs_le M D K

end GridLaw

/-- A uniform total-energy estimate at the ordinary scale, plus the native
Fourier zeros at each fixed depth. The physical laws may depend on both. -/
def GridSupply (p q r : ℕ) [NeZero p] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ᶠ Y : ℕ in atTop,
    ∃ (α : Type) (P : GridLaw α) (X : α → ℕ) (M : ℕ) (_ : NeZero M),
      Y < M ∧ (∀ a ∈ P.outcomes, X a ∈ Icc 1 Y ∧ Representable p q (X a)) ∧
      (∑ j, ‖dft (P.law M X) j‖^2) ≤ C ∧ P.KillsNonNative X (p^(r+k)) (p^r)

theorem GridSupply.nativeSupply {p q r : ℕ} [NeZero p] (h : GridSupply p q r) :
    NativeSupply p q r := by
  obtain ⟨C,hC,avail⟩ := h
  refine ⟨C,hC,fun k hk => ?_⟩
  filter_upwards [avail k hk] with Y hY
  obtain ⟨α,P,X,M,inst,hYM,supp,bound,kill⟩ := hY
  let : NeZero M := inst
  let T := (Icc 1 Y).filter (Representable p q)
  have hs (a) (ha : a ∈ P.outcomes) : X a ∈ T := mem_filter.mpr (supp a ha)
  obtain ⟨c,hc⟩ := kill.heavy_class
  refine ⟨c,P.atom X,fun n _ => P.atom_nonneg X n,
    (P.atomic_energy X T hs (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).2) hYM).trans bound,
    ?_⟩
  intro x hx
  rw [P.atom_residue_sum X T hs x]
  exact hc x hx

end Erdos1110

end FrontFourier

section FrontDigits

/-!
# A bounded front for the allowed residues

We retain just one class modulo P = p^r, even when the original law is
uniform on a larger set of classes. The front therefore only needs to
hit the allowed classes modulo P². The four original tables cover all
units, hence work for any restriction to allowed units.
-/

namespace Erdos1110

variable {p q r : ℕ}

/-- One physical rectangle of height r for each allowed residue modulo p^(2r).
Widths and representatives are allowed to depend on the residue. -/
def FrontBasis (p q r : ℕ) : Prop :=
  ∀ x : Fin (p^r * p^r), Allowed p q x.val →
    ∃ d w : ℕ, BoxRep p q r w d ∧ d % (p^r * p^r) = x.val

private theorem power_front {m : ℕ}
    (table : ∀ x : Fin (p*p), Nat.Coprime x.val p →
      ∃ g : Fin m, q^g.val % (p*p) = x.val) : FrontBasis p q 1 := by
  unfold FrontBasis
  rw [pow_one]
  intro x hx
  obtain ⟨g, hg⟩ := table x hx.1
  refine ⟨q^g.val, g.val+1, ?_, hg⟩
  simpa using BoxRep.single (p := p) (q := q) Nat.zero_lt_one (Nat.lt_succ_self g.val)

theorem frontBasis35 : FrontBasis 3 5 1 :=
  power_front (m := 6) (by decide +kernel)

theorem frontBasis53 : FrontBasis 5 3 1 :=
  power_front (m := 20) (by decide +kernel)

set_option maxHeartbeats 800000 in
theorem frontBasis92 : FrontBasis 9 2 1 :=
  power_front (m := 54) (by decide +kernel)

private theorem bit_front (b : ℕ) : BoxRep 2 9 1 1 (b % 2) := by
  rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb
  · rw [hb]
    exact BoxRep.zero _ _ _ _
  · rw [hb]
    exact BoxRep.one _ _

set_option maxHeartbeats 800000 in
theorem frontBasis29 : FrontBasis 2 9 3 := by
  have table : ∀ x : Fin 64, Nat.Coprime x.val 2 → ∃ z : Fin 32,
      (2 * (2 * (z.val / 16 % 2) + 9 * (z.val / 8 % 2)) + 9^2 * 9^(z.val % 8)) % 64 =
        x.val := by decide +kernel
  intro x hx
  obtain ⟨z, hz⟩ := table x hx.1
  have bits := (bit_front (z.val / 16)).join (bit_front (z.val / 8))
    (by decide) (by decide) (by decide)
  have digit : BoxRep 2 9 1 (z.val % 8 + 1) (9^(z.val % 8)) := by
    simpa using BoxRep.single (p := 2) (q := 9) Nat.zero_lt_one (Nat.lt_succ_self (z.val % 8))
  exact ⟨_, _, bits.join digit (by decide) (by decide) (by decide), hz⟩

end Erdos1110

end FrontDigits

section FrontArithmetic

/-! Elementary congruences for spreading one native class over allowed classes. -/

namespace Erdos1110

private theorem solve_front_congruence {a m : ℕ} (ha : Nat.Coprime a m)
    (hm : 1 < m) (s t : ℕ) : ∃ x : ℕ, a * x + t ≡ s [MOD m] := by
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha hm
  have h₁ : a * b ≡ 1 [MOD m] := hb.trans (Nat.mod_eq_of_lt hm).symm
  have ht : t ≤ s + m*t :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < m)) (Nat.le_add_left _ _)
  refine ⟨b * (s + m*t - t), ?_⟩
  rw [← mul_assoc]
  apply ((h₁.mul_right _).add_right _).trans
  rw [one_mul, Nat.sub_add_cancel ht, add_comm]
  exact Nat.ModEq.modulus_mul_add

private theorem shift_front_congruence {a b m : ℕ} (h : a ≡ b [MOD m])
    (hm : 0 < m) {z : ℕ} (hz : 0 < z) : ∃ e : ℕ, a + m * e ≡ b [MOD z] := by
  let y := m * (z * a) + b
  have hy : y ≡ b [MOD m] := Nat.ModEq.modulus_mul_add
  have h' : y ≡ b [MOD z] := by
    unfold y
    rw [mul_left_comm]
    exact Nat.ModEq.modulus_mul_add
  have hle : a ≤ y :=
    le_trans (Nat.le_mul_of_pos_left _ hz) <|
      le_trans (Nat.le_mul_of_pos_left _ hm) (Nat.le_add_right _ _)
  obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' hle).mp (h.trans hy.symm)
  exact ⟨e, by rw [← he, Nat.add_sub_of_le hle]; exact h'⟩

private theorem allowed_of_solve_front {s p q m j x t : ℕ} (hc : Nat.Coprime p q)
    (hs : Allowed p q s) (hpm : p ∣ m) (hpt : p ∣ t)
    (h : q^j * x + t ≡ s [MOD m]) : Allowed p q x := by
  have h' : q^j * x ≡ s [MOD p] := by
    apply Nat.ModEq.trans _ (h.of_dvd hpm)
    simpa only [add_zero] using hpt.zero_modEq_nat.add_left (q^j * x)
  exact (Allowed.mul_pow_iff hc j x).mp ((Allowed.congr h').mpr hs)

/-- Choose a front digit and one input class that maps to the requested
rotated residue. The depth r+k is deliberately redundant. -/
theorem front_preimage {p q r k : ℕ} (hp : 1 < p) (hc : Nat.Coprime p q)
    (hr : 1 ≤ r) (hk : 1 ≤ k)
    (D : Finset ℕ)
    (cover : ∀ x : ℕ, Allowed p q x → ∃ d ∈ D, d ≡ x [MOD p^r * p^r])
    (j b c s : ℕ) (hs : Allowed p q s) :
    ∃ d ∈ D, ∃ x : ℕ, x ≡ c [MOD p^r] ∧
      ∀ n : ℕ, n ≡ x [MOD p^(r+k)] → q^b * (p^r * n + q^j * d) ≡ s [MOD p^k] := by
  have hP := Nat.one_lt_pow (by omega : r ≠ 0) hp
  have hM := Nat.one_lt_pow (by omega : k ≠ 0) hp
  have hdP : p ∣ p^r := dvd_pow_self _ (by omega)
  have hdM : p ∣ p^k := dvd_pow_self _ (by omega)
  obtain ⟨t, ht⟩ := solve_front_congruence (hc.symm.pow b k) hM s 0
  have htc := allowed_of_solve_front hc hs hdM (dvd_zero p) ht
  rw [add_zero] at ht
  have hT : 1 < p^r * p^r := hP.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have hcp : Nat.Coprime (q^j) (p^r * p^r) :=
    Nat.coprime_mul_iff_right.mpr ⟨hc.symm.pow j r, hc.symm.pow j r⟩
  obtain ⟨u, hu⟩ := solve_front_congruence hcp hT t (p^r * c)
  have huc := allowed_of_solve_front hc htc (dvd_mul_of_dvd_left hdP _)
    (dvd_mul_of_dvd_left hdP _) hu
  obtain ⟨d, hd, hd'⟩ := cover u huc
  have ht' := ((hd'.mul_left (q^j)).add_right (p^r*c)).trans hu
  obtain ⟨e, he⟩ := shift_front_congruence ht' (by omega) (show 0 < p^k by omega)
  refine ⟨d, hd, p^r*e+c, Nat.ModEq.modulus_mul_add, ?_⟩
  intro n hn
  have hnk := hn.of_dvd (pow_dvd_pow p (show k ≤ r+k by omega))
  apply Nat.ModEq.trans _ ht
  apply Nat.ModEq.mul_left
  apply ((hnk.mul_left _).add_right _).trans
  rw [show p^r * (p^r * e + c) + q^j * d =
      q^j * d + p^r * c + p^r * p^r * e by ring]
  exact he

end Erdos1110

end FrontArithmetic

section Front

/-!
# A finite front supplies every allowed search residue

For a law at cutoff Y, append a front d beyond its last possible
q-exponent. The value is p^r n + q^j d with Y < q^j ≤ qY. We choose
the front for a desired output class before applying the collision bound.
-/

open Finset Filter
open scoped Classical

namespace Erdos1110

variable {p q r : ℕ}

theorem FrontBasis.digits (basis : FrontBasis p q r) (hp : 1 < p) (hr : 1 ≤ r) :
    ∃ D : Finset ℕ, D.Nonempty ∧
      (∀ d ∈ D, ∃ w : ℕ, BoxRep p q r w d) ∧
      ∀ x : ℕ, Allowed p q x → ∃ d ∈ D, d ≡ x [MOD p^r * p^r] := by
  let M := p^r * p^r
  have hM : 0 < M := by unfold M; positivity
  have hpm : p ∣ M := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : r ≠ 0)) _
  have h (x : Fin M) :
      ∃ d, (∃ w : ℕ, BoxRep p q r w d) ∧ (Allowed p q x.val → d % M = x.val) := by
    by_cases hc : Allowed p q x.val
    · obtain ⟨d,w,hd,he⟩ := basis x hc
      exact ⟨d, ⟨w,hd⟩, fun _ => he⟩
    · exact ⟨0, ⟨0, BoxRep.zero _ _ _ _⟩, fun hx => (hc hx).elim⟩
  let f (x : Fin M) := Classical.choose (h x)
  refine ⟨univ.image f, ⟨f ⟨0,hM⟩, mem_image_of_mem _ (mem_univ _)⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd
    exact (Classical.choose_spec (h x)).1
  · intro x hx
    let u : Fin M := ⟨x % M, Nat.mod_lt _ hM⟩
    have hc : Allowed p q u.val := (Allowed.congr ((Nat.mod_modEq x M).of_dvd hpm)).mpr hx
    exact ⟨f u, mem_image_of_mem _ (mem_univ _), (Classical.choose_spec (h u)).2 hc⟩

private theorem front_ratio {s m v d B Y Z P : ℕ} {C : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hB : 0 < B) (hP : 0 < P) (hm : 0 < m)
    (hZ : Z ≤ 2 * B * Y)
    (h : (s : ℝ)^2 * Y ≤ v * (d : ℝ)^2 * C * ((P*m : ℕ) : ℝ)^2) :
    ((s : ℝ) / m)^2 * Z / (2 * B * (P : ℝ)^2 * (d : ℝ)^2 * C) ≤ v := by
  rw [div_le_iff₀ (by positivity), div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (s : ℝ)^2 * (2 * B * (Y : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hZ) (sq_nonneg _)
    _ = (s : ℝ)^2 * Y * (2 * B) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2 * B)).trans_eq
      (by rw [Nat.cast_mul]; ring)

/-- The quantitative bridge from one native class to every residual set.
No limiting probability space is used. -/
theorem NativeSupply.pivotSupply (supply : NativeSupply p q r)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hr : 1 ≤ r) (basis : FrontBasis p q r) : PivotSupply p q := by
  obtain ⟨D, hD, phys, cover⟩ := basis.digits hp hr
  obtain ⟨C, hC, hav⟩ := supply
  let B := p^r + q * D.sup id
  have hB : 0 < B := by unfold B; positivity
  have hd : 0 < D.card := card_pos.mpr hD
  refine ⟨2 * B * ((p^r : ℕ) : ℝ)^2 * (D.card : ℝ)^2 * C, by positivity, ?_⟩
  intro k hk
  filter_upwards [(Nat.tendsto_div_const_atTop hB.ne').eventually (hav k hk),
      eventually_ge_atTop B] with Z h hz
  let Y := Z / B
  have hY : 0 < Y := Nat.div_pos hz hB
  have hz' : Z ≤ 2 * B * Y := by
    have h1 := Nat.mod_add_div Z B
    have h2 := Nat.mod_lt Z hB
    have h3 := Nat.le_mul_of_pos_right B hY
    rw [mul_assoc, two_mul]
    change Z % B + B * Y = Z at h1
    omega
  let j := (Nat.log q Y).succ
  have hj : Y < q^j := Nat.lt_pow_succ_log_self hq Y
  have hj' : q^j ≤ Y * q := by
    rw [show j = Nat.log q Y + 1 by rfl, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self q hY.ne')
  let T := (Icc 1 Y).filter (Representable p q)
  obtain ⟨c, μ, nonneg, energy, mass⟩ := h
  intro b S hs
  let tag (v : ℕ) := q^b * v % p^k
  let V := (Icc 1 Z).filter fun v => Representable p q v ∧ tag v ∈ S
  let f (z : ℕ × ℕ) := p^r * z.2 + q^j * z.1
  have inj (d : ℕ) : Function.Injective (fun n => f (d,n)) := by
    intro n m he
    exact Nat.mul_left_cancel (by positivity : 0 < p^r) (Nat.add_right_cancel he)
  have maps (z) (hz₁ : z ∈ D ×ˢ T) (hz₂ : tag (f z) ∈ S) : f z ∈ V := by
    obtain ⟨d,n⟩ := z
    obtain ⟨hd',hn⟩ := mem_product.mp hz₁
    obtain ⟨hi,hrn⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    obtain ⟨w,hw⟩ := phys d hd'
    have hbox := hrn.box hp hq (Nat.lt_pow_self hp) (hu.trans_lt hj)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, (hbox.join hw hp hq hc).representable, hz₂⟩
    · change 0 < p^r * n + q^j * d
      have : 0 < n := hl
      positivity
    · have hsup : d ≤ D.sup id := Finset.le_sup (f := id) hd'
      calc
        _ ≤ p^r * Y + Y * q * D.sup id :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul hj' hsup)
        _ = Y * B := by unfold B; ring
        _ ≤ Z := Nat.div_mul_le_self _ _
  apply front_ratio hC hd hB (by positivity) (by positivity) hz'
  rw [← pow_add]
  apply front_count D T V S μ f tag nonneg energy inj maps
  intro s hs'
  obtain ⟨hlt, hs''⟩ := hs s hs'
  obtain ⟨d,hd',x,hx,ht⟩ := front_preimage hp hc hr hk D cover j b c s hs''
  refine ⟨d,hd',T.filter (fun n => n ≡ x [MOD p^(r+k)]), filter_subset _ _,
    mass x hx, ?_⟩
  intro n hn
  exact (show (q^b * (p^r * n + q^j * d)) % p^k = s % p^k from
    ht n (mem_filter.mp hn).2).trans (Nat.mod_eq_of_lt hlt)

end Erdos1110

end Front

section Density

/-! Full density on the allowed units by a uniform increase of the lower bound. -/

namespace Erdos1110
open Finset Filter ZMod
open scoped Classical Real

/-- A finite probability law at the cutoff Y. -/
def LocalisedAt (p q Y D K : ℕ) (e : ℝ) : Prop :=
  ∃ (M : ℕ) (_ : NeZero M) (μ : ZMod M → ℂ),
    Y < M ∧ D ∣ M ∧ (∑ x, μ x) = 1 ∧ (∑ x, ‖μ x‖) ≤ 1 ∧
    (∀ x, μ x ≠ 0 → x.val ∈ Icc 1 Y ∧ unitSet p q x.val ∧ Representable p q x.val) ∧
    (∑ k ∈ (majorArcs M D K)ᶜ, ‖dft μ k‖ ^ 2) ≤ e ^ 2

def Localisation (p q : ℕ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ D K : ℕ, Native p q D ∧
    ∀ᶠ Y : ℕ in atTop, LocalisedAt p q Y D K e

variable {p q Y D H K : ℕ} {d e : ℝ}

private theorem cell_error_bound (f : ℕ → ℂ) (g : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hY : 0 < Y) (hD : 0 < D) (hH : 0 < H)
    (eq : ∀ n ∈ Icc 1 Y, f n = (g n : ℂ))
    (lower : ∀ b ∈ range D, ∀ h ∈ range H, -u ≤ ∑ n ∈ arcCell Y D H b h, g n) :
    cellError Y D H f ≤ (∑ n ∈ Icc 1 Y, g n) + D * (H * (2 * u)) := by
  calc
    _ ≤ ∑ b ∈ range D, ∑ h ∈ range H, ((∑ n ∈ arcCell Y D H b h, g n) + 2*u) := by
      refine sum_le_sum fun b hb => sum_le_sum fun h hh => ?_
      have heq : ∑ n ∈ arcCell Y D H b h, f n =
          ∑ n ∈ arcCell Y D H b h, (g n : ℂ) :=
        sum_congr rfl fun n hn => eq n (mem_filter.mp hn).1
      rw [heq, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 := lower b hb h hh
      constructor <;> linarith
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [sum_arcCell _ hY hD hH]

theorem LocalisedAt.discrepancy (loc : LocalisedAt p q Y D K e)
    (he : 0 ≤ e) (h₀ : 0 ≤ d) (h₁ : d ≤ 1)
    (hY : 0 < Y) (hD : 0 < D) (hH : 0 < H) (u : ℝ) (hu : 0 ≤ u)
    (lower : ∀ b ∈ range D, ∀ h ∈ range H,
      -u ≤ ∑ n ∈ arcCell Y D H b h, score p q d n) :
    1 - d ≤ (D : ℝ) * (2 * (K : ℝ) + 1) *
      (((∑ n ∈ Icc 1 Y, score p q d n) + D * (H * (2 * u))) / Y + 2 * π * K / H) + e := by
  obtain ⟨M, inst, μ, hYM, hDM, mass, tv, supp, tail⟩ := loc
  let : NeZero M := inst
  let f (x : ZMod M) : ℂ := if x.val ∈ Icc 1 Y then (score p q d x.val : ℂ) else 0
  have hs (x : ZMod M) (hx : μ x ≠ 0) : f x = ((1 - d : ℝ) : ℂ) := by
    obtain ⟨hi, hu', hr⟩ := supp x hx
    simp only [f, ite_eq_left hi, score, ite_eq_left hu', ite_eq_left hr]
  have hb (x : ZMod M) : ‖f x‖ ≤ 1 := by
    unfold f
    split
    · rw [Complex.norm_real]
      exact score_norm_le_one h₀ h₁ _
    · simp
  have cut (x : ZMod M) (hx : x.val ∉ Icc 1 Y) : f x = 0 := ite_eq_right hx
  have ht := majorArcTransfer μ f _ e he hY hYM hD hDM hH mass tv hs hb cut tail

  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)] at ht
  have eq (n : ℕ) (hn : n ∈ Icc 1 Y) : f n = (score p q d n : ℂ) := by
    simp only [f, val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hYM), ite_eq_left hn]
  have ce := cell_error_bound (fun n => f n) (score p q d) u hu hY hD hH eq lower
  refine ht.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right ce (by positivity)) le_rfl) (by positivity)

/-- For any target error we use one fixed grid of cells. If the old lower bound
is still short of the target, the Fourier estimate forces an excess of order Y. -/
theorem unitFull_of_localisation (loc : Localisation p q) (env : UnitEnvelope p q) :
    UnitFull p q := by
  apply unitFull_of_increment
  intro ε hε
  obtain ⟨D, K, nat, witness⟩ := loc (ε / 4) (by positivity)
  have hD := nat.1
  let A := (D : ℝ) * (2 * (K : ℝ) + 1)
  have hA : 0 < A := by unfold A; positivity
  let c := min ε (ε / (8 * A))
  have hc : 0 < c := by unfold c; positivity
  have hAc : c * (8 * A) ≤ ε := (le_div_iff₀ (by positivity : 0 < 8 * A)).mp
    (min_le_right _ _)
  obtain ⟨H, hH⟩ := exists_nat_gt (2 * π * K / c)
  have hpos : 0 < (H : ℝ) := lt_of_le_of_lt (by positivity) hH
  have hstep : 2 * π * K / H ≤ c := by
    rw [div_le_iff₀ hpos, mul_comm c]
    exact ((div_lt_iff₀ hc).mp hH).le
  have hH' : 0 < H := by exact_mod_cast hpos
  let u := c / ((D : ℝ) * H)
  have hu : 0 < u := by unfold u; positivity
  have hsum : u * (D * (H : ℝ)) = c := div_mul_cancel₀ _ (by positivity)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  intro d hd₀ hd hb
  have hd₁ : d ≤ 1 := by linarith
  apply unitBound_of_eventually

  filter_upwards [witness, env d hd₀ hd₁ hb D H nat hH' u hu, eventually_gt_atTop 0]
    with Y hy lower hY
  have gap : 1 - d ≤ A * (((∑ n ∈ Icc 1 Y, score p q d n) +
      D * (H * (2 * (u * Y)))) / Y + 2 * π * K / H) + ε / 4 :=
    hy.discrepancy (by positivity) hd₀ hd₁ hY hD hH' _ (by positivity) lower
  refine le_trans ?_ (score_shift p q Y d c hc.le)
  by_contra! bad
  have frac : ((∑ n ∈ Icc 1 Y, score p q d n) +
      D * (H * (2 * (u * Y)))) / Y ≤ 3 * c := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Y)]
    linarith only [bad, congrArg (fun x : ℝ => x * Y) hsum]
  have hm := mul_le_mul_of_nonneg_left (add_le_add frac hstep) hA.le
  linarith only [gap, hm, hd, hAc, hε]

end Erdos1110

end Density

section FrontLocalisation

/-!
# Extracting the three uses of the physical law

The same family supplies ordinary Fourier localisation and search
supply in each orientation. Only unit error is needed for the searches.
-/

namespace Erdos1110

open Finset Filter ZMod

variable {p q r s Y D K k : ℕ} {e : ℝ} [NeZero p] [NeZero q]

theorem PhysicalLocalisedAt.localisedAt (h : PhysicalLocalisedAt p q r s Y D K k e) :
    LocalisedAt p q Y D K e := by
  obtain ⟨α, P, X, M, inst, hYM, hDM, hs, tail, _, _⟩ := h
  let : NeZero M := inst
  refine ⟨M, inst, P.law M X, hYM, hDM, P.law_mass X, (P.law_tv X).le, ?_, tail⟩
  intro z hz
  obtain ⟨a, ha, he⟩ := P.law_support_val X hYM (fun a ha => (mem_Icc.mp (hs a ha).1).2) hz
  rw [← he]
  exact hs a ha

theorem PhysicalLocalisation.localisation (h : PhysicalLocalisation p q r s) :
    Localisation p q := by
  intro e he
  obtain ⟨D, K, hd, hdk⟩ := h e he
  exact ⟨D, K, hd, (hdk 1 le_rfl).mono (fun _ hy => hy.localisedAt)⟩

theorem PhysicalLocalisation.swap (h : PhysicalLocalisation p q r s) :
    PhysicalLocalisation q p s r := by
  intro e he
  obtain ⟨D, K, hd, hdk⟩ := h e he
  refine ⟨D, K, by simpa only [Native, mul_comm q p] using hd, ?_⟩
  intro k hk
  filter_upwards [hdk k hk] with Y hy
  obtain ⟨α, P, X, M, inst, hYM, hDM, supp, tail, kp, kq⟩ := hy
  refine ⟨α, P, X, M, inst, hYM, hDM, ?_, tail, kq, kp⟩
  intro a ha
  obtain ⟨hi, hu, hr⟩ := supp a ha
  exact ⟨hi, hu.symm, hr.swap⟩

theorem PhysicalLocalisation.gridSupply (h : PhysicalLocalisation p q r s) :
    GridSupply p q r := by
  obtain ⟨D, K, _, hdk⟩ := h 1 zero_lt_one
  refine ⟨(D : ℝ) * (2 * K + 1) + (1:ℝ)^2, by positivity, ?_⟩
  intro k hk
  filter_upwards [hdk k hk] with Y hy
  obtain ⟨α, P, X, M, inst, hYM, _, supp, tail, kp, _⟩ := hy
  let : NeZero M := inst
  exact ⟨α, P, X, M, inst, hYM, fun a ha => ⟨(supp a ha).1, (supp a ha).2.2⟩,
    P.energy_of_major_arcs X tail, kp⟩

theorem PhysicalLocalisation.pivotSupplyLeft (h : PhysicalLocalisation p q r s)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hr : 1 ≤ r) (basis : FrontBasis p q r) : PivotSupply p q :=
  h.gridSupply.nativeSupply.pivotSupply hp hq hc hr basis

theorem PhysicalLocalisation.pivotSupplyRight (h : PhysicalLocalisation p q r s)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hs : 1 ≤ s) (basis : FrontBasis q p s) : PivotSupply q p :=
  h.swap.pivotSupplyLeft hq hp hc.symm hs basis

end Erdos1110

end FrontLocalisation

section ExtraFrontDigits

/-!
# Six further residue fronts

The indices encode a power and at most two optional singletons. Each
allowed class occurs exactly once. The finite checks verify both the
support and the multiplicity, using only kernel reduction.
-/

namespace Erdos1110

namespace ExtraFront

/-- Frequencies in the list of the first `m` digits, reduced modulo `p^(2*r)`. -/
abbrev Exact (p q r m : ℕ) (digit : ℕ → ℕ) : Prop :=
  ∀ x : Fin (p^r * p^r),
    ((List.range m).map (fun z => digit z % (p^r * p^r))).count x.val =
      if Allowed p q x.val then 1 else 0

theorem Exact.basis {p q r m : ℕ} {digit : ℕ → ℕ} (h : Exact p q r m digit)
    (phys : ∀ z : ℕ, ∃ w : ℕ, BoxRep p q r w (digit z)) : FrontBasis p q r := by
  intro x hx
  have pos : 0 < ((List.range m).map (fun z => digit z % (p^r * p^r))).count x.val := by
    rw [h x, ite_eq_left hx]
    exact Nat.zero_lt_one
  obtain ⟨z, _, hz⟩ := List.mem_map.mp (List.count_pos_iff.mp pos)
  obtain ⟨w, hw⟩ := phys z
  exact ⟨digit z, w, hw, hz⟩

theorem power (p q g : ℕ) : BoxRep p q 1 (g+1) (q^g) := by
  simpa using BoxRep.single (p := p) (q := q) Nat.zero_lt_one (Nat.lt_succ_self g)

theorem bit (p q z : ℕ) : BoxRep p q 1 1 (z % 2) := by
  rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h
  · rw [h]
    exact BoxRep.zero _ _ _ _
  · rw [h]
    exact BoxRep.one _ _

def pair (p q m z : ℕ) : ℕ := p * (z / m % 2) + q * q^(z % m)

theorem pair_box {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (m z : ℕ) : ∃ w : ℕ, BoxRep p q 2 w (pair p q m z) := by
  refine ⟨1 + (z % m + 1), ?_⟩
  simpa only [pair, pow_one] using (bit p q (z / m)).join (power p q (z % m)) hp hq hc

def triple (z : ℕ) : ℕ :=
  4 * (2 * (z / 64 % 2) + 7 * (z / 32 % 2)) + 7^2 * 7^(z % 32)

theorem triple_box (z : ℕ) : ∃ w : ℕ, BoxRep 2 7 4 w (triple z) := by
  have bits := (bit 2 7 (z / 64)).join (bit 2 7 (z / 32)) (by decide) (by decide) (by decide)
  have last := (power 2 7 (z % 32)).mono (h' := 2) (by decide) le_rfl
  exact ⟨_, bits.join last (by decide) (by decide) (by decide)⟩

theorem frequency52 : Exact 5 2 1 20 (fun g => 2^g) := by decide +kernel
theorem frequency72 : Exact 7 2 1 21 (fun g => 2^g) := by decide +kernel
theorem frequency34 : Exact 3 4 1 3 (fun g => 4^g) := by decide +kernel
theorem frequency25 : Exact 2 5 2 8 (pair 2 5 4) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem frequency43 : Exact 4 3 2 128 (pair 4 3 64) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem frequency27 : Exact 2 7 4 128 triple := by decide +kernel

end ExtraFront

open ExtraFront

theorem frontBasis52 : FrontBasis 5 2 1 := frequency52.basis fun g => ⟨_, power 5 2 g⟩
theorem frontBasis72 : FrontBasis 7 2 1 := frequency72.basis fun g => ⟨_, power 7 2 g⟩
theorem frontBasis34 : FrontBasis 3 4 1 := frequency34.basis fun g => ⟨_, power 3 4 g⟩

theorem frontBasis25 : FrontBasis 2 5 2 :=
  frequency25.basis (pair_box (by decide) (by decide) (by decide) 4)

theorem frontBasis43 : FrontBasis 4 3 2 :=
  frequency43.basis (pair_box (by decide) (by decide) (by decide) 64)

theorem frontBasis27 : FrontBasis 2 7 4 := frequency27.basis triple_box

end Erdos1110

end ExtraFrontDigits

section FrontScales

/-!
# Matched even lengths at every sufficiently large cutoff

Writing F and G for the column growth of one short and one tall letter,
and B and D for the corresponding row growth, choose j so that
(G/D)^j ≤ (F/B)^i < (G/D)^(j+1). The jump in j is bounded. This gives
all the required grid and support inequalities with one fixed constant.
-/

namespace Erdos1110

open Finset Filter

private theorem largest_cutoff_below (X : ℕ → ℕ) (hx : ∀ n, n < X n)
    (N Y : ℕ) (h : X N ≤ Y) : ∃ i, N ≤ i ∧ X i ≤ Y ∧ Y < X (i+1) := by
  let T := (range Y).filter fun i => X i ≤ Y
  have hn : N ∈ T := mem_filter.mpr ⟨mem_range.mpr ((hx _).trans_le h), h⟩
  have ht : T.Nonempty := ⟨_, hn⟩
  let i := T.max' ht
  refine ⟨i, T.le_max' N hn, (mem_filter.mp (T.max'_mem ht)).2, ?_⟩
  by_contra! hf
  have hi : i+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr ((hx _).trans_le hf), hf⟩
  exact (Nat.not_succ_le_self i) (T.le_max' _ hi)

/-- An integer grid with bounded overshoot. For later drift estimates
the two terminal ratios also stay within a factor of G. -/
theorem match_grid {B D F G C : ℕ}
    (hB : 0 < B) (hD : 0 < D) (hF : B < F) (hG : D < G) (hC : 0 < C) :
    ∃ S : ℕ, 0 < S ∧ ∀ L : ℕ, ∀ᶠ Y : ℕ in atTop,
      ∃ i j m : ℕ, L ≤ i ∧ L ≤ j ∧ L < m ∧
        G^j * B^i ≤ F^i * D^j ∧ F^i * D^j ≤ G * (G^j * B^i) ∧
        C * (F^i * D^j) ≤ Y ∧ Y < B^i * D^j * m ∧
        m * B^i ≤ S * F^i ∧ m * D^j ≤ S * G^j := by
  let a : ℝ := F / (B : ℝ)
  let b : ℝ := G / (D : ℝ)
  have ha : 1 < a := (one_lt_div (by positivity : (0:ℝ) < B)).mpr (by exact_mod_cast hF)
  have hb : 1 < b := (one_lt_div (by positivity : (0:ℝ) < D)).mpr (by exact_mod_cast hG)
  have hnear (i : ℕ) : ∃ j : ℕ, b^j ≤ a^i ∧ a^i < b^(j+1) :=
    exists_nat_pow_near (one_le_pow₀ ha.le) hb
  choose j hj using hnear
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt a hb
  have inc (i : ℕ) : j (i+1) ≤ j i + (J+1) := by
    have h : b ^ j (i+1) ≤ b ^ (j i + (J+1)) := by
      apply (hj (i+1)).1.trans
      rw [pow_succ, show j i + (J+1) = j i + 1 + J by omega, pow_add]
      exact mul_le_mul (hj i).2.le hJ.le (zero_le_one.trans ha.le)
        (pow_nonneg (zero_le_one.trans hb.le) _)
    exact (pow_le_pow_iff_right₀ hb).mp h
  let K := F * D^(J+1)
  let X (i : ℕ) := C * (F^i * D^(j i))
  have hX (i : ℕ) : i < X i :=
    (Nat.lt_pow_self (show 1 < F by omega)).trans_le
      ((Nat.le_mul_of_pos_right _ (pow_pos hD _)).trans (Nat.le_mul_of_pos_left _ hC))
  have hstep (i : ℕ) : X (i+1) ≤ X i * K := by
    calc
      _ ≤ C * (F^(i+1) * D^(j i + (J+1))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (inc i)))
      _ = _ := by unfold X K; rw [pow_add D (j i), pow_succ F]; ring
  have hg : 0 < G := hD.trans hG
  let R := C*K + 1
  refine ⟨R*G, Nat.mul_pos (Nat.succ_pos _) hg, ?_⟩
  intro L
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (L : ℝ) (b^L)) ha
  let N := n + L
  filter_upwards [eventually_ge_atTop (X N)] with Y hY
  obtain ⟨i, hi, hlow, hhigh⟩ := largest_cutoff_below X hX N Y hY
  have hlarge : max (L : ℝ) (b^L) < a^i :=
    hn.trans_le (pow_le_pow_right₀ ha.le ((Nat.le_add_right _ _).trans hi))
  have hjL : L ≤ j i := by
    have h : b^L < b^(j i + 1) := ((le_max_right _ _).trans_lt hlarge).trans (hj i).2
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hb).mp h)
  have hratio : G^(j i) * B^i ≤ F^i * D^(j i) := by
    have h := (hj i).1
    unfold a b at h
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h
  have hratio' : F^i * D^(j i) ≤ G * (G^(j i) * B^i) := by
    have h := (hj i).2
    unfold a b at h
    rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at h
    calc
      _ ≤ F^i * D^(j i+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (by omega))
      _ ≤ G^(j i+1) * B^i := by exact_mod_cast h.le
      _ = _ := by rw [pow_succ', mul_assoc]
  let U := B^i * D^(j i)
  let m := Y / U + 1
  have hU : 0 < U := by unfold U; positivity
  have hgrid : Y < U * m := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hU).mp (Nat.lt_succ_self _)
  have hm : L < m := by
    have h := (le_max_left _ _).trans_lt hlarge
    unfold a at h
    rw [div_pow, lt_div_iff₀ (by positivity)] at h
    have hL : L * B^i < F^i := by exact_mod_cast h
    have hu : L * U < U * m := by
      unfold U at *
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right hL (pow_pos hD _)).trans_le
        ((Nat.le_mul_of_pos_left _ hC).trans (hlow.trans hgrid.le))
    rw [mul_comm U m] at hu
    exact Nat.lt_of_mul_lt_mul_right hu
  have htop : m * U ≤ R * (F^i * D^(j i)) := by
    have hu : U ≤ F^i * D^(j i) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hF.le _)
    have hh : Y ≤ C * K * (F^i * D^(j i)) :=
      (hhigh.le.trans (hstep i)).trans_eq (by unfold X; ring)
    unfold m R
    rw [Nat.succ_mul, Nat.succ_mul (C*K)]
    exact Nat.add_le_add ((Nat.div_mul_le_self _ _).trans hh) hu
  refine ⟨i, j i, m, (Nat.le_add_left _ _).trans hi, hjL, hm, hratio, hratio', hlow, hgrid, ?_, ?_⟩
  · have h : m * B^i ≤ R * F^i := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hD (j i))
      rw [mul_assoc, mul_assoc]
      exact htop
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hg))
  · have h := htop.trans (Nat.mul_le_mul_left R hratio')
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hB i)
    unfold U at h
    exact (show m * D^(j i) * B^i = m * (B^i * D^(j i)) by ring).le.trans
      (h.trans_eq (by ring))

/-- Specialisation to even word lengths. H and G are the total heights
of a short and a tall letter in each wing. -/
theorem matched_even_scales {p q w v H G : ℕ}
    (hp : 1 < p) (hq : 1 < q) (_hw : 0 < w) (_hv : 0 < v)
    (h₁ : q^(w*2) < p^H) (h₂ : p^(v*2) < q^G) :
    ∃ S : ℕ, 0 < S ∧ ∀ L : ℕ, ∀ᶠ Y : ℕ in atTop,
      ∃ i j m : ℕ, L ≤ i ∧ L ≤ j ∧ L < m ∧
        p^(v*(2*j)) * (p^(H*i) * (q^w+1)) +
          q^(w*(2*i)) * (q^(G*j) * (p^v+1)) ≤ Y ∧
        Y < q^(w*(2*i)) * p^(v*(2*j)) * m ∧
        m * q^(w*(2*i)) ≤ S * p^(H*i) ∧ m * p^(v*(2*j)) ≤ S * q^(G*j) := by
  let C := (q^w + 1) + (p^v + 1)
  obtain ⟨S,hS,all⟩ := match_grid (by positivity) (by positivity) h₁ h₂
    (show 0 < C by unfold C; positivity)
  refine ⟨S,hS,fun L => ?_⟩
  filter_upwards [all L] with Y hy
  obtain ⟨i,j,m,hi,hj,hm,hlo,_,hY,hg,hx,hy'⟩ := hy
  have hleft : (q^(w*2))^i = q^(w*(2*i)) := by rw [← pow_mul, mul_assoc]
  have hright : (p^(v*2))^j = p^(v*(2*j)) := by rw [← pow_mul, mul_assoc]
  simp only [hleft, hright, ← pow_mul p H i, ← pow_mul q G j] at hlo hY hg hx hy'
  refine ⟨i, j, m, hi, hj, hm, ?_, hg, hx, hy'⟩
  apply le_trans _ hY
  calc
    _ = (q^w + 1) * (p^(H*i) * p^(v*(2*j))) +
        (p^v + 1) * (q^(G*j) * q^(w*(2*i))) := by ring
    _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_left (p^v + 1) hlo) _).trans_eq
      (by unfold C; ring)

end Erdos1110

end FrontScales

section FrontMatched

/-!
# From the even finite grids to all cutoffs

The comparison constant is chosen once, before the tolerance. For each
tolerance the major frequencies are chosen before the native depths.
-/

namespace Erdos1110

open Filter

theorem physicalLocalisation_of_matched_scales
    {p q r s w v H G : ℕ} [NeZero p] [NeZero q]
    (hp : 1 < p) (hq : 1 < q) (hw : 0 < w) (hv : 0 < v)
    (h₁ : q^(w*2) < p^H) (h₂ : p^(v*2) < q^G)
    (build : ∀ S : ℕ, 0 < S → ∀ e : ℝ, 0 < e → ∃ D K : ℕ, Native p q D ∧
      ∀ k : ℕ, 1 ≤ k → ∃ L : ℕ, ∀ i j m Y : ℕ, L ≤ i → L ≤ j → L < m →
        p^(v*(2*j)) * (p^(H*i) * (q^w+1)) +
          q^(w*(2*i)) * (q^(G*j) * (p^v+1)) ≤ Y →
        Y < q^(w*(2*i)) * p^(v*(2*j)) * m →
        m * q^(w*(2*i)) ≤ S * p^(H*i) → m * p^(v*(2*j)) ≤ S * q^(G*j) →
        PhysicalLocalisedAt p q r s Y D K k e) :
    PhysicalLocalisation p q r s := by
  obtain ⟨S,hS,scales⟩ := matched_even_scales hp hq hw hv h₁ h₂
  intro e he
  obtain ⟨D,K,hd,h⟩ := build S hS e he
  refine ⟨D,K,hd,fun k hk => ?_⟩
  obtain ⟨L,hL⟩ := h k hk
  filter_upwards [scales L] with Y hY
  obtain ⟨i,j,m,hi,hj,hm,hb,hg,hx,hy⟩ := hY
  exact hL i j m Y hi hj hm hb hg hx hy

end Erdos1110

end FrontMatched
