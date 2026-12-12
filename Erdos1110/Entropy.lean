module

public import Erdos1110.Antichains
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section AntichainEntropy

/-!
# Entropy of finite observations

The sample is a nonempty finite set with uniform weights. Arbitrary
multiplicities are encoded by using different sample points with the same
observation. Conditioning on any history simply restricts the sample.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110.Native

variable {Ω A B C D : Type} {s : Finset Ω} {x : Ω}
  {X : Ω → A} {Y : Ω → B} {Z : Ω → C} {W : Ω → D}

def avg (s : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

def cell (s : Finset Ω) (X : Ω → A) (x : Ω) : Finset Ω :=
  s.filter (fun y => X y = X x)

def mass (s : Finset Ω) (X : Ω → A) (a : A) : ℝ :=
  ((s.filter fun x => X x = a).card : ℝ) / s.card

def H (s : Finset Ω) (X : Ω → A) : ℝ :=
  avg s fun x => -log (mass s X (X x))

def pair (X : Ω → A) (Y : Ω → B) (x : Ω) := (X x, Y x)

def cond (s : Finset Ω) (X : Ω → A) (Y : Ω → B) : ℝ := H s (pair X Y) - H s Y

def info (s : Finset Ω) (X : Ω → A) (Y : Ω → B) : ℝ := H s X + H s Y - H s (pair X Y)

def refines (s : Finset Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, X x = X y → Y x = Y y

def same (s : Finset Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, X x = X y ↔ Y x = Y y

section Average

variable {f g : Ω → ℝ}

theorem avg_congr (h : ∀ x ∈ s, f x = g x) : avg s f = avg s g := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_mono (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_const (hs : s.Nonempty) (a : ℝ) : avg s (fun _ => a) = a := by
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [avg, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ a hp]

theorem avg_add (s : Finset Ω) (f g : Ω → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

theorem avg_sub (s : Finset Ω) (f g : Ω → ℝ) :
    avg s (fun x => f x - g x) = avg s f - avg s g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_mul (s : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    avg s (fun x => c * f x) = c * avg s f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

theorem avg_nonneg (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg hf) (by positivity)

theorem avg_le (hs : s.Nonempty) {b : ℝ} (h : ∀ x ∈ s, f x ≤ b) : avg s f ≤ b :=
  (avg_mono (g := fun _ => b) h).trans_eq (avg_const hs b)

theorem le_avg (hs : s.Nonempty) {a : ℝ} (h : ∀ x ∈ s, a ≤ f x) : a ≤ avg s f :=
  (avg_const hs a).symm.trans_le (avg_mono h)

end Average

@[simp] theorem mem_cell {y : Ω} : y ∈ cell s X x ↔ y ∈ s ∧ X y = X x := by
  simp [cell]

theorem self_mem_cell (hx : x ∈ s) (X : Ω → A) : x ∈ cell s X x :=
  mem_cell.mpr ⟨hx, rfl⟩

theorem cell_nonempty (hx : x ∈ s) (X : Ω → A) : (cell s X x).Nonempty :=
  ⟨x, self_mem_cell hx X⟩

theorem cell_subset (s : Finset Ω) (X : Ω → A) (x : Ω) : cell s X x ⊆ s :=
  filter_subset _ _

theorem cell_eq {y : Ω} (h : X x = X y) : cell s X x = cell s X y := by
  simp only [cell, h]

theorem cell_pair (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (x : Ω) :
    cell s (pair X Y) x = cell (cell s Y x) X x := by
  ext z
  simp [pair, and_assoc, and_comm]

theorem avg_cell (s : Finset Ω) (X : Ω → A) (f : Ω → ℝ) :
    avg s (fun x => avg (cell s X x) f) = avg s f := by
  suffices (∑ x ∈ s, avg (cell s X x) f) = ∑ x ∈ s, f x by
    exact congrArg (· / (s.card : ℝ)) this
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, if X x = X y then f y / (cell s X y).card else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [avg, sum_div, cell, sum_filter]
      apply sum_congr rfl
      intro y hy
      by_cases h : X x = X y
      · simp [h, cell]
      · simp [h, Ne.symm h]
    _ = ∑ y ∈ s, f y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      have hp : ((cell s X y).card : ℝ) ≠ 0 :=
        by exact_mod_cast (cell_nonempty hy X).card_pos.ne'
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hp

theorem mass_nonneg (s : Finset Ω) (X : Ω → A) (a : A) : 0 ≤ mass s X a := by
  unfold mass
  positivity

theorem mass_pos (hx : x ∈ s) (X : Ω → A) : 0 < mass s X (X x) := by
  have hs := card_pos.mpr (show s.Nonempty from ⟨x, hx⟩)
  have hc := (cell_nonempty hx X).card_pos
  change 0 < ((cell s X x).card : ℝ) / (s.card : ℝ)
  positivity

theorem mass_le_one (s : Finset Ω) (X : Ω → A) (a : A) : mass s X a ≤ 1 := by
  unfold mass
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_le_card (filter_subset _ _)

theorem mass_self (s : Finset Ω) (X : Ω → A) (x : Ω) :
    mass s X (X x) = ((cell s X x).card : ℝ) / s.card := rfl

theorem mass_pair (hx : x ∈ s) (X : Ω → A) (Y : Ω → B) :
    mass s (pair X Y) (pair X Y x) =
      mass (cell s Y x) X (X x) * mass s Y (Y x) := by
  rw [mass_self, mass_self, mass_self, cell_pair]
  have hp : ((cell s Y x).card : ℝ) ≠ 0 :=
    by exact_mod_cast (cell_nonempty hx Y).card_pos.ne'
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp]

theorem H_nonneg (s : Finset Ω) (X : Ω → A) : 0 ≤ H s X :=
  avg_nonneg fun _ hx => neg_nonneg.mpr (Real.log_nonpos
    (mass_pos hx X).le (mass_le_one _ _ _))

theorem H_const (s : Finset Ω) (a : A) : H s (fun _ => a) = 0 := by
  by_cases hs : s.Nonempty
  · have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simp [H, mass, hp, avg]
  · simp [not_nonempty_iff_eq_empty.mp hs, H, avg]

theorem H_eq (h : same s X Y) : H s X = H s Y := by
  apply avg_congr
  intro x hx
  have he : cell s X x = cell s Y x := by
    exact filter_congr fun z hz => h z hz x hx
  rw [mass_self, mass_self, he]

theorem H_mono (h : refines s X Y) : H s Y ≤ H s X := by
  apply avg_mono
  intro x hx
  apply neg_le_neg
  apply Real.log_le_log (mass_pos hx X)
  rw [mass_self, mass_self]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  exact mem_cell.mpr ⟨(mem_cell.mp hy).1, h y (mem_cell.mp hy).1 x hx (mem_cell.mp hy).2⟩

theorem H_injective (hs : s.Nonempty) (hi : Set.InjOn X (s : Set Ω)) :
    H s X = log (s.card : ℝ) := by
  rw [H, ← avg_const hs (log (s.card : ℝ))]
  apply avg_congr
  intro x hx
  have he : cell s X x = {x} := by
    ext y
    simp only [mem_cell, mem_singleton]
    exact ⟨fun h => hi h.1 hx h.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
  rw [mass_self, he, card_singleton]
  simp

theorem cond_eq_avg (s : Finset Ω) (X : Ω → A) (Y : Ω → B) :
    cond s X Y = avg s (fun x => H (cell s Y x) X) := by
  let f (x : Ω) := -log (mass (cell s Y x) X (X x))
  have eq : avg s (fun x => H (cell s Y x) X) = avg s f := by
    rw [← avg_cell s Y f]
    refine avg_congr fun x hx => avg_congr fun y hy => ?_
    unfold f
    rw [cell_eq (s := s) (mem_cell.mp hy).2]
  rw [eq, cond, H, H, ← avg_sub]
  apply avg_congr
  intro x hx
  rw [mass_pair hx, Real.log_mul (mass_pos (self_mem_cell hx Y) X).ne' (mass_pos hx Y).ne']
  unfold f
  ring

section Sums

variable {u : Finset A} {v : Finset B}

/-- Change from averaging samples to summing over the observation alphabet. -/
theorem avg_by (hu : ∀ x ∈ s, X x ∈ u) (f : A → ℝ) :
    avg s (fun x => f (X x)) = ∑ a ∈ u, mass s X a * f a := by
  have hm : (s : Set Ω).MapsTo X (u : Set A) := fun {x} hx => hu x hx
  unfold avg
  rw [← sum_fiberwise_of_maps_to hm, sum_div]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_congr rfl (g := fun _ => f a) (fun x hx => congrArg f (mem_filter.mp hx).2),
    sum_const, nsmul_eq_mul, mass, div_mul_eq_mul_div]

theorem mass_sum (hs : s.Nonempty) (hu : ∀ x ∈ s, X x ∈ u) :
    ∑ a ∈ u, mass s X a = 1 := by
  simpa [avg_const hs] using (avg_by hu fun _ => (1 : ℝ)).symm

theorem mass_filter (s : Finset Ω) (X : Ω → A) (a : A) :
    mass s X a = avg s (fun x => if X x = a then (1 : ℝ) else 0) := by
  rw [avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, mass]

theorem mass_pair_fst (hv : ∀ x ∈ s, Y x ∈ v) (X : Ω → A) (a : A) :
    mass s X a = ∑ b ∈ v, mass s (pair X Y) (a,b) := by
  let z := s.filter (fun x => X x = a)
  have hm : (z : Set Ω).MapsTo Y (v : Set B) := fun {x} hx => hv x (mem_filter.mp hx).1
  change (z.card : ℝ) / (s.card : ℝ) = _
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun b _ => ?_
  simp [mass, pair, z, filter_filter]

theorem mass_pair_snd (hu : ∀ x ∈ s, X x ∈ u) (Y : Ω → B) (b : B) :
    mass s Y b = ∑ a ∈ u, mass s (pair X Y) (a,b) := by
  rw [mass_pair_fst hu]
  exact sum_congr rfl fun a _ => by simp [mass, pair, and_comm]

theorem mass_support {x' : A} (hp : 0 < mass s X x') : ∃ j ∈ s, X j = x' := by
  by_contra he
  have h : s.filter (fun j => X j = x') = ∅ :=
    filter_eq_empty_iff.mpr fun j hj h => he ⟨j, hj, h⟩
  simp [mass, h] at hp

def entropy (u : Finset A) (p : A → ℝ) : ℝ := ∑ a ∈ u, -(p a * log (p a))

theorem H_by (hu : ∀ x ∈ s, X x ∈ u) : H s X = entropy u (mass s X) := by
  simpa only [H, entropy, mul_neg] using avg_by hu (fun a => -log (mass s X a))

private theorem point_strict {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpos : 0 < p → 0 < q) (hne : p ≠ q) :
    p * (log q - log p) < q - p := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp [lt_of_le_of_ne hq hne]
  have hl := Real.log_lt_sub_one_of_pos (div_pos (hpos h) h)
    (mt (div_eq_one_iff_eq h.ne').mp (Ne.symm hne))
  rw [Real.log_div (hpos h).ne' h.ne'] at hl
  have hmul := mul_lt_mul_of_pos_left hl h
  rwa [mul_sub p _ 1, mul_div_cancel₀ _ h.ne', mul_one] at hmul

theorem gibbs {p q : A → ℝ} (hp : ∀ a ∈ u, 0 ≤ p a) (hq : ∀ a ∈ u, 0 ≤ q a)
    (sp : ∑ a ∈ u, p a = 1) (sq : ∑ a ∈ u, q a = 1)
    (hpos : ∀ a ∈ u, 0 < p a → 0 < q a) :
    entropy u p ≤ ∑ a ∈ u, -(p a * log (q a)) ∧
    (entropy u p = ∑ a ∈ u, -(p a * log (q a)) → ∀ a ∈ u, p a = q a) := by
  have hle (a : A) (ha : a ∈ u) : p a * (log (q a) - log (p a)) ≤ q a - p a := by
    by_cases h : p a = q a
    · simp [h]
    · exact (point_strict (hp a ha) (hq a ha) (hpos a ha) h).le
  have zero : (∑ a ∈ u, (q a - p a)) = 0 := by rw [sum_sub_distrib, sp, sq, sub_self]
  have eq : (∑ a ∈ u, p a * (log (q a) - log (p a))) =
      entropy u p - ∑ a ∈ u, -(p a * log (q a)) := by
    rw [entropy, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  constructor
  · exact sub_nonpos.mp (eq.symm.trans_le ((sum_le_sum hle).trans_eq zero))
  · intro he a ha
    by_contra h
    have lt := sum_lt_sum hle ⟨a, ha, point_strict (hp a ha) (hq a ha) (hpos a ha) h⟩
    rw [eq, he, sub_self, zero] at lt
    exact lt_irrefl _ lt

theorem H_le (hs : s.Nonempty) (hu : ∀ x ∈ s, X x ∈ u) :
    H s X ≤ log (u.card : ℝ) := by
  obtain ⟨j, hj⟩ := hs
  have hs' : s.Nonempty := ⟨j, hj⟩
  have hp : 0 < (u.card : ℝ) := by
    exact_mod_cast (show u.Nonempty from ⟨X j, hu j hj⟩).card_pos
  have hq : (∑ _ ∈ u, (u.card : ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  rw [H_by hu]
  have hg := (gibbs (fun a _ => mass_nonneg s X a) (fun _ _ => (inv_pos.mpr hp).le)
    (mass_sum hs' hu) hq (fun _ _ _ => inv_pos.mpr hp)).1
  simpa only [log_inv, mul_neg, neg_neg, ← sum_mul, mass_sum hs' hu, one_mul] using hg

theorem entropy_joint {p : A × B → ℝ} {pa : A → ℝ} {pb : B → ℝ}
    (hp : ∀ a ∈ u, ∀ b ∈ v, 0 ≤ p (a,b))
    (ha : ∀ a ∈ u, pa a = ∑ b ∈ v, p (a,b))
    (hb : ∀ b ∈ v, pb b = ∑ a ∈ u, p (a,b))
    (sp : ∑ ab ∈ u ×ˢ v, p ab = 1) :
    entropy (u ×ˢ v) p ≤ entropy u pa + entropy v pb ∧
    (entropy (u ×ˢ v) p = entropy u pa + entropy v pb →
      ∀ a ∈ u, ∀ b ∈ v, p (a,b) = pa a * pb b) := by
  have sa : (∑ a ∈ u, pa a) = 1 := by
    rw [sum_product] at sp
    exact (sum_congr rfl ha).trans sp
  have sb : (∑ b ∈ v, pb b) = 1 := by
    rw [sum_product, sum_comm] at sp
    exact (sum_congr rfl hb).trans sp
  have la (a : A) (ha' : a ∈ u) (b : B) (hb' : b ∈ v) : p (a,b) ≤ pa a := by
    rw [ha a ha']
    exact single_le_sum (hp a ha') hb'
  have lb (a : A) (ha' : a ∈ u) (b : B) (hb' : b ∈ v) : p (a,b) ≤ pb b := by
    rw [hb b hb']
    exact single_le_sum (fun i hi => hp i hi b hb') ha'
  let q (ab : A × B) := pa ab.1 * pb ab.2
  have hq : (∑ ab ∈ u ×ˢ v, q ab) = 1 := by
    simp only [sum_product, q, ← mul_sum, sb, mul_one, sa]
  have hk : (∑ ab ∈ u ×ˢ v, -(p ab * log (q ab))) = entropy u pa + entropy v pb := by
    calc
      _ = ∑ a ∈ u, ∑ b ∈ v,
        (-(p (a,b) * log (pa a)) + -(p (a,b) * log (pb b))) := by
        rw [sum_product]
        refine sum_congr rfl fun a ha' => sum_congr rfl fun b hb' => ?_
        rcases (hp a ha' b hb').eq_or_lt with h | h
        · simp [← h]
        · change -(p (a,b) * log (pa a * pb b)) = _
          rw [log_mul (h.trans_le (la a ha' b hb')).ne'
            (h.trans_le (lb a ha' b hb')).ne', mul_add, neg_add]
      _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun a ha' => ?_
          rw [sum_neg_distrib, ← sum_mul, ← ha a ha']
        · rw [sum_comm]
          refine sum_congr rfl fun b hb' => ?_
          rw [sum_neg_distrib, ← sum_mul, ← hb b hb']
  have hp' : ∀ ab ∈ u ×ˢ v, 0 ≤ p ab := by
    intro ab hab
    exact hp _ (mem_product.mp hab).1 _ (mem_product.mp hab).2
  have he : ∀ ab ∈ u ×ˢ v, p ab ≤ pa ab.1 ∧ p ab ≤ pb ab.2 := by
    intro ab hab
    obtain ⟨hu, hv⟩ := mem_product.mp hab
    exact ⟨la _ hu _ hv, lb _ hu _ hv⟩
  have hg := gibbs hp' (fun ab hab => mul_nonneg ((hp' ab hab).trans (he ab hab).1)
    ((hp' ab hab).trans (he ab hab).2)) sp hq (fun ab hab h =>
      mul_pos (h.trans_le (he ab hab).1) (h.trans_le (he ab hab).2))
  rw [hk] at hg
  exact ⟨hg.1, fun eq a ha' b hb' => hg.2 eq (a,b) (mem_product.mpr ⟨ha',hb'⟩)⟩

theorem H_subadd (hs : s.Nonempty) (X : Ω → A) (Y : Ω → B) :
    H s (pair X Y) ≤ H s X + H s Y := by
  have hu (x : Ω) (hx : x ∈ s) := mem_image_of_mem X hx
  have hv (x : Ω) (hx : x ∈ s) := mem_image_of_mem Y hx
  have hp (x : Ω) (hx : x ∈ s) : pair X Y x ∈ s.image X ×ˢ s.image Y :=
    mem_product.mpr ⟨hu x hx,hv x hx⟩
  rw [H_by hp, H_by hu, H_by hv]
  exact (entropy_joint (fun _ _ _ _ => mass_nonneg _ _ _)
    (fun a _ => mass_pair_fst hv X a) (fun b _ => mass_pair_snd hu Y b) (mass_sum hs hp)).1

theorem info_nonneg (hs : s.Nonempty) (X : Ω → A) (Y : Ω → B) :
    0 ≤ info s X Y := sub_nonneg.mpr (H_subadd hs X Y)

end Sums

end Erdos1110.Native
/-! Conditional chain rules for finite observations. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110.Native

variable {Ω A B C D : Type} {s : Finset Ω} {x : Ω}
  {X : Ω → A} {Y : Ω → B} {Z : Ω → C} {W : Ω → D}

theorem refines.refl (s : Finset Ω) (X : Ω → A) : refines s X X :=
  fun _ _ _ _ => id

theorem refines.trans (h : refines s X Y) (g : refines s Y Z) : refines s X Z :=
  fun a ha b hb he => g a ha b hb (h a ha b hb he)

theorem refines.of_pair_left (s : Finset Ω) (X : Ω → A) (Y : Ω → B) :
    refines s (pair X Y) X := fun _ _ _ _ he => congrArg Prod.fst he

theorem refines.of_pair_right (s : Finset Ω) (X : Ω → A) (Y : Ω → B) :
    refines s (pair X Y) Y := fun _ _ _ _ he => congrArg Prod.snd he

theorem refines.both (h : refines s X Y) (g : refines s X Z) : refines s X (pair Y Z) :=
  fun a ha b hb he => Prod.ext (h a ha b hb he) (g a ha b hb he)

theorem same.symm (h : same s X Y) : same s Y X := fun a ha b hb => (h a ha b hb).symm

theorem same.trans (h : same s X Y) (g : same s Y Z) : same s X Z :=
  fun a ha b hb => (h a ha b hb).trans (g a ha b hb)

theorem same.refl (s : Finset Ω) (X : Ω → A) : same s X X :=
  fun _ _ _ _ => Iff.rfl

theorem same.to_refines (h : same s X Y) : refines s X Y :=
  fun a ha b hb => (h a ha b hb).mp

theorem same_of_refines (h : refines s X Y) (g : refines s Y X) : same s X Y :=
  fun a ha b hb => ⟨h a ha b hb, g a ha b hb⟩

theorem same.both (h : same s X Y) (g : same s Z W) : same s (pair X Z) (pair Y W) := by
  intro a ha b hb
  simp only [pair, Prod.mk.injEq, h a ha b hb, g a ha b hb]

theorem refines.extends (h : refines s X Y) : same s (pair X Y) X :=
  same_of_refines (refines.of_pair_left _ _ _) ((refines.refl _ _).both h)

theorem refines.extends' (h : refines s X Y) : same s (pair Y X) X :=
  same_of_refines (refines.of_pair_right _ _ _) (h.both (refines.refl _ _))

theorem same_assoc (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    same s (pair (pair X Y) Z) (pair X (pair Y Z)) := by
  intro a _ b _
  simp [pair, and_assoc]

theorem same_comm (s : Finset Ω) (X : Ω → A) (Y : Ω → B) :
    same s (pair X Y) (pair Y X) := by
  intro a _ b _
  simp [pair, and_comm]

theorem cond_congr (h : same s (pair X Y) (pair Z W)) (g : same s Y W) :
    cond s X Y = cond s Z W := by
  rw [cond, cond, H_eq h, H_eq g]

theorem cond_right (X : Ω → A) (g : same s Y W) :
    cond s X Y = cond s X W :=
  cond_congr ((same.refl _ _).both g) g

theorem cond_eq (h : same s (pair X Y) (pair Z Y)) :
    cond s X Y = cond s Z Y :=
  cond_congr h (same.refl _ _)

theorem cond_pair (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cond s (pair X Y) Z = cond s X (pair Y Z) + cond s Y Z := by
  simp only [cond, H_eq (same_assoc s X Y Z)]
  ring

theorem cond_pair' (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cond s (pair X Y) Z = cond s Y (pair X Z) + cond s X Z := by
  rw [cond_eq ((same_comm s X Y).both (same.refl s Z)), cond_pair]

theorem cond_nonneg (s : Finset Ω) (X : Ω → A) (Y : Ω → B) : 0 ≤ cond s X Y :=
  sub_nonneg.mpr (H_mono (refines.of_pair_right _ _ _))

theorem cond_le (hs : s.Nonempty) (X : Ω → A) (Y : Ω → B) : cond s X Y ≤ H s X :=
  sub_le_iff_le_add.mpr (H_subadd hs X Y)

theorem cond_subadd (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cond s (pair X Y) Z ≤ cond s X Z + cond s Y Z := by
  rw [cond_eq_avg, cond_eq_avg, cond_eq_avg, ← avg_add]
  exact avg_mono fun _ hx => H_subadd (cell_nonempty hx Z) X Y

theorem cond_mono (h : refines s Y Z) (X : Ω → A) : cond s X Y ≤ cond s X Z := by
  have h₁ := cond_subadd s X Y Z
  rw [cond_pair, cond_right X h.extends] at h₁
  exact le_of_add_le_add_right h₁

theorem cond_refines (h : refines s (pair X Y) Z) :
    cond s Z Y ≤ cond s X Y :=
  sub_le_sub (H_mono (h.both (refines.of_pair_right _ _ _))) le_rfl

def cinfo (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : ℝ :=
  cond s X Z + cond s Y Z - cond s (pair X Y) Z

theorem cinfo_nonneg (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    0 ≤ cinfo s X Y Z := sub_nonneg.mpr (cond_subadd s X Y Z)

theorem cinfo_eq_avg (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cinfo s X Y Z = avg s (fun x => info (cell s Z x) X Y) := by
  rw [cinfo, cond_eq_avg, cond_eq_avg, cond_eq_avg, ← avg_add, ← avg_sub]
  rfl

theorem cinfo_eq (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cinfo s X Y Z = cond s X Z - cond s X (pair Y Z) := by
  rw [cinfo, cond_pair]
  ring

theorem cinfo_eq' (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    cinfo s X Y Z = cond s Y Z - cond s Y (pair X Z) := by
  rw [cinfo, cond_pair']
  ring

theorem cinfo_congr (X : Ω → A) (Y : Ω → B) (h : same s Z W) :
    cinfo s X Y Z = cinfo s X Y W := by
  rw [cinfo, cinfo, cond_right _ h, cond_right Y h, cond_right (pair X Y) h]

theorem cinfo_mono (X : Ω → A) (h : refines s (pair Y Z) W) :
    cinfo s X W Z ≤ cinfo s X Y Z := by
  rw [cinfo_eq, cinfo_eq]
  exact sub_le_sub le_rfl (cond_mono (h.both (refines.of_pair_right _ _ _)) X)

theorem info_eq (s : Finset Ω) (X : Ω → A) (Y : Ω → B) :
    info s X Y = H s X - cond s X Y := by
  rw [info, cond]
  ring

theorem info_comm (s : Finset Ω) (X : Ω → A) (Y : Ω → B) : info s X Y = info s Y X := by
  rw [info, info, add_comm, H_eq (same_comm s X Y)]

theorem info_mono (X : Ω → A) (h : refines s Y Z) :
    info s X Z ≤ info s X Y := by
  rw [info_eq, info_eq]
  exact sub_le_sub le_rfl (cond_mono h X)

theorem cinfo_le_info (hs : s.Nonempty) (X : Ω → A) (h : refines s Y Z) :
    cinfo s X Y Z ≤ info s X Y := by
  rw [cinfo_eq, cond_right X h.extends, info_eq]
  exact sub_le_sub (cond_le hs X Z) le_rfl

/-- Every conditioning class sees a probability distribution. -/
theorem avg_cond_cell (s : Finset Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    avg s (fun x => cond (cell s Z x) X Y) = cond s X (pair Y Z) := by
  change avg s (fun x => H (cell s Z x) (pair X Y) - H (cell s Z x) Y) = _
  rw [avg_sub, ← cond_eq_avg, ← cond_eq_avg, cond_pair, add_sub_cancel_right]

theorem avg_cond_of_refines (X : Ω → A) (h : refines s Y Z) :
    avg s (fun x => cond (cell s Z x) X Y) = cond s X Y := by
  rw [avg_cond_cell, cond_right _ h.extends]

end Erdos1110.Native

end
end
end AntichainEntropy

section AntichainWords

/-!
# Physical words with variable heights

Each digit has its own column modulus, but the row modulus is fixed.
The geometry and injectivity results apply separately to each schedule,
including those with different orders of the short and tall columns.
-/

open Finset
namespace Erdos1110

variable {p q n w h h' x y u v P Q R C : ℕ}

/-- Read the newest digit by reducing the joined value modulo its column modulus.
No bound on either of the old numerators is required. -/
theorem peel_last (hc : Nat.Coprime P Q)
    (he : P * x + Q * u ≡ P * y + Q * v [MOD R * P]) : u ≡ v [MOD P] := by
  apply Nat.ModEq.cancel_left_of_coprime hc
  exact Nat.ModEq.modulus_mul_add.symm.trans ((he.of_mul_left R).trans Nat.ModEq.modulus_mul_add)

/-- If the final digits agree, one can cancel the entire final column modulus. -/
theorem peel_prefix (hp : 0 < P)
    (he : P * x + Q * u ≡ P * y + Q * u [MOD R * P]) : x ≡ y [MOD R] := by
  rw [mul_comm R P] at he
  exact Nat.ModEq.mul_left_cancel' hp.ne' (Nat.ModEq.add_right_cancel' _ he)

theorem peel_join (hp : 0 < P) (hc : Nat.Coprime P Q)
    (hx : x < R) (hy : y < R) (hu : u < P) (hv : v < P)
    (he : P * x + Q * u ≡ P * y + Q * v [MOD R * P]) : x = y ∧ u = v := by
  have huv := (peel_last hc he).eq_of_lt_of_lt hu hv
  subst v
  exact ⟨(peel_prefix hp he).eq_of_lt_of_lt hx hy, rfl⟩

/-- Read a word in the order from its least significant row to its last. -/
def wordValue (Q : ℕ) (P D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => P n * wordValue Q P D n + Q ^ n * D n

section Words

variable {P D E : ℕ → ℕ}

@[simp] theorem wordValue_zero : wordValue Q P D 0 = 0 := rfl

theorem wordValue_succ : wordValue Q P D (n + 1) =
    P n * wordValue Q P D n + Q ^ n * D n := rfl

theorem wordValue_eq_sum (Q : ℕ) (P D : ℕ → ℕ) (n : ℕ) :
    wordValue Q P D n =
      ∑ i ∈ range n, Q ^ i * D i * ∏ j ∈ Ico (i + 1) n, P j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordValue_succ, ih, sum_range_succ, mul_sum, Ico_self, prod_empty, mul_one]
    refine congrArg (· + Q ^ n * D n) (sum_congr rfl ?_)
    intro i hi
    rw [prod_Ico_succ_top (mem_range.mp hi)]
    ac_rfl

/-- Each individual schedule peels from its last digit. Equality of two
integers is stronger than the one residue needed here. -/
theorem wordValue_peel (hp : ∀ i < n, 0 < P i)
    (hc : ∀ i < n, Nat.Coprime (P i) Q)
    (unique : ∀ i < n, D i ≡ E i [MOD P i] → D i = E i)
    (he : wordValue Q P D n ≡ wordValue Q P E n [MOD ∏ i ∈ range n, P i]) :
    ∀ i < n, D i = E i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordValue_succ, wordValue_succ, prod_range_succ] at he
    have last := unique n (by omega) (peel_last ((hc n (by omega)).pow_right n) he)
    rw [last] at he
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
    · exact last
    · exact ih (fun j hj => hp j (by omega)) (fun j hj => hc j (by omega))
        (fun j hj => unique j (by omega)) (peel_prefix (hp n (by omega)) he) i h

/-- A single digit bound closes the geometric estimate without real division. -/
theorem wordValue_bound (hd : ∀ i < n, D i + Q * C ≤ P i * C) :
    wordValue Q P D n + Q ^ n * C ≤ (∏ i ∈ range n, P i) * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := Nat.mul_le_mul_left (Q ^ n) (hd n (by omega))
    have ha := Nat.mul_le_mul_left (P n) (ih fun i hi => hd i (by omega))
    rw [wordValue_succ, prod_range_succ, pow_succ, add_assoc, mul_assoc (Q ^ n) Q,
      ← mul_add (Q ^ n)]
    refine (Nat.add_le_add_left hb _).trans ?_
    rw [mul_left_comm (Q ^ n) (P n), ← mul_add, mul_comm (∏ i ∈ range n, P i), mul_assoc (P n)]
    exact ha

theorem wordValue_lt (hq : 0 < Q) (hp : ∀ i < n, Q < P i) (hd : ∀ i < n, D i ≤ P i) :
    wordValue Q P D n < (∏ i ∈ range n, P i) * (Q + 1) := by
  refine lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos hq)
    (Nat.succ_pos Q))) (wordValue_bound ?_)
  intro i hi
  rw [Nat.mul_succ (P i), add_comm (P i * Q), mul_comm Q]
  exact Nat.add_le_add (hd i hi) (Nat.mul_le_mul_right _ (hp i hi))

/-- The numerator splits at any cut. The suffix uses its own initial power 1. -/
theorem wordValue_add (k n : ℕ) :
    wordValue Q P D (k + n) =
      (∏ i ∈ range n, P (k + i)) * wordValue Q P D k +
      Q ^ k * wordValue Q (fun i => P (k + i)) (fun i => D (k + i)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change wordValue Q P D (k + n + 1) = _
    rw [wordValue_succ, ih, wordValue_succ, prod_range_succ, pow_add]
    simp only [mul_add, add_assoc, mul_left_comm, mul_comm]

/-- Multiplying a prefix by all later column moduli preserves its unit property. -/
theorem wordValue_coprime (hn : 0 < n) (hq : q ∣ Q) (hd : Nat.Coprime (D 0) q)
    (hc : ∀ i < n, Nat.Coprime (P i) q) : Nat.Coprime (wordValue Q P D n) q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [wordValue_succ]
    by_cases h0 : n = 0
    · simpa [h0] using hd
    have hdvd : q ∣ Q ^ n * D n :=
      (hq.trans (dvd_pow_self Q h0)).trans (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.coprime_add_mul_left_left]
    exact (hc n (by omega)).mul_left (ih (by omega) (fun i hi => hc i (by omega)))

/-- The joined two-wing value is coprime to both bases. -/
theorem twoWings_coprime {a b : ℕ} (hc : Nat.Coprime p q) (ha : 0 < a) (hb : 0 < b)
    (hx : Nat.Coprime x q) (hy : Nat.Coprime y p) :
    Nat.Coprime (p ^ a * x + q ^ b * y) (p * q) := by
  obtain ⟨r, hr⟩ := (dvd_pow_self p ha.ne').trans (dvd_mul_right _ x)
  obtain ⟨s, hs⟩ := (dvd_pow_self q hb.ne').trans (dvd_mul_right _ y)
  apply Nat.Coprime.mul_right
  · rw [hr, Nat.coprime_mul_left_add_left]
    exact (hc.symm.pow_left b).mul_left hy
  · rw [hs, Nat.coprime_add_mul_left_left]
    exact (hc.pow_left a).mul_left hx

variable {H : ℕ → ℕ}

theorem wordValue_box (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hd : ∀ i < n, BoxRep p q (H i) w (D i)) :
    BoxRep p q (∑ i ∈ range n, H i) (w * n) (wordValue (q ^ w) (fun i => p ^ H i) D n) := by
  induction n with
  | zero => exact BoxRep.zero _ _ _ _
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_succ, wordValue_succ, ← pow_mul]
    exact (ih fun i hi => hd i (by omega)).join (hd n (by omega)) hp hq hc

end Words

end Erdos1110

end AntichainWords

section AntichainTransportDefs

/-!
# Finite profiles and the native fibre bound

A common cap on the moduli and digits suffices for uniformity. All words
have their ordinary physical numerators, without rotating the target.
-/

open Finset
namespace Erdos1110

def rawWord {n : ℕ} (d : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then d ⟨i, h⟩ else 0

def fiberSet (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (n a : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun i : Fin n => D i.val)).filter
    (fun d => wordValue Q P (rawWord d) n ≡ a [MOD Q ^ n])

def fiber (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (n a : ℕ) : ℕ :=
  (fiberSet Q P D n a).card

def ValidProfile (Q B n : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) : Prop :=
  ∀ i < n, Q < P i ∧ P i ≤ B ∧ Nat.Coprime (P i) Q ∧ Q ≤ (D i).card ∧
    (∀ z ∈ D i, z ≤ B) ∧ Set.InjOn (fun z => z % P i) (D i : Set ℕ)

/-- Uniform relative mass bound, in unnormalised integer counts. -/
def UniformTransport (Q : ℕ) : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : ℕ → ℕ, ∀ D : ℕ → Finset ℕ,
    ValidProfile Q B n P D → ∀ a : ℕ,
      (fiber Q P D n a : ℝ) * (Q : ℝ)^n ≤
        Real.exp (n * ε) * (∏ i ∈ range n, ((D i).card : ℝ))

end Erdos1110

end AntichainTransportDefs

section AntichainDigits

/-!
# Native blocks and carries

Use ordinary numerators throughout. At a cut the multiplier on the old
numerator is a unit modulo the entire remaining row power. The low
residue is recorded separately so the known part of its carry can be
discarded. No inverse in a local field is needed.
-/

open Finset
namespace Erdos1110.Native

variable {Q B n m i j k r a b c F x y z t : ℕ} {P D E : ℕ → ℕ}

/-- A block of k digits starting at position j. -/
def block (Q j k x : ℕ) := x / Q ^ j % Q ^ k

/-- Shift a profile or a word. -/
def dropN {A : Type} (j : ℕ) (f : ℕ → A) : ℕ → A := fun i => f (j + i)

def factorN (P : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ range n, P i

theorem factorN_coprime (h : ∀ i < n, Nat.Coprime (P i) Q) :
    Nat.Coprime (factorN P n) Q := by
  induction n with
  | zero => simp [factorN]
  | succ n ih =>
    rw [factorN, prod_range_succ]
    exact (ih fun i hi => h i (by omega)).mul_left (h n (by omega))

theorem mod_block (h : j + k ≤ m) :
    block Q j k (x % Q ^ m) = block Q j k x := by
  have hd : Q ^ j * Q ^ k ∣ Q ^ m := by rw [← pow_add]; exact pow_dvd_pow _ h
  rw [block, block, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x hd,
    Nat.mod_mul_right_div_self]

theorem mod_eq_block :
    x % Q ^ (j + k) = y % Q ^ (j + k) ↔
      x % Q ^ j = y % Q ^ j ∧ block Q j k x = block Q j k y := by
  rw [pow_add]
  constructor
  · intro h
    exact ⟨by simpa only [Nat.mod_mul_right_mod] using congrArg (· % Q ^ j) h,
      by simpa only [Nat.mod_mul_right_div_self, block] using congrArg (· / Q ^ j) h⟩
  · rintro ⟨h₁, h₂⟩
    rw [← Nat.mod_add_div (x % _) (Q ^ j), ← Nat.mod_add_div (y % _) (Q ^ j),
      Nat.mod_mul_right_mod, Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, h₁]
    unfold block at h₂
    rw [h₂]

theorem mod_block_first (h : 0 < k) :
    block Q j k x % Q = block Q j 1 x := by
  rw [block, block, pow_one, Nat.mod_mod_of_dvd _ (dvd_pow_self Q h.ne')]

theorem block_add (hQ : 0 < Q) :
    block Q j k (x + y) =
      (block Q j k x + block Q j k y + (x % Q ^ j + y % Q ^ j) / Q ^ j) % Q ^ k := by
  have h : x + y = (x % Q ^ j + y % Q ^ j) + Q ^ j * (x / Q ^ j + y / Q ^ j) := by
    rw [mul_add, add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
  unfold block
  rw [h, Nat.add_mul_div_left _ _ (Nat.pow_pos hQ), add_comm ((x % Q ^ j + y % Q ^ j) / _)]
  exact (Nat.ModEq.add_right _ ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _))).symm

theorem mod_add_fixed_iff (h : x % m = y % m) :
    (x + a) % m = (y + b) % m ↔ a % m = b % m :=
  (show x ≡ y [MOD m] from h).add_iff_left

theorem mod_add_right_iff (h : x % m = y % m) :
    (a + x) % m = (b + y) % m ↔ a % m = b % m :=
  (show x ≡ y [MOD m] from h).add_iff_right

theorem split_numerator (hQ : 0 < Q) (hc : Nat.Coprime F Q) :
    (F * x + Q ^ n * a) % Q ^ (n + m) = (F * y + Q ^ n * b) % Q ^ (n + m) ↔
      x % Q ^ n = y % Q ^ n ∧
      (a + F * (x / Q ^ n)) % Q ^ m = (b + F * (y / Q ^ n)) % Q ^ m := by
  have hx (u v : ℕ) : F * u + Q ^ n * v =
      F * (u % Q ^ n) + Q ^ n * (v + F * (u / Q ^ n)) := by
    rw [mul_add (Q ^ n), add_comm (Q ^ n * v), ← add_assoc,
      mul_left_comm (Q ^ n) F, ← mul_add, Nat.mod_add_div]
  rw [hx x a, hx y b, pow_add]
  constructor
  · intro h
    have h' : F * (x % Q ^ n) + Q ^ n * (a + F * (x / Q ^ n)) ≡
        F * (y % Q ^ n) + Q ^ n * (b + F * (y / Q ^ n)) [MOD Q ^ n * Q ^ m] := h
    have lo := h'.of_mul_right (Q ^ m)
    simp only [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mul_mod_mod] at lo
    have low : x % Q ^ n = y % Q ^ n :=
      Nat.ModEq.cancel_left_of_coprime (hc.symm.pow_left n) lo
    have hfix : F * (x % Q ^ n) = F * (y % Q ^ n) := congrArg (F * ·) low
    rw [hfix] at h'
    exact ⟨low, Nat.ModEq.mul_left_cancel' (Nat.pow_pos hQ).ne'
      (Nat.ModEq.add_left_cancel' _ h')⟩
  · rintro ⟨lo, hi⟩
    rw [lo]
    exact ((show _ ≡ _ [MOD Q ^ m] from hi).mul_left' (Q ^ n)).add_left _

theorem block_same {F G d e : ℕ} (hQ : 0 < Q) (hc : Nat.Coprime F Q) :
    block Q j k (F * (G * x + Q ^ j * a) + Q ^ (j+k) * d) =
      block Q j k (F * (G * x + Q ^ j * b) + Q ^ (j+k) * e) ↔
      a % Q ^ k = b % Q ^ k := by
  have hb (u v : ℕ) :
      block Q j k (F * (G * x + Q ^ j * u) + Q ^ (j+k) * v) =
      ((F * (G * x)) / Q ^ j + F * u) % Q ^ k := by
    rw [block, pow_add, mul_add F, mul_left_comm F (Q ^ j), mul_assoc (Q ^ j) (Q ^ k),
      add_assoc, ← mul_add, Nat.add_mul_div_left _ _ (Nat.pow_pos hQ),
      ← add_assoc, Nat.add_mul_mod_self_left]
  rw [hb, hb]
  change _ ≡ _ [MOD Q ^ k] ↔ a ≡ b [MOD Q ^ k]
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime (hc.symm.pow_left k)
    (Nat.ModEq.add_left_cancel' _ h), fun h => (h.mul_left F).add_left _⟩

theorem wordValue_drop (Q : ℕ) (P D : ℕ → ℕ) (j k : ℕ) :
    wordValue Q P D (j+k) = factorN (dropN j P) k * wordValue Q P D j +
      Q ^ j * wordValue Q (dropN j P) (dropN j D) k :=
  wordValue_add _ _

theorem wordValue_eq (h : ∀ i < n, D i = E i) :
    wordValue Q P D n = wordValue Q P E n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordValue_succ, wordValue_succ, h n (by omega), ih (fun i hi => h i (by omega))]

theorem wordValue_block_same (hQ : 0 < Q) (hm : j + k ≤ m)
    (hc : ∀ i < m, Nat.Coprime (P i) Q) (h : ∀ i < j, D i = E i) :
    block Q j k (wordValue Q P D m) = block Q j k (wordValue Q P E m) ↔
      wordValue Q (dropN j P) (dropN j D) k % Q ^ k =
      wordValue Q (dropN j P) (dropN j E) k % Q ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [wordValue_drop Q P D (j+k), wordValue_drop Q P E (j+k),
    wordValue_drop Q P D j, wordValue_drop Q P E j, wordValue_eq h]
  exact block_same hQ (factorN_coprime fun i hi => hc (j+k+i) (by omega))

theorem wordValue_low (hm : j ≤ m) (h : ∀ i < j, D i = E i) :
    wordValue Q P D m % Q ^ j = wordValue Q P E m % Q ^ j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [wordValue_drop, wordValue_drop, wordValue_eq h, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

theorem factorN_le (h : ∀ i < n, P i ≤ B) : factorN P n ≤ B ^ n := by
  induction n with
  | zero => simp [factorN]
  | succ n ih =>
    rw [factorN, prod_range_succ, pow_succ]
    exact Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h n (by omega))

theorem wordValue_cutoff (hQ : 1 < Q) (hn : 0 < n)
    (hp : ∀ i < n, Q < P i) (hl : ∀ i < n, P i ≤ B) (hd : ∀ i < n, D i ≤ B) :
    wordValue Q P D n < Q ^ (n + 2 * B * n) := by
  have hb : B < Q ^ B := Nat.lt_pow_self hQ
  have htotal : wordValue Q P D n + Q ^ n * B ≤ factorN P n * B := by
    apply wordValue_bound
    intro i hi
    have h := Nat.mul_le_mul_right B (show Q + 1 ≤ P i from hp i hi)
    rw [Nat.succ_mul, add_comm] at h
    exact (Nat.add_le_add_right (hd i hi) _).trans h
  have hfac : factorN P n ≤ (Q ^ B) ^ n :=
    (factorN_le hl).trans (Nat.pow_le_pow_left hb.le n)
  have q0 : 0 < Q := by omega
  have hm : B ≤ B * n := Nat.le_mul_of_pos_right B hn
  calc
    _ ≤ factorN P n * B := le_trans (Nat.le_add_right _ _) htotal
    _ < (Q ^ B) ^ n * Q ^ B := Nat.mul_lt_mul_of_le_of_lt hfac hb (by positivity)
    _ = Q ^ (B * n + B) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right q0 (by rw [mul_assoc]; omega)

/-- Nonzero modulo Q is enough for a shift to have order at least Q^k
modulo Q^(k+1) when Q is a prime power. -/
theorem cancel_prime_power {p d e : ℕ} (hp : p.Prime)
    (hd : ¬ p ^ r ∣ d) (h : p ^ (r + t) ∣ e * d) : p ^ t ∣ e := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    have he : p ∣ e := by
      by_contra hne
      have hc := (hp.coprime_iff_not_dvd.mpr hne).pow_left (r + (t + 1))
      exact hd ((pow_dvd_pow p (by omega : r ≤ r + (t + 1))).trans (hc.dvd_mul_left.mp h))
    obtain ⟨u, rfl⟩ := he
    rw [← add_assoc, pow_succ', mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos] at h
    rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]
    exact ih h

def RowPower (Q : ℕ) : Prop := ∃ p r : ℕ, p.Prime ∧ Q = p ^ r

theorem shift_order {d e : ℕ} (hQ : RowPower Q) (hd : ¬ Q ∣ d)
    (h : Q ^ (k + 1) ∣ e * d) : Q ^ k ∣ e := by
  obtain ⟨p,r,hp,rfl⟩ := hQ
  rw [← pow_mul, Nat.mul_succ, add_comm] at h
  rw [← pow_mul]
  exact cancel_prime_power hp hd h

theorem shift_injOn {d : ℕ} (hQ : RowPower Q) (hd : ¬ Q ∣ d) (x k : ℕ) :
    Set.InjOn (fun i : ℕ => (x + i * d) % Q ^ (k+1)) (range (Q ^ k) : Set ℕ) := by
  have step (i j : ℕ) (h : i < j) (hj : j < Q ^ k)
      (he : (x + i*d) % Q ^ (k+1) = (x + j*d) % Q ^ (k+1)) : False := by
    have hmod : i*d ≡ j*d [MOD Q ^ (k+1)] := Nat.ModEq.add_left_cancel' x he
    have hdvd := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right d h.le)).mp hmod
    rw [← Nat.sub_mul] at hdvd
    exact (Nat.not_le_of_lt (lt_of_le_of_lt (Nat.sub_le j i) hj))
      (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (shift_order hQ hd hdvd))
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (step i j h (mem_range.mp hj) he).elim
  · exact h
  · exact (step j i h (mem_range.mp hi) he.symm).elim

end Erdos1110.Native

end AntichainDigits

section AntichainProfile

/-!
# The finite native entropy functional

We minimise over empirical laws on the raw words of each profile. The
proof only needs restrictions to subfamilies and near-minimisers, so no
realisation theorem for general probability measures is necessary.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110.Native

variable {Ω A B' C : Type} {s : Finset Ω} {Q B n m j k : ℕ} {P : ℕ → ℕ}
  {D : ℕ → Finset ℕ} {L : Ω → ℕ → ℕ} {b r : ℝ}

def fits (s : Finset Ω) (D : ℕ → Finset ℕ) (L : Ω → ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ x ∈ s, ∀ i < n, L x i ∈ D i

def skipL (j : ℕ) (L : Ω → ℕ → ℕ) (x : Ω) := dropN j (L x)

def letters (L : Ω → ℕ → ℕ) (n : ℕ) (x : Ω) (i : Fin n) := L x i.val

def raw (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (n : ℕ) (x : Ω) :=
  wordValue Q P (L x) n

def low (Q j : ℕ) (Y : Ω → ℕ) (x : Ω) := Y x % Q ^ j

def window (Q j k : ℕ) (Y : Ω → ℕ) (x : Ω) := block Q j k (Y x)

def label (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (n : ℕ) :=
  low Q n (raw Q P L n)

def carry (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (n m : ℕ) (x : Ω) :=
  factorN (dropN n P) m * (raw Q P L n x / Q ^ n)

def addObs (Y Z : Ω → ℕ) (x : Ω) := Y x + Z x

def capacity (D : ℕ → Finset ℕ) (n : ℕ) :=
  ∑ i ∈ range n, log ((D i).card : ℝ)

def score (Q : ℕ) (b : ℝ) (s : Finset Ω) (P : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (L : Ω → ℕ → ℕ) (n : ℕ) :=
  b * (capacity D n - H s (letters L n)) + H s (label Q P L n)

def lower (Q B : ℕ) (b : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∀ {Ω : Type} (s : Finset Ω) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (L : Ω → ℕ → ℕ),
    s.Nonempty → ValidProfile Q B n P D → fits s D L n → r ≤ score Q b s P D L n

theorem valid_take (h : ValidProfile Q B n P D) (hle : k ≤ n) :
    ValidProfile Q B k P D := fun i hi => h i (hi.trans_le hle)

theorem valid_drop (h : ValidProfile Q B n P D) (hle : j+k ≤ n) :
    ValidProfile Q B k (dropN j P) (dropN j D) := fun i hi => h (j+i) (by omega)

theorem fits.take (h : fits s D L n) (hle : k ≤ n) :
    fits s D L k := fun x hx i hi => h x hx i (hi.trans_le hle)

theorem fits.drop (h : fits s D L n) (hle : j+k ≤ n) :
    fits s (dropN j D) (skipL j L) k := fun x hx i hi => h x hx (j+i) (by omega)

theorem fits.subset (h : fits s D L n) {s' : Finset Ω} (hle : s' ⊆ s) :
    fits s' D L n := fun x hx => h x (hle hx)

theorem letters_eq {x y : Ω} : letters L n x = letters L n y ↔
    ∀ i < n, L x i = L y i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.isLt⟩

theorem letters_add (s : Finset Ω) (L : Ω → ℕ → ℕ) (n m : ℕ) :
    same s (letters L (n+m)) (pair (letters L n) (letters (skipL n L) m)) := by
  intro x hx y hy
  simp only [pair, Prod.mk.injEq, letters_eq, skipL, dropN]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega), fun i hi => h _ (by omega)⟩
  · rintro ⟨h,h'⟩ i hi
    rcases lt_or_ge i n with hh|hh
    · exact h _ hh
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
      exact h' j (by omega)

theorem letter_raw (s : Finset Ω) (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (n : ℕ) :
    refines s (letters L n) (raw Q P L n) :=
  fun _ _ _ _ h => wordValue_eq (letters_eq.mp h)

theorem letter_label (s : Finset Ω) (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (n : ℕ) :
    refines s (letters L n) (label Q P L n) :=
  fun x hx y hy h => congrArg (· % Q ^ n) (letter_raw s Q P L n x hx y hy h)

theorem letter_carry (s : Finset Ω) (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (n m : ℕ) :
    refines s (letters L n) (carry Q P L n m) := by
  intro x hx y hy h
  rw [carry, carry, letter_raw s Q P L n x hx y hy h]

theorem low_refines (s : Finset Ω) (Y : Ω → ℕ) (Q : ℕ) (hle : j ≤ m) :
    refines s (low Q m Y) (low Q j Y) := by
  intro x _ y _ he
  exact Nat.ModEq.of_dvd (pow_dvd_pow Q hle) he

theorem low_add (s : Finset Ω) (Y : Ω → ℕ) (Q j k : ℕ) :
    same s (low Q (j+k) Y) (pair (window Q j k Y) (low Q j Y)) := by
  intro x hx y hy
  simp only [low, pair, window, Prod.mk.injEq, mod_eq_block, and_comm]

theorem known_blocks {Y Z : Ω → ℕ} :
    same s (pair (low Q j (addObs Y Z)) (low Q j Z)) (pair (low Q j Y) (low Q j Z)) := by
  intro x hx y hy
  simp only [pair, low, addObs, Prod.mk.injEq]
  exact ⟨fun h => ⟨(mod_add_right_iff h.2).mp h.1,h.2⟩,
         fun h => ⟨(mod_add_right_iff h.2).mpr h.1,h.2⟩⟩

theorem H_letters (hs : s.Nonempty) (hL : fits s D L n) :
    H s (letters L n) ≤ capacity D n := by
  have hf (x : Ω) (hx : x ∈ s) :
      letters L n x ∈ Fintype.piFinset (fun i : Fin n => D i.val) :=
    Fintype.mem_piFinset.mpr fun i => hL _ hx _ i.isLt
  have hm := H_le hs hf
  rw [Fintype.card_piFinset, Fin.prod_univ_eq_prod_range (fun i => (D i).card),
    Nat.cast_prod, Real.log_prod] at hm
  · exact hm
  · intro i hi
    obtain ⟨x,hx⟩ := hs
    have h : (D i).Nonempty := ⟨_, hL x hx i (mem_range.mp hi)⟩
    exact_mod_cast h.card_pos.ne'

theorem capacity_add (D : ℕ → Finset ℕ) (n m : ℕ) :
    capacity D (n + m) = capacity D n + capacity (dropN n D) m :=
  sum_range_add _ _ _

theorem capacity_ge (hQ : 0 < Q) (hv : ValidProfile Q B n P D) :
    (n : ℝ) * log (Q : ℝ) ≤ capacity D n := by
  calc
    _ = ∑ _ ∈ range n, log (Q : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i hi => log_le_log (by positivity)
      (Nat.cast_le.mpr (hv i (mem_range.mp hi)).2.2.2.1)

theorem lower_zero (Q B : ℕ) (hb : 0 ≤ b) (n : ℕ) : lower Q B b n 0 := by
  intro Ω s P D L hs hv hL
  exact add_nonneg (mul_nonneg hb (sub_nonneg.mpr (H_letters hs hL))) (H_nonneg _ _)

theorem lower.weaken (h : lower Q B b n r) {r' : ℝ} (hle : r' ≤ r) :
    lower Q B b n r' :=
  fun s P D L hs hv hL => hle.trans (h s P D L hs hv hL)

theorem label_add (s : Finset Ω) (L : Ω → ℕ → ℕ) (hQ : 0 < Q)
    (hv : ValidProfile Q B (n+m) P D) :
    same s (label Q P L (n+m)) (pair (label Q P L n)
      (low Q m (addObs (raw Q (dropN n P) (skipL n L) m) (carry Q P L n m)))) := by
  intro x hx y hy
  have hc : Nat.Coprime (factorN (dropN n P) m) Q :=
    factorN_coprime fun i hi => (hv (n+i) (by omega)).2.2.1
  simp only [label, low, raw, pair, addObs, carry, Prod.mk.injEq]
  rw [wordValue_drop Q P (L x) n m, wordValue_drop Q P (L y) n m]
  exact split_numerator hQ hc

theorem cond_translate (Y : Ω → ℕ) {U : Ω → A} {Z : Ω → ℕ} (h : refines s U Z) :
    cond s (low Q m (addObs Y Z)) U = cond s (low Q m Y) U := by
  apply cond_eq
  intro x hx y hy
  have he := h x hx y hy
  simp only [pair, low, addObs, Prod.mk.injEq]
  exact ⟨fun g => ⟨(mod_add_right_iff (congrArg (· % Q ^ m) (he g.2))).mp g.1, g.2⟩,
    fun g => ⟨(mod_add_right_iff (congrArg (· % Q ^ m) (he g.2))).mpr g.1, g.2⟩⟩

/-- Exact split with only one use of data processing. -/
theorem score_split (s : Finset Ω) (L : Ω → ℕ → ℕ) (hQ : 0 < Q)
    (hv : ValidProfile Q B (n+m) P D) (b : ℝ) :
    let U := letters L n
    let V := letters (skipL n L) m
    let X := label Q P L n
    let Y := raw Q (dropN n P) (skipL n L) m
    let Z := carry Q P L n m
    score Q b s P D L n + score Q b s (dropN n P) (dropN n D) (skipL n L) m +
      ((b-1)*info s U V + cinfo s (low Q m (addObs Y Z)) U X) ≤
      score Q b s P D L (n+m) := by
  intro U V X Y Z
  have ux : refines s U X := letter_label _ _ _ _ _
  have uz : refines s U Z := letter_carry _ _ _ _ _ _
  have vy : refines s V (low Q m Y) := letter_label _ _ _ _ _
  have hi := info_mono U vy
  rw [info_comm s U (low Q m Y), info_eq s (low Q m Y) U] at hi
  rw [cinfo_eq, cond_right _ ux.extends, cond_translate Y uz]
  simp only [score, H_eq (letters_add s L n m), H_eq (label_add s L hQ hv), capacity_add]
  change b * (capacity D n - H s U) + H s X +
      (b * (capacity (dropN n D) m - H s V) + H s (low Q m Y)) +
      ((b - 1) * info s U V + (cond s (low Q m (addObs Y Z)) X - cond s (low Q m Y) U)) ≤
      b * (capacity D n + capacity (dropN n D) m - H s (pair U V)) +
        H s (pair X (low Q m (addObs Y Z)))
  rw [cond, H_eq (same_comm s (low Q m (addObs Y Z)) X)]
  unfold info at hi ⊢
  linarith only [hi]

theorem lower.add (hQ : 0 < Q) (hb : 1 ≤ b) (hn : lower Q B b n r)
    {z : ℝ} (hm : lower Q B b m z) : lower Q B b (n+m) (r+z) := by
  intro Ω s P D L hs hv hL
  have h₁ := hn s P D L hs (valid_take hv (by omega)) (hL.take (by omega))
  have h₂ := hm s _ _ _ hs (valid_drop hv (j := n) le_rfl) (hL.drop le_rfl)
  apply le_trans _ (score_split s L hQ hv b)
  exact (add_le_add h₁ h₂).trans (le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hb) (info_nonneg hs _ _)) (cinfo_nonneg _ _ _ _)))

theorem recover_low (hQ : 1 < Q) (hn : 0 < n) (hm : 2 * B * n ≤ m)
    (hv : ValidProfile Q B (n+m) P D) (hL : fits s D L (n+m)) :
    same s (pair (low Q m (carry Q P L n m)) (label Q P L n)) (letters L n) := by
  have hv' := valid_take hv (show n ≤ n+m by omega)
  have hc : Nat.Coprime (factorN (dropN n P) m) Q :=
    factorN_coprime fun i hi => (hv (n+i) (by omega)).2.2.1
  have hd (x : Ω) (hx : x ∈ s) : wordValue Q P (L x) n < Q ^ (n + m) := by
    refine lt_of_lt_of_le (wordValue_cutoff hQ hn
      (fun i hi => (hv' i hi).1) (fun i hi => (hv' i hi).2.1)
      (fun i hi => (hv' i hi).2.2.2.2.1 _ (hL x hx i (by omega)))) ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply same_of_refines
  · intro x hx y hy he
    have high : wordValue Q P (L x) n / Q ^ n ≡ wordValue Q P (L y) n / Q ^ n [MOD Q ^ m] :=
      Nat.ModEq.cancel_left_of_coprime (hc.symm.pow_left m) (congrArg Prod.fst he)
    have full : wordValue Q P (L x) n % Q ^ (n+m) = wordValue Q P (L y) n % Q ^ (n+m) :=
      mod_eq_block.mpr ⟨congrArg Prod.snd he, high⟩
    rw [Nat.mod_eq_of_lt (hd x hx), Nat.mod_eq_of_lt (hd y hy)] at full
    apply letters_eq.mpr
    exact wordValue_peel (Q := Q) (P := P) (fun i hi => Nat.lt_trans (by omega) (hv' i hi).1)
      (fun i hi => (hv' i hi).2.2.1)
      (fun i hi => (hv' i hi).2.2.2.2.2 (hL x hx i (by omega)) (hL y hy i (by omega)))
      (congrArg (· % (∏ i ∈ range n, P i)) full)
  · refine refines.both ?_ (letter_label s Q P L n)
    intro x hx y hy he
    exact congrArg (· % Q ^ m) (letter_carry s Q P L n m x hx y hy he)

theorem carry_cond (hQ : 1 < Q) (hb : 1 ≤ b) (hn : 0 < n) (hm : 2 * B * n ≤ m)
    (hs : s.Nonempty) (hv : ValidProfile Q B (n+m) P D) (hL : fits s D L (n+m)) :
    n * log (Q : ℝ) - score Q b s P D L n ≤
      cond s (low Q m (carry Q P L n m)) (label Q P L n) := by
  rw [cond, H_eq (recover_low hQ hn hm hv hL), score]
  have h₁ := capacity_ge (by omega : 0 < Q) (valid_take hv (show n ≤ n+m by omega))
  have h₂ := H_letters hs (hL.take (show n ≤ n+m by omega))
  linarith only [h₁, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₂)]

/-- Prefix observations of the suffix numerator are fixed by the same
number of raw letters. -/
theorem old_letters (s : Finset Ω) (Q : ℕ) (P : ℕ → ℕ) (L : Ω → ℕ → ℕ) (hj : j ≤ m) :
    refines s (letters L j) (low Q j (raw Q P L m)) :=
  fun _ _ _ _ h => wordValue_low hj (letters_eq.mp h)

/-- After exposing earlier letters, the current block is equivalent to
the isolated block's native label. -/
theorem window_label {U : Ω → A} (hQ : 0 < Q) (hj : j+k ≤ m)
    (hv : ValidProfile Q B m P D) (L : Ω → ℕ → ℕ) (s : Finset Ω) :
    same s (pair (window Q j k (raw Q P L m)) (pair (letters L j) U))
      (pair (label Q (dropN j P) (skipL j L) k) (pair (letters L j) U)) := by
  intro x hx y hy
  simp only [pair, Prod.mk.injEq]
  have h (h' : letters L j x = letters L j y) :
      window Q j k (raw Q P L m) x = window Q j k (raw Q P L m) y ↔
      label Q (dropN j P) (skipL j L) k x = label Q (dropN j P) (skipL j L) k y :=
    wordValue_block_same hQ hj (fun i hi => (hv i hi).2.2.1) (letters_eq.mp h')
  exact ⟨fun a => ⟨(h a.2.1).mp a.1, a.2⟩, fun a => ⟨(h a.2.1).mpr a.1,a.2⟩⟩

end Erdos1110.Native

end
end AntichainProfile

section AntichainRates

/-!
# Finite lower rates

The raw score is superadditive. A bound at one length thus holds at
arbitrarily large multiples. The scalar estimates below convert the
carry penalty into a strict increase in such a rate.
-/

open Finset Real
noncomputable section
namespace Erdos1110.Native

variable {Q B n m j k : ℕ} {b r v q d C α μ ξ M z : ℝ}

theorem lower.repeat (hQ : 0 < Q) (hb : 1 ≤ b)
    (h : lower Q B b n (n*r)) (t : ℕ) :
    lower Q B b (t*n) ((t:ℝ)*n*r) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul, Nat.cast_zero, zero_mul, zero_mul]
    exact lower_zero Q B (le_trans zero_le_one hb) 0
  | succ t ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul, add_mul]
    exact lower.add hQ hb ih h

def Achievable (Q B : ℕ) (b r : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ lower Q B b n (n*r)

theorem Achievable.weaken (h : Achievable Q B b r) (hle : v ≤ r) :
    Achievable Q B b v := by
  obtain ⟨n,hn,hh⟩ := h
  exact ⟨n,hn,hh.weaken (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))⟩

theorem Achievable.large (h : Achievable Q B b r) (hQ : 0 < Q) (hb : 1 ≤ b)
    (hd : 0 < d) (K : ℕ) (x : ℝ) :
    ∃ n : ℕ, 0 < n ∧ K ≤ n ∧ x < n*d ∧ lower Q B b n (n*r) := by
  obtain ⟨n,hn,hh⟩ := h
  obtain ⟨t,ht⟩ := exists_nat_gt (x/d)
  let T := t + K + 1
  have hT : T ≤ T*n := Nat.le_mul_of_pos_right T hn
  have hK : K ≤ T*n := (show K ≤ T by dsimp [T]; omega).trans hT
  refine ⟨T*n, Nat.mul_pos (by dsimp [T]; omega) hn, hK, ?_, ?_⟩
  · apply (div_lt_iff₀ hd).mp
    exact ht.trans_le (Nat.cast_le.mpr ((show t ≤ T by dsimp [T]; omega).trans hT))
  · rw [Nat.cast_mul]
    exact hh.repeat hQ hb T

theorem Achievable.eventually (h : Achievable Q B b r) (hQ : 0 < Q) (hb : 1 ≤ b)
    (hle : v < r) : ∃ N : ℕ, ∀ n ≥ N, lower Q B b n (n*v) := by
  obtain ⟨k,hk,hk'⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (k * |r| / (r-v))
  refine ⟨N,fun n hn => ?_⟩
  have hdiv : n / k * k + n % k = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hc : (n / k : ℕ) * (k : ℝ) + (n % k : ℕ) = (n : ℝ) := by exact_mod_cast hdiv
  have h' : lower Q B b (n/k*k+n%k) (((n/k:ℕ):ℝ)*k*r+0) :=
    lower.add hQ hb (hk'.repeat hQ hb (n/k)) (lower_zero Q B (le_trans zero_le_one hb) (n%k))
  rw [hdiv, add_zero] at h'
  have hu := (div_lt_iff₀ (sub_pos.mpr hle)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hl := (mul_le_mul_of_nonneg_left (le_abs_self r)
    (Nat.cast_nonneg (α := ℝ) (n % k))).trans
    (mul_le_mul_of_nonneg_right (le_of_lt (Nat.cast_lt.mpr (Nat.mod_lt n hk))) (abs_nonneg r))
  intro Ω
  exact h'.weaken (by linarith only [congrArg (· * r) hc, hu, hl])

/-- A single coefficient that absorbs both forms of mutual information
as well as the two score excesses. -/
theorem multiplier (hb : 1 < b) (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ) :
    ∃ M : ℝ, 1 ≤ M ∧ μ ≤ M ∧ ξ ≤ M ∧ μ*b + ξ + 1 ≤ M*(b-1) := by
  let R := (μ*b + ξ + 1)/(b-1)
  have h₀ : 0 ≤ b := le_trans zero_le_one hb.le
  have h₁ : 0 ≤ b-1 := sub_nonneg.mpr hb.le
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨1+μ+ξ+R, by linarith, by linarith, by linarith, ?_⟩
  apply (div_le_iff₀ (sub_pos.mpr hb)).mp
  change R ≤ 1+μ+ξ+R
  linarith only [hμ,hξ]

theorem penalty_compress {n m a k u w i j s L : ℝ}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hM : 1 ≤ M) (hμM : μ ≤ M) (hξM : ξ ≤ M) (hiM : μ*b + ξ + 1 ≤ M*(b-1))
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hk : 0 ≤ k) (ha : a+k=m)
    (hr : r ≤ L) (hv : v ≤ L)
    (hu : n*r ≤ u) (hw : m*r ≤ w) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : u + w + ((b-1)*i+j) ≤ s)
    (hp : n*q-u ≤ (a*α + μ*(w + b*i - a*v) + ξ*(i+j)) + k*q + i) :
    n*(q-L) ≤ m*α + μ*m*(L-v) + k*(μ*L+q) + M*(s-(n+m)*r) := by
  have h₀ : (u-n*r) + μ*(w-m*r) + (μ*b+ξ+1)*i + ξ*j ≤ M*(s-(n+m)*r) := by
    linarith only [mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right hμM (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_right hiM hi, mul_le_mul_of_nonneg_right hξM hj,
      mul_le_mul_of_nonneg_left hs (le_trans zero_le_one hM)]
  have hl : a*α ≤ m*α := mul_le_mul_of_nonneg_right (by linarith only [ha,hk]) hα
  have he : μ*a*v + μ*k*v = μ*m*v := by rw [← ha]; ring
  linarith only [h₀, hl, he, hp, mul_le_mul_of_nonneg_left hr hn,
    mul_le_mul_of_nonneg_left hr (mul_nonneg hμ hm),
    mul_le_mul_of_nonneg_left hv (mul_nonneg hμ hk)]

theorem penalty_increase {n m k s L : ℝ}
    (hM : 0 < M) (hn : 0 ≤ n) (hm : m = C*n)
    (hd : d = q-L) (hα : C*α = d/8) (hv : μ*C*(L-v) ≤ d/8)
    (hk : k*(μ*L+q) ≤ n*(d/4)) (hz : M*(1+C)*z = d/2)
    (hp : n*(q-L) ≤ m*α + μ*m*(L-v) + k*(μ*L+q) + M*(s-(n+m)*r)) :
    (n+m)*(r+z) ≤ s := by
  apply le_of_mul_le_mul_left _ hM
  subst m d
  linarith only [hp, hk, congrArg (n * ·) hα,
    mul_le_mul_of_nonneg_left hv hn, congrArg (n * ·) hz]

end Erdos1110.Native

end
end AntichainRates

section AntichainBlocks

/-!
# Overlapping blocks of the suffix

All sums use the same sample space. Sliding differences telescope at
their two ends and require no choice of a residue class of starts.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110.Native

variable {Ω A B' C : Type} {s : Finset Ω} {Q B n m j k a : ℕ} {P : ℕ → ℕ}
  {D : ℕ → Finset ℕ} {L : Ω → ℕ → ℕ} {b r α η : ℝ}
  {U : Ω → A} {X : Ω → B'} {Y Z T : Ω → ℕ}

theorem slide (g : ℕ → ℝ) (hm : a+k = m)
    (hg : ∀ j ≤ m, 0 ≤ g j ∧ g j ≤ g m) :
    (∑ j ∈ range a, (g (j+k) - g j)) ≤ (k : ℝ) * g m := by
  have h₁ := sum_range_add g a k
  have h₂ := sum_range_add g k a
  rw [add_comm k a] at h₂
  have h₃ : (∑ j ∈ range a, g (j+k)) = ∑ j ∈ range a, g (k+j) :=
    sum_congr rfl fun _ _ => by rw [add_comm]
  have hn : 0 ≤ ∑ j ∈ range k, g j :=
    sum_nonneg fun i hi => (hg i (by have := mem_range.mp hi; omega)).1
  have hu : (∑ j ∈ range k, g (a+j)) ≤ (k : ℝ) * g m := by
    calc
      _ ≤ ∑ _j ∈ range k, g m :=
        sum_le_sum fun i hi => (hg (a+i) (by have := mem_range.mp hi; omega)).2
      _ = _ := by simp
  rw [sum_sub_distrib, h₃]
  linarith only [h₁,h₂,hn,hu]

def past (Q j : ℕ) (X : Ω → B') (Y Z : Ω → ℕ) :=
  pair (pair (low Q j Y) (low Q j Z)) X

theorem past_eq (s : Finset Ω) (Q j : ℕ) (X : Ω → B') (Y Z : Ω → ℕ) :
    same s (past Q j X (addObs Y Z) Z) (past Q j X Y Z) :=
  known_blocks.both (same.refl _ _)

theorem cond_next (s : Finset Ω) (X : Ω → B') (Y : Ω → ℕ) (Q j k : ℕ) :
    cond s (low Q (j+k) Y) X =
      cond s (window Q j k Y) (pair (low Q j Y) X) + cond s (low Q j Y) X := by
  rw [cond_eq ((low_add s Y Q j k).both (same.refl _ X)), cond_pair]

theorem cond_next_both (s : Finset Ω) (X : Ω → B') (Y Z : Ω → ℕ) (Q j k : ℕ) :
    cond s (pair (low Q (j+k) Y) (low Q (j+k) Z)) X =
      cond s (pair (window Q j k Y) (window Q j k Z)) (past Q j X Y Z) +
      cond s (pair (low Q j Y) (low Q j Z)) X := by
  have h : same s (pair (low Q (j+k) Y) (low Q (j+k) Z))
      (pair (pair (window Q j k Y) (window Q j k Z)) (pair (low Q j Y) (low Q j Z))) := by
    refine ((low_add s Y Q j k).both (low_add s Z Q j k)).trans ?_
    intro x _ y _
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
           fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  rw [cond_eq (h.both (same.refl _ X)), cond_pair]
  rfl

theorem window_info (s : Finset Ω) (X : Ω → B') (Y Z : Ω → ℕ) (Q j k : ℕ) :
    cinfo s (window Q j k Y) (window Q j k Z) (past Q j X Y Z) ≤
      cinfo s (low Q (j+k) Y) (low Q (j+k) Z) X -
      cinfo s (low Q j Y) (low Q j Z) X := by
  have hy : refines s (past Q j X Y Z) (pair (low Q j Y) X) :=
    ((refines.of_pair_left _ _ _).trans (refines.of_pair_left _ _ _)).both
      (refines.of_pair_right _ _ _)
  have hz : refines s (past Q j X Y Z) (pair (low Q j Z) X) :=
    ((refines.of_pair_left _ _ _).trans (refines.of_pair_right _ _ _)).both
      (refines.of_pair_right _ _ _)
  unfold cinfo
  rw [cond_next s X Y, cond_next s X Z, cond_next_both]
  linarith only [cond_mono hy (window Q j k Y), cond_mono hz (window Q j k Z)]

theorem slide_info (s : Finset Ω) (X : Ω → B') (Y Z : Ω → ℕ) (Q : ℕ) (hm : a+k = m) :
    (∑ j ∈ range a, cinfo s (window Q j k Y) (window Q j k Z) (past Q j X Y Z)) ≤
      (k : ℝ) * cinfo s (low Q m Y) (low Q m Z) X := by
  refine (sum_le_sum fun j _ => window_info s X Y Z Q j k).trans
    (slide (fun i => cinfo s (low Q i Y) (low Q i Z) X) hm ?_)
  intro i hi
  refine ⟨cinfo_nonneg _ _ _ _, ?_⟩
  have hy := (refines.of_pair_left s (low Q m Y) X).trans (low_refines s Y Q hi)
  have hz := (refines.of_pair_left s (low Q m Z) X).trans (low_refines s Z Q hi)
  apply le_trans (cinfo_mono (low Q i Y) hz)
  rw [cinfo_eq', cinfo_eq']
  exact sub_le_sub le_rfl (cond_mono (hy.both (refines.of_pair_right _ _ _)) _)

theorem window_H_le (hs : s.Nonempty) (hQ : 0 < Q) (Y : Ω → ℕ) (j k : ℕ) :
    H s (window Q j k Y) ≤ (k : ℝ) * log (Q : ℝ) := by
  have hu (x : Ω) (_ : x ∈ s) : window Q j k Y x ∈ range (Q ^ k) :=
    mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hQ))
  simpa only [card_range, Nat.cast_pow, Real.log_pow] using H_le hs hu

theorem lower.cond (h : lower Q B b n r) (hs : s.Nonempty)
    (hv : ValidProfile Q B n P D) (hL : fits s D L n) (W : Ω → C) :
    r ≤ b * (capacity D n - cond s (letters L n) W) + cond s (label Q P L n) W := by
  have hb := le_avg (s := s) (a := r) (f := fun x => score Q b (cell s W x) P D L n)
    hs fun x hx => h _ _ _ _ (cell_nonempty hx W) hv (hL.subset (cell_subset _ _ _))
  simp only [score, avg_add, avg_mul, avg_sub, avg_const hs, ← cond_eq_avg] at hb
  exact hb

def localScore (Q : ℕ) (b : ℝ) (s : Finset Ω) (P : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (L : Ω → ℕ → ℕ) (U : Ω → A) (j k m : ℕ) :=
  b * (capacity (dropN j D) k -
    cond s (letters (skipL j L) k) (pair (letters L j) U)) +
    H s (window Q j k (raw Q P L m))

def partialScore (Q : ℕ) (b : ℝ) (s : Finset Ω) (P : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (L : Ω → ℕ → ℕ) (U : Ω → A) (m j : ℕ) :=
  b * (capacity D j - cond s (letters L j) U) + H s (low Q j (raw Q P L m))

theorem H_le_localScore (hs : s.Nonempty) (hb : 0 ≤ b)
    (hL : fits s D L m) (hj : j+k ≤ m) (Q : ℕ) (P : ℕ → ℕ) (U : Ω → A) :
    H s (window Q j k (raw Q P L m)) ≤ localScore Q b s P D L U j k m :=
  le_add_of_nonneg_left (mul_nonneg hb (sub_nonneg.mpr
    ((cond_le hs _ _).trans (H_letters hs (hL.drop hj)))))

theorem lower.localScore (h : lower Q B b k r) (hs : s.Nonempty) (hQ : 0 < Q)
    (hv : ValidProfile Q B m P D) (hL : fits s D L m) (hj : j+k ≤ m) (U : Ω → A) :
    r ≤ Native.localScore Q b s P D L U j k m := by
  have hh := h.cond hs (valid_drop hv hj) (hL.drop hj) (pair (letters L j) U)
  rw [← cond_eq (window_label (U := U) hQ hj hv L s)] at hh
  exact hh.trans (add_le_add le_rfl (cond_le hs _ _))

/-- Telescoping costs on an arbitrary observable past between the label
past and the raw history. -/
theorem avg_localScore (s : Finset Ω) (Q : ℕ) (b : ℝ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (L : Ω → ℕ → ℕ) (U : Ω → A) (k : ℕ) (X : Ω → B')
    (h₁ : refines s (pair (letters L j) U) X) (h₂ : refines s X (low Q j (raw Q P L m)))
    (hs : s.Nonempty) :
    avg s (fun x => localScore Q b (cell s X x) P D L U j k m) ≤
      partialScore Q b s P D L U m (j+k) - partialScore Q b s P D L U m j := by
  unfold localScore partialScore
  rw [avg_add, avg_mul, avg_sub, avg_const hs, avg_cond_of_refines _ h₁, ← cond_eq_avg,
    capacity_add, cond_eq ((letters_add s L j k).both (same.refl s U)), cond_pair',
    H_eq (low_add s (raw Q P L m) Q j k)]
  have h := cond_mono h₂ (window Q j k (raw Q P L m))
  unfold cond at h ⊢
  linarith only [h]

theorem partialScore_bounds (hs : s.Nonempty) (hb : 0 ≤ b) (hL : fits s D L m)
    (Q : ℕ) (P : ℕ → ℕ) (U : Ω → A) (j : ℕ) (hj : j ≤ m) :
    0 ≤ partialScore Q b s P D L U m j ∧
    partialScore Q b s P D L U m j ≤ partialScore Q b s P D L U m m := by
  refine ⟨add_nonneg (mul_nonneg hb (sub_nonneg.mpr
    ((cond_le hs _ _).trans (H_letters hs (hL.take hj))))) (H_nonneg _ _),?_⟩
  have ha := avg_localScore s Q b P D L U (m-j) (low Q j (raw Q P L m))
    ((refines.of_pair_left _ _ _).trans (old_letters s Q P L hj)) (refines.refl _ _) hs
  rw [Nat.add_sub_of_le hj] at ha
  refine sub_nonneg.mp ((avg_nonneg ?_).trans ha)
  intro x hx
  exact (H_nonneg _ _).trans (H_le_localScore (cell_nonempty hx _) hb
    (hL.subset (cell_subset _ _ _)) (by omega) Q P U)

theorem partialScore_end (s : Finset Ω) (Q : ℕ) (b : ℝ) (P : ℕ → ℕ)
    (D : ℕ → Finset ℕ) (L : Ω → ℕ → ℕ) (U : Ω → A) (m : ℕ) :
    partialScore Q b s P D L U m m =
      score Q b s P D L m + b * info s (letters L m) U := by
  rw [partialScore, score, label, info_eq]
  ring

theorem slide_cost (hs : s.Nonempty) (hb : 0 ≤ b) (hL : fits s D L m)
    (Q : ℕ) (P : ℕ → ℕ) (hX : refines s U X) (hZ : refines s U Z) (hm : a+k = m) :
    (∑ j ∈ range a, avg s (fun x =>
      localScore Q b (cell s (past Q j X (raw Q P L m) Z) x) P D L U j k m)) ≤
      k * (score Q b s P D L m + b * info s (letters L m) U) := by
  rw [← partialScore_end]
  refine le_trans (sum_le_sum ?_) (slide _ hm (partialScore_bounds hs hb hL Q P U))
  intro j hj
  refine avg_localScore _ _ _ _ _ _ _ _ _ ?_ ?_ hs
  · have h₁ := (refines.of_pair_left s (letters L j) U).trans
      (old_letters s Q P L (by have := mem_range.mp hj; omega : j ≤ m))
    have h₂ : refines s (pair (letters L j) U) (low Q j Z) := by
      intro x hx y hy h
      exact congrArg (· % Q ^ j) (hZ x hx y hy (congrArg Prod.snd h))
    exact (h₁.both h₂).both ((refines.of_pair_right _ _ _).trans hX)
  · exact (refines.of_pair_left _ _ _).trans (refines.of_pair_left _ _ _)

def activity (Q j k : ℕ) (s : Finset Ω) (X : Ω → B') (Y Z : Ω → ℕ) :=
  cond s (fun x => window Q j k Z x % Q) (past Q j X Y Z)

theorem carry_activity (hs : s.Nonempty) (hQ : 0 < Q) (hk : 0 < k)
    (X : Ω → B') (Y Z : Ω → ℕ) (hm : a+k = m) :
    cond s (low Q m Z) X ≤ (∑ j ∈ range a, activity Q j k s X Y Z) +
      (k : ℝ) * log (Q : ℝ) + cinfo s (low Q m Y) (low Q m Z) X := by
  let U := pair (low Q m Y) X
  let g (j : ℕ) := cond s (low Q j Z) U
  have hzero : g 0 = 0 := by
    apply le_antisymm _ (cond_nonneg _ _ _)
    have he : low Q 0 Z = (fun _ => 0) := by
      funext t
      rw [low, pow_zero, Nat.mod_one]
    exact (cond_le hs _ _).trans_eq (by rw [he, H_const])
  have hsum : g a ≤ ∑ j ∈ range a, activity Q j k s X Y Z := by
    have ht : (∑ j ∈ range a, (g (j+1) - g j)) = g a := by
      rw [sum_range_sub, hzero, sub_zero]
    rw [← ht]
    refine sum_le_sum fun j hj => ?_
    have hlow := low_refines s Y Q (show j ≤ m by have := mem_range.mp hj; omega)
    have hpr : refines s (pair (low Q j Z) U) (past Q j X Y Z) := by
      intro x hx y hy h
      have he : U x = U y := congrArg Prod.snd h
      have hy' : low Q j Y x = low Q j Y y := hlow x hx y hy (congrArg Prod.fst he)
      have hz' : low Q j Z x = low Q j Z y := congrArg Prod.fst h
      have hx' : X x = X y := congrArg Prod.snd he
      exact Prod.ext (Prod.ext hy' hz') hx'
    have he : (fun x => window Q j k Z x % Q) = window Q j 1 Z :=
      funext fun _ => mod_block_first hk
    rw [activity, he, show g (j+1) = _ from cond_next s U Z Q j 1]
    change cond s (window Q j 1 Z) _ + g j - g j ≤ _
    rw [add_sub_cancel_right]
    exact cond_mono hpr _
  have ht : g m ≤ (k : ℝ) * log (Q : ℝ) + g a := by
    have h := cond_next s U Z Q a k
    rw [hm] at h
    exact h.trans_le (add_le_add ((cond_le hs _ _).trans (window_H_le hs hQ Z a k)) le_rfl)
  rw [cinfo_eq']
  change cond s (low Q m Z) X ≤ _ + (cond s (low Q m Z) X - g m)
  linarith only [ht, hsum]

end Erdos1110.Native

end
end AntichainBlocks

section AntichainIndependence

/-!
# A finite quantitative independence test

Two low digits with appreciable mass give a translate in the row group.
If both block informations are tiny, the label mass varies little along
this translate. Its first Q^k iterates are distinct modulo Q^(k+1), so
no atom can be much larger than 1/Q^k.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110.Native

variable {Ω A B : Type} {s : Finset Ω} {X : Ω → A} {Y : Ω → B}
  {u : Finset A} {v : Finset B}

def loss (p q : ℝ) : ℝ := q - p - p * (log q - log p)

private theorem loss_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1)
    (hq' : q ≤ 1) (h : 0 < p → 0 < q) :
    (p - q)^2 ≤ 4 * loss p q := by
  unfold loss
  rcases hp.eq_or_lt with he | he
  · subst p
    nlinarith
  have hsq := Real.sqrt_pos.mpr (h he)
  have hsp := Real.sqrt_pos.mpr he
  have hl := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  rw [log_div hsq.ne' hsp.ne', log_sqrt hq, log_sqrt hp] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp
  have aux : p * (√q / √p) = √p * √q := by
    rw [← mul_div_assoc, div_eq_iff hsp.ne', mul_right_comm, Real.mul_self_sqrt hp]
  rw [mul_sub p _ 1, mul_one, aux] at hm
  have hg : (√p - √q)^2 ≤ q - p - p * (log q - log p) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have hs : (√p + √q)^2 ≤ 4 := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (√p - √q)]
  calc
    _ = (√p + √q)^2 * (√p - √q)^2 := by
      rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
    _ ≤ 4 * (√p - √q)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by norm_num)

private theorem info_sum (hs : s.Nonempty) (hu : ∀ x ∈ s, X x ∈ u)
    (hv : ∀ x ∈ s, Y x ∈ v) :
    ∑ ab ∈ u ×ˢ v, loss (mass s (pair X Y) ab) (mass s X ab.1 * mass s Y ab.2) =
      info s X Y := by
  have hp (x : Ω) (hx : x ∈ s) : pair X Y x ∈ u ×ˢ v :=
    mem_product.mpr ⟨hu x hx,hv x hx⟩
  let f (ab : A × B) := log (mass s X ab.1 * mass s Y ab.2) - log (mass s (pair X Y) ab)
  have hsum : (∑ ab ∈ u ×ˢ v, mass s X ab.1 * mass s Y ab.2) = 1 := by
    simp only [sum_product, ← mul_sum, mass_sum hs hv, mul_one, mass_sum hs hu]
  have he : ∑ ab ∈ u ×ˢ v, mass s (pair X Y) ab * f ab = -info s X Y := by
    rw [← avg_by hp, info, H, H, H, ← avg_add, ← avg_sub, ← neg_eq_iff_eq_neg]
    rw [show -avg s (fun x => f (pair X Y x)) = avg s (fun x => - f (pair X Y x)) by
      rw [avg, avg, sum_neg_distrib, neg_div]]
    refine avg_congr fun x hx => ?_
    simp only [f, pair, Real.log_mul (mass_pos hx X).ne' (mass_pos hx Y).ne']
    ring
  unfold loss
  rw [sum_sub_distrib, sum_sub_distrib, hsum, mass_sum hs hp, sub_self, zero_sub]
  exact neg_eq_iff_eq_neg.mpr he

theorem info_point (hs : s.Nonempty) (hu : ∀ x ∈ s, X x ∈ u)
    (hv : ∀ x ∈ s, Y x ∈ v) {a : A} {b : B} (ha : a ∈ u) (hb : b ∈ v) :
    (mass s (pair X Y) (a,b) - mass s X a * mass s Y b)^2 ≤ 4 * info s X Y := by
  have h (ab : A × B) :
      (mass s (pair X Y) ab - mass s X ab.1 * mass s Y ab.2)^2 ≤
      4 * loss (mass s (pair X Y) ab) (mass s X ab.1 * mass s Y ab.2) := by
    refine loss_bound (mass_nonneg _ _ _) (mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _))
      (mass_le_one _ _ _) ((mul_le_of_le_one_left (mass_nonneg _ _ _) (mass_le_one _ _ _)).trans
      (mass_le_one _ _ _)) ?_
    intro hp
    obtain ⟨x, hx, hxy⟩ := mass_support hp
    subst ab
    exact mul_pos (mass_pos hx X) (mass_pos hx Y)
  have h0 (ab : A × B) (_ : ab ∈ u ×ˢ v) :
      0 ≤ loss (mass s (pair X Y) ab) (mass s X ab.1 * mass s Y ab.2) := by
    linarith [(sq_nonneg _).trans (h ab)]
  rw [← info_sum hs hu hv]
  exact (h (a,b)).trans (mul_le_mul_of_nonneg_left
    (single_le_sum h0 (mem_product.mpr ⟨ha,hb⟩)) (by norm_num))

section Active

variable {Y : Ω → ℕ} {Q m : ℕ} {α : ℝ}

private theorem log_tangent {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) :
    -(p * log p) ≤ t + p * |log t| := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa using ht.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht h)
  rw [Real.log_div ht.ne' h.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hp
  rw [mul_sub p _ 1, mul_div_cancel₀ _ h.ne', mul_one] at hm
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs (log t)) hp]

private theorem log_tangent_one {p : ℝ} (hp : 0 ≤ p) : -(p * log p) ≤ 1 - p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hp
  rwa [mul_sub p _ 1, mul_inv_cancel₀ h.ne', mul_one, mul_neg] at hm

private theorem almost_constant (hs : s.Nonempty) (hy : ∀ x ∈ s, Y x ∈ range Q)
    {r : ℕ} (hr : r ∈ range Q) {t : ℝ} (ht : 0 < t) :
    H s Y ≤ Q * t + (1 + |log t|) * (1 - mass s Y r) := by
  let p := mass s Y
  have hr' : (∑ a ∈ range Q, if r = a then (0 : ℝ) else p a) = 1 - p r := by
    have hs' := mass_sum hs hy
    calc
      _ = ∑ a ∈ range Q, (p a - if r = a then p r else 0) := by
        refine sum_congr rfl fun a _ => ?_
        by_cases h : r = a <;> simp [h]
      _ = _ := by simp [sum_sub_distrib, hr, p, hs']
  rw [H_by hy, entropy]
  calc
    _ ≤ ∑ a ∈ range Q,
        (t + (if r = a then 1 - p r else 0) +
          |log t| * (if r = a then 0 else p a)) := by
      refine sum_le_sum fun a _ => ?_
      by_cases h : r = a
      · subst a
        simp only [ite_true, mul_zero, add_zero]
        exact (log_tangent_one (mass_nonneg _ _ _)).trans
          (le_add_of_nonneg_left ht.le)
      · simp only [ite_eq_right h, add_zero]
        rw [mul_comm |log t|]
        exact log_tangent (mass_nonneg _ _ _) ht
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, hr', show (∑ a ∈ range Q, if r = a then 1 - p r else 0) = 1 - p r by simp [hr]]
      unfold p
      ring

private theorem outside_mass (hs : s.Nonempty) (hy : ∀ x ∈ s, Y x ∈ range m)
    {r : ℕ} {β : ℝ} (hβ : 0 < β)
    (h : ∀ b < m, b % Q ≠ r → mass s Y b < β) :
    1 - mass s (fun x => Y x % Q) r ≤ m * β := by
  have he : mass s (fun x => Y x % Q) r =
      ∑ b ∈ range m, mass s Y b * (if b % Q = r then (1 : ℝ) else 0) := by
    rw [mass_filter]
    refine Eq.trans (avg_congr ?_) (avg_by hy (fun b => if b % Q = r then (1 : ℝ) else 0))
    intro x hx
    by_cases h' : Y x % Q = r <;> simp [h']
  rw [he]
  calc
    _ = ∑ b ∈ range m, (mass s Y b - mass s Y b * (if b % Q = r then (1 : ℝ) else 0)) := by
      rw [sum_sub_distrib, mass_sum hs hy]
    _ ≤ ∑ _i ∈ range m, β := by
      refine sum_le_sum fun b hb => ?_
      by_cases he : b % Q = r
      · simp [he, hβ.le]
      · simpa [he] using (h b (mem_range.mp hb) he).le
    _ = _ := by simp

private theorem active_digits (hQ : 0 < Q) (hm : 0 < m) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {Ω : Type} (s : Finset Ω) (Y : Ω → ℕ), s.Nonempty →
      (∀ x ∈ s, Y x ∈ range m) → α ≤ H s (fun x => Y x % Q) →
      ∃ b ∈ range m, ∃ d ∈ range m, b % Q ≠ d % Q ∧ β ≤ mass s Y b ∧ β ≤ mass s Y d := by
  let t := α / (2 * Q)
  have ht : 0 < t := by unfold t; positivity
  let C := 1 + |log t|
  have hc : 0 < C := by unfold C; positivity
  let β := α / (4 * C * m)
  have hβ : 0 < β := by unfold β; positivity
  refine ⟨β,hβ,?_⟩
  intro Ω s Y hs hy hh
  have get (r : ℕ) (hr : r ∈ range Q) :
      ∃ b ∈ range m, b % Q ≠ r ∧ β ≤ mass s Y b := by
    by_contra! h
    have hu := (almost_constant hs (fun x _ => mem_range.mpr (Nat.mod_lt (Y x) hQ)) hr ht)
    have hv := outside_mass hs hy hβ (Q := Q) (r := r)
      (fun b hb => h b (mem_range.mpr hb))
    have h₁ : Q * t = α / 2 := by unfold t; field_simp
    have h₂ : C * (m * β) = α / 4 := by unfold β; field_simp
    have h₃ := (hh.trans hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hc.le))
    rw [h₁, h₂] at h₃
    linarith
  obtain ⟨b, hb, _, hb'⟩ := get 0 (mem_range.mpr hQ)
  obtain ⟨d, hd, h, hd'⟩ := get (b % Q) (mem_range.mpr (Nat.mod_lt b hQ))
  exact ⟨b,hb,d,hd,h.symm,hb',hd'⟩

end Active

section Translate

variable {X Y T : Ω → ℕ} {m b d c : ℕ} {β τ : ℝ}

private theorem mass_eq {E F : Type} {f : Ω → E} {g : Ω → F} {u : E} {v : F}
    (h : ∀ x ∈ s, f x = u ↔ g x = v) : mass s f u = mass s g v := by
  rw [mass, mass]
  refine congrArg (fun z : Finset Ω => (z.card : ℝ) / s.card) ?_
  ext x
  rw [mem_filter, mem_filter]
  exact and_congr_right (h x)

private theorem translated_mass (hx : ∀ x ∈ s, X x ∈ range m)
    (he : ∀ x ∈ s, T x = (X x + Y x + c) % m) {a : ℕ} (ha : a ∈ range m) (b : ℕ) :
    mass s (pair X Y) (a,b) = mass s (pair T Y) ((a+b+c)%m,b) := by
  refine mass_eq ?_
  · intro x h
    simp only [pair, Prod.mk.injEq, he x h]
    constructor
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₁,h₂⟩
      rw [h₂] at h₁
      have hm : X x ≡ a [MOD m] :=
        Nat.ModEq.add_right_cancel' b (Nat.ModEq.add_right_cancel' c h₁)
      exact ⟨hm.eq_of_lt_of_lt (mem_range.mp (hx x h)) (mem_range.mp ha), h₂⟩

private theorem near_translate (hs : s.Nonempty) (hm : 0 < m)
    (hx : ∀ x ∈ s, X x ∈ range m) (hy : ∀ x ∈ s, Y x ∈ range m)
    (he : ∀ x ∈ s, T x = (X x + Y x + c) % m)
    (hβ : 0 < β) (hτ : 0 < τ)
    (hi : 4 * info s X Y ≤ τ ^ 2) (hj : 4 * info s T Y ≤ τ ^ 2)
    (hb : b ∈ range m) (hb' : β ≤ mass s Y b) {a : ℕ} (ha : a ∈ range m) :
    |mass s X a - mass s T ((a+b+c)%m)| ≤ 2 * τ / β := by
  have ht (x : Ω) (h : x ∈ s) : T x ∈ range m := by
    rw [he x h]
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have aux {z : ℝ} (h : z ^ 2 ≤ τ ^ 2) : -τ ≤ z ∧ z ≤ τ :=
    abs_le.mp (le_of_sq_le_sq (by rw [sq_abs]; exact h) hτ.le)
  have i := aux ((info_point hs hx hy ha hb).trans hi)
  have j := aux ((info_point hs ht hy (mem_range.mpr (Nat.mod_lt (a+b+c) hm)) hb).trans hj)
  rw [translated_mass hx he ha b] at i
  have h : |(mass s X a - mass s T ((a+b+c)%m)) * mass s Y b| ≤ 2 * τ := by
    rw [abs_le]
    constructor <;> linarith only [i.1, i.2, j.1, j.2]
  rw [abs_mul, abs_of_pos (hβ.trans_le hb')] at h
  exact (le_div_iff₀ hβ).mpr ((mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans h)

private theorem near_shift (hs : s.Nonempty) (hm : 0 < m)
    (hx : ∀ x ∈ s, X x ∈ range m) (hy : ∀ x ∈ s, Y x ∈ range m)
    (he : ∀ x ∈ s, T x = (X x + Y x + c) % m)
    (hβ : 0 < β) (hτ : 0 < τ)
    (hi : 4 * info s X Y ≤ τ ^ 2) (hj : 4 * info s T Y ≤ τ ^ 2)
    (hb : b ∈ range m) (hb' : β ≤ mass s Y b)
    (hd : b + d ∈ range m) (hd' : β ≤ mass s Y (b+d)) {a : ℕ} (ha : a ∈ range m) :
    mass s X a ≤ mass s X ((a+d)%m) + 4 * τ / β := by
  have ha' : (a+d) % m ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
  have i := (abs_le.mp (near_translate hs hm hx hy he hβ hτ hi hj hd hd' ha)).2
  have j := (abs_le.mp (near_translate hs hm hx hy he hβ hτ hi hj hb hb' ha')).1
  have ha'' : ((a+d)%m + b + c) % m = (a + (b+d) + c) % m := by
    rw [add_assoc ((a+d)%m), Nat.mod_add_mod]
    ac_rfl
  rw [ha''] at j
  rw [show 4 * τ / β = 2 * τ / β + 2 * τ / β by ring]
  linarith only [i,j]

end Translate

section Gap

variable {X Y T : Ω → ℕ} {Q k d c : ℕ} {κ α η : ℝ}

private theorem shift_bound (hQ : RowPower Q) (hq : 1 < Q)
    (hs : s.Nonempty) (hx : ∀ x ∈ s, X x ∈ range (Q ^ (k + 1)))
    (hd : ¬ Q ∣ d) (hκ : 0 ≤ κ)
    (hi : ∀ a ∈ range (Q ^ (k + 1)), mass s X a ≤
      mass s X ((a+d) % Q ^ (k + 1)) + κ) {a : ℕ} (ha : a ∈ range (Q ^ (k + 1))) :
    mass s X a ≤ 1 / ((Q ^ k : ℕ) : ℝ) + ((Q ^ k : ℕ) : ℝ) * κ := by
  let m := Q ^ (k+1)
  let N := Q ^ k
  have hq' : 0 < Q := by omega
  have hm : 0 < m := Nat.pow_pos hq'
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  let f (i : ℕ) := (a + i * d) % m
  have hf (i : ℕ) : f i ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
  have hiter (i : ℕ) : mass s X a - i * κ ≤ mass s X (f i) := by
    induction i with
    | zero => simp [f, m, Nat.mod_eq_of_lt (mem_range.mp ha)]
    | succ i ih =>
      have hstep := hi _ (hf i)
      have he : f (i+1) = (f i + d) % m := by
        simp only [f, Nat.succ_mul, ← add_assoc, Nat.mod_add_mod]
      rw [he, Nat.cast_succ]
      change mass s X (f i) ≤ mass s X ((f i + d) % m) + κ at hstep
      linarith only [hstep, ih]
  have hupper : (N : ℝ) * (mass s X a - (N : ℝ) * κ) ≤ 1 := by
    calc
      _ = ∑ _i ∈ range N, (mass s X a - (N : ℝ) * κ) := by simp only [sum_const, nsmul_eq_mul, card_range]
      _ ≤ ∑ i ∈ range N, mass s X (f i) := by
        refine sum_le_sum fun i h => le_trans ?_ (hiter i)
        exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast
          (mem_range.mp h).le) hκ)
      _ = ∑ j ∈ (range N).image f, mass s X j := (sum_image (shift_injOn hQ hd a k)).symm
      _ ≤ ∑ j ∈ range m, mass s X j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mass_nonneg _ _ _
        intro j hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact hf i
      _ = 1 := mass_sum hs hx
  rw [mul_comm] at hupper
  exact sub_le_iff_le_add.mp ((le_div_iff₀ hn).mpr hupper)

/-- Small mutual information on both sides of a translated sum would
make a block with deficient entropy almost uniform. -/
theorem block_gap (hQ : RowPower Q) (hq : 1 < Q) (hα : 0 < α)
    (hη : η < log ((Q ^ k : ℕ) : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {Ω : Type} (s : Finset Ω) (X Y T : Ω → ℕ) (c : ℕ),
      s.Nonempty → (∀ x ∈ s, X x ∈ range (Q ^ (k+1))) →
      (∀ x ∈ s, Y x ∈ range (Q ^ (k+1))) →
      (∀ x ∈ s, T x = (X x + Y x + c) % Q ^ (k+1)) →
      α ≤ H s (fun x => Y x % Q) → H s X ≤ η →
      ρ ≤ info s X Y + info s T Y := by
  let m := Q ^ (k+1)
  let N := ((Q ^ k : ℕ) : ℝ)
  have hq' : 0 < Q := by omega
  have hm : 0 < m := Nat.pow_pos hq'
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨β,hβ,hb⟩ := active_digits hq' hm hα
  have he : 1 / N < exp (-η) := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ hn (exp_pos η)).mpr ((lt_log_iff_exp_lt hn).mp hη)
  let τ := ((exp (-η) - 1 / N) / 2) * β / (4 * N)
  have hτ : 0 < τ := by
    have h := sub_pos.mpr he
    unfold τ
    positivity
  have htol : N * (4 * τ / β) = (exp (-η) - 1 / N) / 2 := by
    unfold τ
    field_simp
  refine ⟨τ ^ 2 / 4, by positivity, ?_⟩
  intro Ω s X Y T c hs hx hy ht hh hu
  by_contra! h
  have h₁ : 4 * info s X Y ≤ τ ^ 2 := by linarith only [h, info_nonneg hs T Y]
  have h₂ : 4 * info s T Y ≤ τ ^ 2 := by linarith only [h, info_nonneg hs X Y]
  obtain ⟨i, hi, j, hj, hij, pi, pj⟩ := hb s Y hs hy hh
  obtain ⟨b, e, hb', he', hbe, pb, pe, hle⟩ :
      ∃ b e, b ∈ range m ∧ e ∈ range m ∧ b % Q ≠ e % Q ∧
        β ≤ mass s Y b ∧ β ≤ mass s Y e ∧ b ≤ e := by
    rcases le_total i j with h|h
    · exact ⟨i,j,hi,hj,hij,pi,pj,h⟩
    · exact ⟨j,i,hj,hi,hij.symm,pj,pi,h⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hd : ¬ Q ∣ d := by
    rintro ⟨z,rfl⟩
    exact hbe (Nat.add_mul_mod_self_left b Q z).symm
  have hmass (a : ℕ) (ha : a ∈ range m) :
      mass s X a ≤ 1 / N + (exp (-η) - 1 / N) / 2 := by
    rw [← htol]
    exact shift_bound hQ hq hs hx hd (by positivity)
      (fun _ ha' => near_shift hs hm hx hy ht hβ hτ h₁ h₂ hb' pb he' pe ha') ha
  have hle' : -log (1 / N + (exp (-η) - 1 / N) / 2) ≤ H s X := by
    exact le_avg hs fun x hx' => neg_le_neg (log_le_log (mass_pos hx' X) (hmass _ (hx x hx')))
  have hlo : 0 < 1 / N + (exp (-η) - 1 / N) / 2 := by
    linarith [one_div_pos.mpr hn]
  have hlt := log_lt_log hlo (show 1 / N + (exp (-η) - 1 / N) / 2 < exp (-η) by linarith)
  rw [log_exp] at hlt
  linarith only [hu, hle', hlt]

end Gap

end Erdos1110.Native

end
end AntichainIndependence

section AntichainPenalty

/-! Charging a digit of carry entropy against the cost and both informations. -/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110.Native

variable {Ω A B' : Type} {s : Finset Ω} {Q B n m j k a : ℕ} {P : ℕ → ℕ}
  {D : ℕ → Finset ℕ} {L : Ω → ℕ → ℕ} {b v α η ρ μ ξ : ℝ}
  {U : Ω → A} {X : Ω → B'} {Y Z T : Ω → ℕ}

def forces (Q k : ℕ) (α η ρ : ℝ) : Prop :=
  ∀ {Ω : Type} (s : Finset Ω) (X Y T : Ω → ℕ) (c : ℕ),
    s.Nonempty → (∀ x ∈ s, X x ∈ range (Q ^ k)) →
    (∀ x ∈ s, Y x ∈ range (Q ^ k)) →
    (∀ x ∈ s, T x = (X x + Y x + c) % Q ^ k) →
    α ≤ H s (fun x => Y x % Q) → H s X ≤ η →
    ρ ≤ info s X Y + info s T Y

theorem forces_exists (hQ : RowPower Q) (hq : 1 < Q) (hk : 0 < k) (hα : 0 < α)
    (hη : η < ((k : ℝ) - 1) * log (Q : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ forces Q k α η ρ := by
  cases k with
  | zero => omega
  | succ k =>
    refine block_gap hQ hq hα ?_
    simpa only [Nat.cast_succ, add_sub_cancel_right, Nat.cast_pow, log_pow] using hη

private theorem pay {d e h i : ℝ}
    (hq : d ≤ log (Q : ℝ)) (hh : h ≤ e) (he : k * v ≤ e) (hi : 0 ≤ i)
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ)
    (hc : k * log (Q : ℝ) ≤ μ * (η - k * v))
    (hρ : k * log (Q : ℝ) ≤ ξ * ρ)
    (hforce : α ≤ d → h ≤ η → ρ ≤ i) :
    k * d ≤ k * α + μ * (e - k * v) + ξ * i := by
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hα
  have h₂ := mul_nonneg hμ (sub_nonneg.mpr he)
  have h₃ := mul_nonneg hξ hi
  rcases le_total d α with h|h'
  · exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
      ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))
  have hl := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) k)
  rcases le_total h η with hh'|hh'
  · have hp := mul_le_mul_of_nonneg_left (hforce h' hh') hξ
    linarith only [hp, h₁, h₂, hl, hρ]
  · have hp := mul_le_mul_of_nonneg_left (sub_le_sub (hh'.trans hh) (le_refl (k*v))) hμ
    linarith only [hp, h₁, h₃, hl, hc]

def stepCost (Q : ℕ) (b : ℝ) (s : Finset Ω) (P : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (L : Ω → ℕ → ℕ) (U : Ω → A) (X : Ω → B') (Z : Ω → ℕ) (j k m : ℕ) :=
  avg s (fun x => localScore Q b (cell s (past Q j X (raw Q P L m) Z) x) P D L U j k m)

def stepInfo (Q j k : ℕ) (s : Finset Ω) (X : Ω → B') (Y Z : Ω → ℕ) :=
  cinfo s (window Q j k Y) (window Q j k Z) (past Q j X Y Z)

theorem window_penalty (hQ : 0 < Q) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ) (hforce : forces Q k α η ρ)
    (hc : k * log (Q : ℝ) ≤ μ * (η - k * v))
    (hρ : k * log (Q : ℝ) ≤ ξ * ρ)
    (hl : lower Q B b k (k * v)) (hj : j+k ≤ m) (hs : s.Nonempty)
    (hv : ValidProfile Q B m P D) (hL : fits s D L m)
    (U : Ω → A) (X : Ω → B') (Z : Ω → ℕ) :
    let Y := raw Q P L m
    k * activity Q j k s X Y Z ≤ k * α +
      μ * (stepCost Q b s P D L U X Z j k m - k * v) +
      ξ * (stepInfo Q j k s X Y Z + stepInfo Q j k s X (addObs Y Z) Z) := by
  intro Y
  let W := past Q j X Y Z
  let A₁ := window Q j k Y
  let B₁ := window Q j k Z
  let C₁ := window Q j k (addObs Y Z)
  have hpay (x : Ω) (hx : x ∈ s) :
      k * H (cell s W x) (fun t => B₁ t % Q) ≤
      k * α + μ * (localScore Q b (cell s W x) P D L U j k m - k * v) +
      ξ * (info (cell s W x) A₁ B₁ + info (cell s W x) C₁ B₁) := by
    have hh := cell_nonempty hx W
    have hL' := hL.subset (cell_subset s W x)
    have hu : H (cell s W x) (fun t => B₁ t % Q) ≤ log (Q : ℝ) := by
      simpa only [card_range] using H_le hh
        (X := fun t => B₁ t % Q) (u := range Q) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hQ))
    refine pay hu (H_le_localScore hh hb hL' hj Q P U)
      (hl.localScore hh hQ hv hL' hj U)
      (add_nonneg (info_nonneg hh _ _) (info_nonneg hh _ _))
      hα hμ hξ hc hρ ?_
    refine hforce _ A₁ B₁ C₁ ((Y x % Q ^ j + Z x % Q ^ j) / Q ^ j) hh
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hQ)))
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hQ))) ?_
    intro t ht
    have he := (mem_cell.mp ht).2
    have hy : Y t % Q ^ j = Y x % Q ^ j := congrArg Prod.fst (congrArg Prod.fst he)
    have hz : Z t % Q ^ j = Z x % Q ^ j := congrArg Prod.snd (congrArg Prod.fst he)
    exact (block_add (x := Y t) (y := Z t) (j := j) (k := k) hQ).trans (by
      rw [hy,hz]; rfl)
  have h := avg_mono hpay
  rw [avg_mul, avg_add, avg_add, avg_const hs, avg_mul, avg_sub, avg_const hs,
    avg_mul, avg_add, ← cinfo_eq_avg, ← cinfo_eq_avg, ← cond_eq_avg] at h
  unfold stepInfo
  rw [cinfo_congr (window Q j k (addObs Y Z)) _ (past_eq s Q j X Y Z)]
  exact h

theorem summed_penalty (hQ : 0 < Q) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ) (hforce : forces Q k α η ρ)
    (hc : k * log (Q : ℝ) ≤ μ * (η - k * v))
    (hρ : k * log (Q : ℝ) ≤ ξ * ρ)
    (hl : lower Q B b k (k * v)) (hk : 0 < k) (hm : a + k = m) (hs : s.Nonempty)
    (hv : ValidProfile Q B m P D) (hL : fits s D L m)
    (hX : refines s U X) (hZ : refines s U Z) :
    let Y := raw Q P L m
    let I := cinfo s (low Q m Y) (low Q m Z) X
    let J := cinfo s (low Q m (addObs Y Z)) (low Q m Z) X
    cond s (low Q m Z) X ≤
      (a * α + μ * (score Q b s P D L m + b * info s (letters L m) U - a * v) +
      ξ * (I + J)) + k * log (Q : ℝ) + I := by
  intro Y I J
  have hp (j : ℕ) (hj : j ∈ range a) :=
    window_penalty hQ hb hα hμ hξ hforce hc hρ hl
      (show j + k ≤ m from by have := mem_range.mp hj; omega) hs hv hL U X Z
  have ht := sum_le_sum hp
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range,
    ← mul_sum] at ht
  have hcost := slide_cost hs hb hL Q P hX hZ hm
  have hi := slide_info s X Y Z Q hm
  have hj := slide_info s X (addObs Y Z) Z Q hm
  have hle := ht.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hcost le_rfl) hμ))
    (mul_le_mul_of_nonneg_left (add_le_add hi hj) hξ))
  apply le_trans (carry_activity hs hQ hk X Y Z hm)
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk)
  apply le_trans hle
  dsimp only [I, J, Y]
  exact le_of_eq (by ring)

/-- One finite inequality for the two near-minimal pieces. The ends are
kept explicitly. The first-information loss is charged to the suffix
word only once. -/
theorem split_penalty (hQ : 1 < Q) (hb : 1 ≤ b) (hα : 0 ≤ α)
    (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ) (hforce : forces Q k α η ρ)
    (hc : k * log (Q : ℝ) ≤ μ * (η - k * v))
    (hρ : k * log (Q : ℝ) ≤ ξ * ρ)
    (hl : lower Q B b k (k * v)) (hn : 0 < n) (hm : 2 * B * n ≤ m)
    (hk : 0 < k) (ha : a + k = m) (hs : s.Nonempty)
    (hv : ValidProfile Q B (n+m) P D) (hL : fits s D L (n+m)) :
    let U := letters L n
    let V := letters (skipL n L) m
    let X := label Q P L n
    let Y := raw Q (dropN n P) (skipL n L) m
    let Z := carry Q P L n m
    let I := info s U V
    let J := cinfo s (low Q m (addObs Y Z)) U X
    n * log (Q : ℝ) - score Q b s P D L n ≤
      (a * α + μ * (score Q b s (dropN n P) (dropN n D) (skipL n L) m + b * I - a * v) +
      ξ * (I + J)) + k * log (Q : ℝ) + I := by
  intro U V X Y Z I J
  have ux : refines s U X := letter_label _ _ _ _ _
  have uz : refines s U Z := letter_carry _ _ _ _ _ _
  have vy : refines s V (low Q m Y) := letter_label _ _ _ _ _
  have uz' : refines s (pair U X) (low Q m Z) :=
    fun x hx y hy he => congrArg (· % Q ^ m) (uz x hx y hy (congrArg Prod.fst he))
  have hI : cinfo s (low Q m Y) (low Q m Z) X ≤ I := by
    refine (cinfo_mono _ uz').trans ((cinfo_le_info hs _ ux).trans ?_)
    rw [info_comm]
    exact info_mono _ vy
  have hJ : cinfo s (low Q m (addObs Y Z)) (low Q m Z) X ≤ J := cinfo_mono _ uz'
  have hsum := summed_penalty (by omega : 0 < Q) (le_trans zero_le_one hb) hα
    hμ hξ hforce hc hρ hl hk ha hs
    (valid_drop hv (j := n) le_rfl) (hL.drop le_rfl) ux uz
  have h₁ := (carry_cond hQ hb hn hm hs hv hL).trans hsum
  rw [info_comm s (letters (skipL n L) m) U] at h₁
  refine h₁.trans ?_
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hI hJ) hξ)) le_rfl) hI

end Erdos1110.Native

end
end AntichainPenalty

section AntichainTransport

/-!
# Uniform native transport

This argument only counts finite sets of words. It avoids any weak limit
of distributions or empirical realisation of an arbitrary distribution.
For a putative rate strictly below the target, first fix a short block,
then use a second, much longer, block to obtain a strict improvement.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos1110
namespace Native

variable {Q B n m k a : ℕ} {b r v q d α η ρ μ ξ M z L : ℝ}

private theorem lower_increase (hQ : 1 < Q) (hb : 1 ≤ b)
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hξ : 0 ≤ ξ)
    (hforce : forces Q k α η ρ)
    (hc : k * log (Q : ℝ) ≤ μ * (η - k * v))
    (hρ : k * log (Q : ℝ) ≤ ξ * ρ)
    (hl : lower Q B b k (k * v))
    (hn : 0 < n) (hk : 0 < k) (ha : a+k=m)
    (hm : m=(2*B+1)*n)
    (hM : 1 ≤ M) (hμM : μ ≤ M) (hξM : ξ ≤ M) (hiM : μ*b + ξ + 1 ≤ M*(b-1))
    (hr : r ≤ L) (hv : v ≤ L)
    (hu : lower Q B b n (n*r)) (hw : lower Q B b m (m*r))
    (hd : d = log (Q : ℝ) - L)
    (hα' : ((2*B+1:ℕ):ℝ)*α = d/8)
    (hv' : μ*((2*B+1:ℕ):ℝ)*(L-v) ≤ d/8)
    (hk' : k*(μ*L+log (Q : ℝ)) ≤ n*(d/4))
    (hz : M*(1+((2*B+1:ℕ):ℝ))*z = d/2) :
    lower Q B b (n+m) ((n+m : ℕ)*(r+z)) := by
  intro Ω s P D R hs hval hR
  have hmn : 2*B*n ≤ m := by rw [hm, Nat.add_mul]; omega
  have hm' : (m:ℝ) = ((2*B+1:ℕ):ℝ)*n := by exact_mod_cast hm
  have ha' : (a:ℝ) + k = m := by exact_mod_cast ha
  rw [Nat.cast_add]
  apply penalty_increase (lt_of_lt_of_le zero_lt_one hM) (Nat.cast_nonneg n)
    hm' hd hα' hv' hk' hz
  exact penalty_compress hα hμ hM hμM hξM hiM
    (Nat.cast_nonneg n) (Nat.cast_nonneg m) (Nat.cast_nonneg k) ha' hr hv
    (hu s P D R hs (valid_take hval (by omega)) (hR.take (by omega)))
    (hw s _ _ _ hs (valid_drop hval (j := n) le_rfl) (hR.drop le_rfl))
    (info_nonneg hs _ _) (cinfo_nonneg _ _ _ _)
    (score_split s R (by omega) hval b)
    (split_penalty hQ hb hα hμ hξ hforce hc hρ hl hn hmn hk ha hs hval hR)

/-- Every strictly subcritical rate occurs at a finite block length. -/
theorem rate_exists (hQ : RowPower Q) (hq : 1 < Q) (hb : 1 < b)
    (hr : r < log (Q : ℝ)) (B : ℕ) : Achievable Q B b r := by
  by_contra hbad
  let S := {v : ℝ | Achievable Q B b v}
  have hz : (0 : ℝ) ∈ S :=
    ⟨1,by omega,by rw [mul_zero]; exact lower_zero Q B (le_trans zero_le_one hb.le) 1⟩
  have hS : S.Nonempty := ⟨0,hz⟩
  have hbound : ∀ v ∈ S, v ≤ r := by
    intro v hv
    exact le_of_not_ge (fun h => hbad (Achievable.weaken hv h))
  have hbd : BddAbove S := ⟨r,fun v hv => hbound v hv⟩
  let L := sSup S
  let q := log (Q : ℝ)
  let d := q-L
  let C := 2*B+1
  have hL : L < q := (csSup_le hS hbound).trans_lt hr
  have hd : 0 < d := sub_pos.mpr hL
  have hq' : 0 < q := log_pos (by exact_mod_cast hq)
  have hQ' : 0 < Q := by omega
  have hC : 0 < (C:ℝ) := by exact_mod_cast Nat.succ_pos _
  let α := d/8/C
  let μ := 2*q/d
  have hα : 0 < α := by unfold α; positivity
  have hα' : (C:ℝ)*α = d/8 := mul_div_cancel₀ _ hC.ne'
  have hμ : 0 < μ := by unfold μ; positivity
  have hμ' : μ*d = 2*q := div_mul_cancel₀ _ hd.ne'
  obtain ⟨v,hv,h₁⟩ := exists_lt_of_lt_csSup hS
    (sub_lt_self L (show 0 < d / 8 / (μ*C) by positivity))
  have hv' : μ*C*(L-v) ≤ d/8 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < μ*C)]
    change L - d / 8 / (μ*C) < v at h₁
    linarith only [h₁]
  have hvL : v ≤ L := le_csSup hbd hv
  obtain ⟨k,hk,_,hk',hl⟩ := Achievable.large hv hQ' hb.le hd 0 (2*q)
  let η := k*(L+d/2)
  have hη : η < ((k:ℝ)-1)*q := by
    unfold η
    dsimp [d] at hk' ⊢
    linarith only [hk']
  have hc : k*q ≤ μ*(η - k*v) := by
    unfold η
    linarith only [congrArg ((k:ℝ) * ·) hμ',
      mul_le_mul_of_nonneg_left hvL (mul_nonneg hμ.le (Nat.cast_nonneg k))]
  obtain ⟨ρ,hρ,hforce⟩ := forces_exists hQ hq hk hα hη
  let ξ := k*q/ρ
  have hξ : 0 ≤ ξ := by unfold ξ; positivity
  have hξ' : k*q ≤ ξ*ρ := (div_mul_cancel₀ _ hρ.ne').symm.le
  obtain ⟨M,hM,hμM,hξM,hiM⟩ := multiplier hb hμ.le hξ
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let z := d/2 / (M*(1+(C:ℝ)))
  have hz' : 0 < z := by unfold z; positivity
  have hzM : M*(1+(C:ℝ))*z = d/2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup hS (sub_lt_self L hz')
  have huL : u ≤ L := le_csSup hbd hu
  have hfour : 0 < d/4 := by positivity
  obtain ⟨n,hn,hkn,hn',hl'⟩ := Achievable.large hu hQ' hb.le hfour k (k*(μ*L+q))
  let m := C*n
  have hkm : k ≤ m := hkn.trans (Nat.le_mul_of_pos_left n (Nat.succ_pos _))
  have hw : lower Q B b m (m*u) := by
    unfold m
    rw [Nat.cast_mul]
    exact hl'.repeat hQ' hb.le C
  have hnext : u+z ∈ S :=
    ⟨n+m,by omega,lower_increase hq hb.le hα.le hμ.le hξ hforce hc hξ' hl hn hk
      (Nat.sub_add_cancel hkm) rfl hM hμM hξM hiM huL hvL hl' hw rfl hα' hv' hn'.le hzM⟩
  have hg : u+z ≤ L := le_csSup hbd hnext
  change L-z < u at hu'
  linarith only [hg,hu']

private theorem fits_fiber (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (n a : ℕ) :
    fits (fiberSet Q P D n a) D rawWord n := by
  intro x hx i hi
  simpa only [rawWord, dite_eq_left hi] using
    (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 (⟨i,hi⟩ : Fin n))

private theorem label_fiber (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (n a : ℕ) :
    H (fiberSet Q P D n a) (label Q P rawWord n) = 0 := by
  refine (H_eq ?_).trans (H_const _ (a % Q^n))
  intro x hx y hy
  have hx' : label Q P rawWord n x = a % Q^n := (mem_filter.mp hx).2
  have hy' : label Q P rawWord n y = a % Q^n := (mem_filter.mp hy).2
  exact ⟨fun _ => rfl, fun _ => hx'.trans hy'.symm⟩

private theorem fiber_bound (hQ : 0 < Q) (hb : 0 < b) {ε : ℝ}
    (h : lower Q B b n (n*(b*(log (Q:ℝ)-ε))))
    (P : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (hv : ValidProfile Q B n P D) (a : ℕ) :
    (fiber Q P D n a : ℝ) * (Q : ℝ)^n ≤
      Real.exp (n * ε) * (∏ i ∈ range n, ((D i).card : ℝ)) := by
  let s := fiberSet Q P D n a
  have hD (i : ℕ) (hi : i ∈ range n) : 0 < ((D i).card : ℝ) :=
    Nat.cast_pos.mpr (hQ.trans_le (hv i (mem_range.mp hi)).2.2.2.1)
  have hprod : 0 < ∏ i ∈ range n, ((D i).card : ℝ) := Finset.prod_pos hD
  change (s.card : ℝ) * _ ≤ _
  rcases s.eq_empty_or_nonempty with he|hs
  · rw [he, card_empty, Nat.cast_zero, zero_mul]
    exact (mul_pos (exp_pos _) hprod).le
  have hpos : (0:ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hQp : 0 < (Q:ℝ)^n := pow_pos (Nat.cast_pos.mpr hQ) n
  have hinj : Set.InjOn (letters rawWord n) (s : Set (Fin n → ℕ)) := by
    intro x _ y _ hxy
    funext i
    simpa only [rawWord, dite_eq_left i.isLt] using letters_eq.mp hxy i.val i.isLt
  have hl := h s P D rawWord hs hv (fits_fiber _ _ _ _ _)
  rw [score, H_injective hs hinj, show H s (label Q P rawWord n) = 0 from
    label_fiber Q P D n a, add_zero] at hl
  rw [← Real.log_le_log_iff (mul_pos hpos hQp) (mul_pos (exp_pos _) hprod),
    log_mul hpos.ne' hQp.ne', log_mul (exp_pos _).ne' hprod.ne',
    log_pow, log_exp, Real.log_prod]
  · unfold capacity at hl
    apply le_of_mul_le_mul_left _ hb
    linarith only [hl]
  · exact fun i hi => (hD i hi).ne'

end Native

/-- Relative mass bound for profiles with distinct digits modulo each
column modulus, uniform over the profile and the target. -/
theorem uniformTransport {Q : ℕ} (hQ : Native.RowPower Q) (hq : 1 < Q) :
    UniformTransport Q := by
  intro B ε hε
  let q := log (Q:ℝ)
  have hq' : 0 < q := log_pos (by exact_mod_cast hq)
  let b := 1 + ε/2/q
  have hb : 1 < b := lt_add_of_pos_right _ (by positivity)
  have hr : b*(log (Q:ℝ)-ε) < log (Q:ℝ) := by
    have hc : b*q = q + ε/2 := by unfold b; rw [add_mul,one_mul,div_mul_cancel₀ _ hq'.ne']
    change b*(q-ε) < q
    linarith only [hc, mul_lt_mul_of_pos_right hb hε, hε]
  obtain ⟨N,hN⟩ := (Native.rate_exists hQ hq hb
    (show (b*(q-ε)+q)/2 < q by change b*(q-ε) < q at hr; linarith only [hr]) B).eventually
    (by omega) hb.le (show b*(q-ε) < (b*(q-ε)+q)/2 by
      change b*(q-ε) < q at hr; linarith only [hr])
  exact ⟨N,fun n hn => Native.fiber_bound (by omega : 0 < Q)
    (lt_of_lt_of_le zero_lt_one hb.le) (hN n hn)⟩

/-- Apply the same theorem after any positive number of rows is grouped. -/
theorem uniformTransport_pow {q : ℕ} (hq : Native.RowPower q) (hq' : 1 < q)
    (w : ℕ) (hw : 0 < w) : UniformTransport (q^w) := by
  obtain ⟨p,r,hp,rfl⟩ := hq
  exact uniformTransport ⟨p,r*w,hp,(pow_mul p r w).symm⟩ (one_lt_pow₀ hq' hw.ne')

end Erdos1110

end
end AntichainTransport
