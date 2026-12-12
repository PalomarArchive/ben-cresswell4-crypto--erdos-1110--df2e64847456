module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

section Targets

/-
Copyright 2026 The Formal Conjectures Authors.
The definitions Gamma and Representable are adapted from problems 246 and
1110 of Formal Conjectures, licensed under the Apache License, Version 2.0.
We use a common namespace and add natural-density definitions.
See NOTICE and LICENSE in this distribution.
-/

/-! Density conventions. We count positive integers, discarding the empty sum.
The two predicates match Gamma and Representable in Formal Conjectures
at d64b8535113561f1fc9ebe3f369a62ba55275b63, problems 246 and 1110.
The natural-density assertion is a separate target. -/

namespace Erdos1110

open Filter Topology

def Gamma (p q : ℕ) : Set ℕ :=
  {x | ∃ k l : ℕ, x = p ^ k * q ^ l}

def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (s : Set ℕ) ⊆ Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n

noncomputable def count (p q N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (Representable p q)).card

def HasRepresentedDensity (p q : ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (count p q N : ℝ) / (N : ℝ)) atTop (𝓝 d)

/-- The two specific density limits for (2,9) and (3,5). -/
def JointDensity : Prop :=
  HasRepresentedDensity 2 9 (3 / 4) ∧ HasRepresentedDensity 3 5 1

end Erdos1110

end Targets

section Allowed

/-! The possible leading unit residues for the five pairs studied below. -/

namespace Erdos1110

def Allowed (p q n : ℕ) : Prop :=
  n.Coprime p ∧ (p = 7 → q = 2 → n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) ∧
  (p = 3 → q = 4 → n % 3 = 1)

instance (p q n : ℕ) : Decidable (Allowed p q n) := by unfold Allowed; infer_instance

namespace Allowed

theorem one (p q : ℕ) : Allowed p q 1 :=
  ⟨Nat.coprime_one_left _, fun _ _ => Or.inl rfl, fun _ _ => rfl⟩

variable {p q a b : ℕ}

theorem congr (h : a ≡ b [MOD p]) : Allowed p q a ↔ Allowed p q b := by
  have he : a.Coprime p ↔ b.Coprime p := by unfold Nat.Coprime; rw [h.gcd_eq]
  unfold Allowed
  rw [he]
  have hm : a % p = b % p := h
  by_cases h7 : p = 7
  · subst p
    simp [hm]
  by_cases h3 : p = 3
  · subst p
    simp [hm]
  simp [h3,h7]

theorem mul_iff (hc : p.Coprime q) (n : ℕ) : Allowed p q (q * n) ↔ Allowed p q n := by
  unfold Allowed
  rw [Nat.coprime_mul_iff_left, and_iff_right hc.symm]
  suffices h₇ : (p = 7 → q = 2 → (q*n) % 7 = 1 ∨ (q*n) % 7 = 2 ∨ (q*n) % 7 = 4) ↔
      (p = 7 → q = 2 → n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) by
    rw [h₇]
    by_cases hq : q = 4
    · subst q
      have he : 4 * n % 3 = n % 3 := by omega
      rw [he]
    simp [hq]
  by_cases hq : q = 2
  · subst q
    constructor <;> intro h hp _
    · specialize h hp rfl
      omega
    · specialize h hp rfl
      omega
  simp [hq]

theorem mul_pow_iff (hc : p.Coprime q) (k n : ℕ) :
    Allowed p q (q^k * n) ↔ Allowed p q n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, mul_iff hc, ih]

end Allowed
end Erdos1110

end Allowed

section Antichain

/-!
# Joining physical antichains

A rectangle has height in the first base and width in the second. Empty rectangles
are allowed. The joining lemma translates the first rectangle up and the second
one right. The two coordinates then order every cross pair in opposite directions.
This works for composite bases as well as primes.
-/

open Finset
namespace Erdos1110

variable {p q i j k l h w h' w' n m a b : ℕ}

theorem pow_mul_pow_dvd_iff (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) :
    p ^ i * q ^ j ∣ p ^ k * q ^ l ↔ i ≤ k ∧ j ≤ l := by
  constructor
  · intro hd
    have h₁ := (hc.pow i l).dvd_mul_right.mp ((dvd_mul_right _ _).trans hd)
    have h₂ := (hc.symm.pow j k).dvd_mul_left.mp ((dvd_mul_left _ _).trans hd)
    exact ⟨(Nat.pow_dvd_pow_iff_le_right hp).mp h₁,
           (Nat.pow_dvd_pow_iff_le_right hq).mp h₂⟩
  · rintro ⟨hik, hjl⟩
    exact mul_dvd_mul (pow_dvd_pow p hik) (pow_dvd_pow q hjl)

theorem Representable.swap (hn : Representable p q n) : Representable q p n := by
  obtain ⟨s, hs, ha, hr⟩ := hn
  refine ⟨s, ?_, ha, hr⟩
  intro x hx
  obtain ⟨i, j, rfl⟩ := hs hx
  exact ⟨j, i, mul_comm _ _⟩

theorem representable_swap : Representable p q n ↔ Representable q p n :=
  ⟨Representable.swap, Representable.swap⟩

theorem count_swap (p q n : ℕ) : count p q n = count q p n := by
  classical
  unfold count
  exact congrArg Finset.card (filter_congr fun _ _ => representable_swap)

theorem HasRepresentedDensity.swap {d : ℝ} (hd : HasRepresentedDensity p q d) :
    HasRepresentedDensity q p d := by
  unfold HasRepresentedDensity
  simp_rw [count_swap q p]
  exact hd

/-- A sum supported on a specified set of positive terms. -/
def AntichainSum (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (s : Set ℕ) ⊆ A ∧ IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n

namespace AntichainSum

variable {A B : Set ℕ}

theorem mono (hn : AntichainSum A n) (h : A ⊆ B) : AntichainSum B n := by
  obtain ⟨s, hs, ha, hr⟩ := hn
  exact ⟨s, hs.trans h, ha, hr⟩

theorem scale (hn : AntichainSum A n) {c : ℕ} (hc : 0 < c) :
    AntichainSum ((fun x => c * x) '' A) (c * n) := by
  obtain ⟨s, hs, ha, rfl⟩ := hn
  refine ⟨s.image (fun x => c * x), ?_, ?_, ?_⟩
  · rw [coe_image]
    exact Set.image_mono hs
  · rw [coe_image]
    exact ha.image _ fun _ _ => (Nat.mul_dvd_mul_iff_left hc).mp
  · rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hc he), mul_sum]
    rfl

theorem add (hn : AntichainSum A n) (hm : AntichainSum B m)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ x ∣ y ∧ ¬ y ∣ x) :
    AntichainSum (A ∪ B) (n + m) := by
  obtain ⟨s, hs, ha, rfl⟩ := hn
  obtain ⟨t, ht, hb, rfl⟩ := hm
  have disj : Disjoint s t := disjoint_left.mpr fun x hx hy =>
    (sep x (hs hx) x (ht hy)).1 dvd_rfl
  refine ⟨s ∪ t, ?_, ?_, sum_union disj⟩
  · rw [coe_union]
    exact Set.union_subset_union hs ht
  · rw [coe_union]
    rintro x (hx | hx) y (hy | hy) ne
    · exact ha hx hy ne
    · exact (sep x (hs hx) y (ht hy)).1
    · exact (sep y (hs hy) x (ht hx)).2
    · exact hb hx hy ne

end AntichainSum

theorem Representable.scale (hn : Representable p q n) (hp : 1 < p) (hq : 1 < q)
    (i j : ℕ) : Representable p q ((p ^ i * q ^ j) * n) := by
  have pos : 0 < p ^ i * q ^ j :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  refine (AntichainSum.scale (A := Gamma p q) hn pos).mono (B := Gamma p q) ?_
  rintro _ ⟨_, ⟨k, l, rfl⟩, rfl⟩
  exact ⟨i + k, j + l, by rw [pow_add, pow_add, mul_mul_mul_comm]⟩

/-- Terms in the rectangle [0,h) × [0,w). -/
def exponentBox (p q h w : ℕ) : Set ℕ :=
  {x | ∃ i j : ℕ, i < h ∧ j < w ∧ x = p ^ i * q ^ j}

/-- A physical digit may occupy only the stated rectangle. -/
def BoxRep (p q h w : ℕ) : ℕ → Prop := AntichainSum (exponentBox p q h w)

namespace BoxRep

theorem representable (hn : BoxRep p q h w n) : Representable p q n := by
  refine AntichainSum.mono (A := exponentBox p q h w) (B := Gamma p q) hn ?_
  rintro x ⟨i, j, _, _, hx⟩
  exact ⟨i, j, hx⟩

theorem zero (p q h w : ℕ) : BoxRep p q h w 0 :=
  ⟨∅, by simp, by simp, by simp⟩

theorem single (hi : i < h) (hj : j < w) : BoxRep p q h w (p ^ i * q ^ j) := by
  refine ⟨{p ^ i * q ^ j}, ?_, by simp, by simp⟩
  rw [coe_singleton, Set.singleton_subset_iff]
  exact ⟨i, j, hi, hj, rfl⟩

theorem one (p q : ℕ) : BoxRep p q 1 1 1 := by
  simpa using (single (p := p) (q := q) Nat.zero_lt_one Nat.zero_lt_one)

theorem mono (hn : BoxRep p q h w n) (hh : h ≤ h') (hw : w ≤ w') : BoxRep p q h' w' n := by
  refine AntichainSum.mono (A := exponentBox p q h w) (B := exponentBox p q h' w') hn ?_
  rintro x ⟨i, j, hi, hj, hx⟩
  exact ⟨i, j, hi.trans_le hh, hj.trans_le hw, hx⟩

theorem swap (hn : BoxRep p q h w n) : BoxRep q p w h n := by
  refine AntichainSum.mono (A := exponentBox p q h w) (B := exponentBox q p w h) hn ?_
  rintro x ⟨i, j, hi, hj, rfl⟩
  exact ⟨j, i, hj, hi, mul_comm _ _⟩

/-- Concatenate two disjoint physical rectangles in antichain order. -/
theorem join (hn : BoxRep p q h w n) (hm : BoxRep p q h' w' m)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) :
    BoxRep p q (h + h') (w + w') (p ^ h' * n + q ^ w * m) := by
  have top := AntichainSum.scale (A := exponentBox p q h w) hn
    (show 0 < p ^ h' from Nat.pow_pos (by omega))
  have right := AntichainSum.scale (A := exponentBox p q h' w') hm
    (show 0 < q ^ w from Nat.pow_pos (by omega))
  refine (top.add right ?_).mono (B := exponentBox p q (h + h') (w + w')) ?_
  · rintro _ ⟨_, ⟨i, j, hi, hj, rfl⟩, rfl⟩ _ ⟨_, ⟨k, l, hk, hl, rfl⟩, rfl⟩
    dsimp only
    rw [← mul_assoc, ← pow_add, mul_left_comm (q ^ w), ← pow_add,
      pow_mul_pow_dvd_iff hp hq hc, pow_mul_pow_dvd_iff hp hq hc]
    omega
  · rintro _ (⟨_, ⟨i, j, hi, hj, rfl⟩, rfl⟩ | ⟨_, ⟨k, l, hk, hl, rfl⟩, rfl⟩)
    · exact ⟨h' + i, j, by omega, by omega, by simp only [← mul_assoc, ← pow_add]⟩
    · exact ⟨k, w + l, by omega, by omega, by dsimp only; rw [mul_left_comm, ← pow_add]⟩

/-- The second wing reads with the opposite choice of bases. -/
theorem twoWings (hn : BoxRep p q h w n) (hm : BoxRep q p h' w' m)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) :
    Representable p q (p ^ w' * n + q ^ w * m) :=
  (hn.join hm.swap hp hq hc).representable

end BoxRep

/-- A bound on the value bounds both exponents term by term. -/
theorem Representable.box (hn : Representable p q n) (hp : 1 < p) (hq : 1 < q)
    (hh : n < p ^ h) (hw : n < q ^ w) : BoxRep p q h w n := by
  obtain ⟨s, hs, ha, rfl⟩ := hn
  refine ⟨s, ?_, ha, rfl⟩
  intro x hx
  obtain ⟨i, j, rfl⟩ := hs hx
  have le : p ^ i * q ^ j ≤ s.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  have hi := Nat.le_mul_of_pos_right (p ^ i) (show 0 < q ^ j from Nat.pow_pos (by omega))
  have hj := Nat.le_mul_of_pos_left (q ^ j) (show 0 < p ^ i from Nat.pow_pos (by omega))
  exact ⟨i, j, (Nat.pow_lt_pow_iff_right hp).mp ((hi.trans le).trans_lt hh),
      (Nat.pow_lt_pow_iff_right hq).mp ((hj.trans le).trans_lt hw), rfl⟩

/-- Insert a singleton pivot between two ordinary represented values.
The strict size bounds leave its row and column free. -/
theorem Representable.pivot (hn : Representable p q n) (hm : Representable p q m)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q) (h₁ : n < q ^ b) (h₂ : m < p ^ a) :
    Representable p q (p ^ (a + 1) * n + p ^ a * q ^ b + q ^ (b + 1) * m) := by
  have x := hn.box hp hq (Nat.lt_pow_self hp) h₁
  have y := hm.box hp hq h₂ (Nat.lt_pow_self hq)
  have hxy := ((x.join (BoxRep.one p q) hp hq hc).join y hp hq hc).representable
  simpa only [pow_zero, pow_one, mul_one, mul_add, ← mul_assoc, pow_succ] using hxy

end Erdos1110

end Antichain

section AllowedRep

/-! The smallest column exponent in an antichain determines its first nonzero
base-p digit. This argument works for composite column and row bases. -/

open Finset

namespace Erdos1110

theorem Representable.leading {p q n : ℕ} (hr : Representable p q n)
    (hn : 0 < n) (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ j u : ℕ, n = p ^ j * u ∧ u.Coprime p ∧ ∃ k : ℕ, u ≡ q ^ k [MOD p] := by
  classical
  obtain ⟨s, hs, ha, rfl⟩ := hr
  have hex : ∃ i k : ℕ, p ^ i * q ^ k ∈ s := by
    obtain ⟨x, hx⟩ := nonempty_of_sum_ne_zero hn.ne'
    obtain ⟨i, k, rfl⟩ := hs hx
    exact ⟨i, k, hx⟩
  let j := Nat.find hex
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p ^ j * q ^ k ∈ s := Nat.find_spec hex
  have hd : p ^ (j + 1) ∣ ∑ x ∈ s.erase (p ^ j * q ^ k), id x := by
    apply dvd_sum
    intro x hx
    obtain ⟨hne, hxs⟩ := mem_erase.mp hx
    obtain ⟨i, l, rfl⟩ := hs hxs
    have hji : j ≤ i := Nat.find_min' hex ⟨l, hxs⟩
    have hij : i ≠ j := by
      intro he
      apply hne
      rcases le_total l k with h | h
      · exact ha.eq hxs hk ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨he.le, h⟩)
      · exact ha.eq' hxs hk ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨hji, h⟩)
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (show j + 1 ≤ i by omega)) _
  obtain ⟨m, hm⟩ := hd
  refine ⟨j, q ^ k + p * m, ?_, ?_, k, ?_⟩
  · rw [← add_sum_erase _ _ hk, hm, id_eq, pow_succ, mul_add, mul_assoc]
  · exact (Nat.coprime_add_mul_left_left _ _ _).mpr (hc.symm.pow_left k)
  · exact Nat.add_mul_mod_self_left _ _ _

/-- Keeping just the residue restrictions after stripping the common power. -/
theorem Representable.leading_allowed {p q n : ℕ} (hr : Representable p q n)
    (hn : 0 < n) (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ j u : ℕ, n = p ^ j * u ∧ Allowed p q u := by
  obtain ⟨j, u, he, _, k, hk⟩ := hr.leading hn hp hq hc
  refine ⟨j, u, he, (Allowed.congr hk).mpr ?_⟩
  simpa only [mul_one] using (Allowed.mul_pow_iff hc k 1).mpr (Allowed.one p q)

/-- If the entire sum is a unit, the least column exponent is zero. -/
theorem Representable.allowed {p q n : ℕ} (hr : Representable p q n)
    (hn : 0 < n) (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hu : n.Coprime p) :
    Allowed p q n := by
  obtain ⟨j, u, rfl, hu'⟩ := hr.leading_allowed hn hp hq hc
  cases j with
  | zero => simpa only [pow_zero, one_mul] using hu'
  | succ j =>
    have hd : p ∣ p ^ (j + 1) * u := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) u
    exact (hp.ne' (Nat.eq_one_of_dvd_coprimes hu hd dvd_rfl)).elim

end Erdos1110

end AllowedRep

section Complete

/-!
Jansen, Lewin and others independently found this induction, recorded as Proposition 1 by
P. Erdős and M. Lewin in [*d*-Complete Sequences of Integers](https://www.jstor.org/stable/2153618),
Math. Comp. 65 (1996), 837–840. The empty sum also represents zero.
-/

open Filter
namespace Erdos1110

/-- For odd n, removing the largest power of three leaves twice a smaller
number whose entire representation fits below the removed power's row. -/
theorem complete_23 (n : ℕ) : Representable 2 3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst n
      exact (BoxRep.zero 2 3 0 0).representable
    by_cases he : n % 2 = 0
    · have h := (ih (n / 2) (by omega)).scale (by decide) (by decide) 1 0
      simpa only [pow_one, pow_zero, mul_one, show 2 * (n / 2) = n by omega] using h
    let k := Nat.log 3 n
    have hl : 3 ^ k ≤ n := Nat.pow_log_le_self 3 h0
    have hu : n < 3 ^ k * 3 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) n
    have ho : 3 ^ k % 2 = 1 := by
      rw [Nat.pow_mod, show 3 % 2 = 1 by decide, one_pow]
      decide
    let m := (n - 3 ^ k) / 2
    have hm := (ih m (by omega)).box (by decide) (by decide)
      (Nat.lt_pow_self (by decide)) (show m < 3 ^ k by omega)
    have h := (hm.join (BoxRep.one 2 3) (by decide) (by decide) (by decide)).representable
    simpa only [pow_one, mul_one, show 2 * m + 3 ^ k = n by omega] using h

theorem density_23 : HasRepresentedDensity 2 3 1 := by
  classical
  unfold HasRepresentedDensity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [count, Finset.filter_true_of_mem (fun n _ => complete_23 n)]
  simp [div_self, Nat.ne_of_gt hN]

end Erdos1110

end Complete

section ZeroDensity

/-!
# Zero density beyond the six exceptional pairs

An elementary proof of Yu and Chen's zero-density theorem. The recursion
records the column chosen in the first row, using the index w for no choice.
A rational estimate for Pascal's recurrence avoids real logarithms.
-/

open Finset Filter
namespace Erdos1110
variable {p q h w a : ℕ}

/-- The sums on rows [a,a+h) and columns [0,w). -/
def rectangle (p q : ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => {0}
  | h+1, a, w => (range (w+1)).biUnion fun j =>
      (rectangle p q h (a+1) j).image fun n => (if j = w then 0 else p^a * q^j) + n

private theorem mem_rectangle (hc : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q)
    (s : Finset ℕ) (ha : IsAntichain (· ∣ ·) (s : Set ℕ))
    (hs : ∀ x ∈ s, ∃ i j : ℕ, a ≤ i ∧ i < a+h ∧ j < w ∧ x = p^i * q^j) :
    s.sum id ∈ rectangle p q h a w := by
  induction h generalizing a w s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨_, _, _, _, _⟩ := hs x hx
      omega
    simp [rectangle, he]
  | succ h ih =>
    rw [rectangle, mem_biUnion]
    by_cases ex : ∃ j < w, p^a * q^j ∈ s
    · obtain ⟨j, hj, hx⟩ := ex
      let t := s.erase (p^a * q^j)
      refine ⟨j, mem_range.mpr (by omega), mem_image.mpr ⟨t.sum id, ?_, ?_⟩⟩
      · apply ih t (ha.subset (coe_subset.mpr (erase_subset _ _)))
        intro y hy
        obtain ⟨ne, hys⟩ := mem_erase.mp hy
        obtain ⟨i, l, hi, hi', hl, rfl⟩ := hs y hys
        have h₁ : ¬(a ≤ i ∧ j ≤ l) := fun e =>
          ne (ha.eq' hys hx ((pow_mul_pow_dvd_iff hp hq hc).mpr e))
        have h₂ : ¬(i ≤ a ∧ l ≤ j) := fun e =>
          ne (ha.eq hys hx ((pow_mul_pow_dvd_iff hp hq hc).mpr e))
        exact ⟨i, l, by omega, by omega, by omega, rfl⟩
      · rw [ite_eq_right hj.ne]
        exact add_sum_erase s id hx
    · refine ⟨w, mem_range.mpr (Nat.lt_succ_self _),
        mem_image.mpr ⟨s.sum id, ih s ha ?_, by simp⟩⟩
      intro y hy
      obtain ⟨i, j, hi, hi', hj, rfl⟩ := hs y hy
      have ne : a ≠ i := by rintro rfl; exact ex ⟨j, hj, hy⟩
      exact ⟨i, j, by omega, by omega, hj, rfl⟩

private theorem card_rectangle (p q h a w : ℕ) :
    (rectangle p q h a w).card ≤ (h+w).choose h := by
  induction h generalizing a w with
  | zero => simp [rectangle]
  | succ h ih =>
    rw [rectangle]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ j ∈ range (w+1), (j+h).choose h := by
        refine sum_le_sum fun j _ => card_image_le.trans ?_
        rw [Nat.add_comm j h]
        exact ih (a+1) j
      _ = _ := by rw [Nat.sum_range_add_choose, show w+h+1 = h.succ+w by omega]

/-- Each represented integer up to N uses only the displayed rectangle. -/
theorem count_le_choose (hc : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q) (N : ℕ) :
    count p q N ≤ (Nat.log p N + 1 + (Nat.log q N + 1)).choose (Nat.log p N + 1) := by
  classical
  refine le_trans ?_ (card_rectangle p q (Nat.log p N + 1) 0 (Nat.log q N + 1))
  apply card_le_card
  intro n hn
  obtain ⟨hI, hr⟩ := mem_filter.mp hn
  have hN := (mem_Icc.mp hI).2
  obtain ⟨s, hs, ha, rfl⟩ := hr.box hp hq
    (hN.trans_lt (Nat.lt_pow_succ_log_self hp N)) (hN.trans_lt (Nat.lt_pow_succ_log_self hq N))
  apply mem_rectangle hc hp hq s ha
  intro x hx
  obtain ⟨i, j, hi, hj, rfl⟩ := hs hx
  exact ⟨i, j, Nat.zero_le _, by simpa using hi, hj, rfl⟩

private theorem choose_bound {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A+B ≤ A*B)
    (h w : ℕ) : ((h+w).choose h : ℝ) ≤ A^h * B^w := by
  induction h generalizing w with
  | zero => simpa using one_le_pow₀ (n := w) hB
  | succ h ih =>
    induction w with
    | zero => simpa using one_le_pow₀ (n := h+1) hA
    | succ w iw =>
      rw [show h.succ + w.succ = (h+w).succ.succ by omega, Nat.choose_succ_succ, Nat.cast_add]
      rw [show h.succ+w = (h+w).succ by omega] at iw
      refine (add_le_add (ih (w+1)) iw).trans ?_
      calc
        _ = A^h * B^w * (A+B) := by ring
        _ ≤ A^h * B^w * (A*B) := mul_le_mul_of_nonneg_left hAB (by positivity)
        _ = _ := by ring

private theorem axis_bound {A : ℝ} {u m N : ℕ} (hN : 0 < N) (hA : 1 ≤ A)
    (hpow : A^m ≤ (p : ℝ)^u) :
    (A^(Nat.log p N + 1))^m ≤ (N : ℝ)^u * A^m := by
  have hl : (p : ℝ)^Nat.log p N ≤ N := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
  rw [pow_succ, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hpow (Nat.log p N)).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hl _

private theorem zero_of_weights (hc : Nat.Coprime p q) {r s : ℕ} (hp : r ≤ p) (hq : s ≤ q)
    (A B : ℝ) (u v : ℕ) (hr : 1 < r) (hs : 1 < s)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A+B ≤ A*B)
    (hu : A^(u+v+1) ≤ (r : ℝ)^u) (hv : B^(u+v+1) ≤ (s : ℝ)^v) :
    HasRepresentedDensity p q 0 := by
  have hu' := hu.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hp) _)
  have hv' := hv.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hq) _)
  let m := u+v+1
  have bound (N : ℕ) (hN : 0 < N) :
      ((count p q N : ℝ) / N)^m ≤ (A*B)^m / N := by
    have h := (Nat.cast_le (α := ℝ)).mpr (count_le_choose hc (hr.trans_le hp) (hs.trans_le hq) N)
    rw [div_pow]
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (h.trans (choose_bound hA hB hAB _ _)) m)
      (by positivity)).trans ?_
    rw [mul_pow]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul (axis_bound hN hA hu') (axis_bound hN hB hv') (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← pow_add, ← mul_pow, show (N : ℝ)^m = (N : ℝ)^(u+v)*N from pow_succ _ _]
    field_simp
    rfl
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((A*B)^m / ε^m)
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0] with N hMN hN
  have ht : (A*B)^m / (N : ℝ) < ε^m := by
    rw [div_lt_iff₀ (by positivity), mul_comm (ε^m), ← div_lt_iff₀ (by positivity)]
    exact hM.trans_le (by exact_mod_cast hMN)
  exact lt_of_not_ge fun he =>
    ((bound N hN).trans_lt ht).not_ge (pow_le_pow_left₀ hε.le he _)

/-- The zero-density range of Yu and Chen, valid also for composite bases. -/
theorem density_zero (hc : Nat.Coprime p q)
    (h : (2 ≤ p ∧ 11 ≤ q) ∨ (3 ≤ p ∧ 7 ≤ q) ∨ (4 ≤ p ∧ 5 ≤ q)) :
    HasRepresentedDensity p q 0 := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · apply zero_of_weights hc hp hq (9/7) (9/2) 37 64 <;> norm_num
  · apply zero_of_weights hc hp hq (3/2) 3 38 63 <;> norm_num
  · apply zero_of_weights hc hp hq 2 2 51 50 <;> norm_num

end Erdos1110

end ZeroDensity
