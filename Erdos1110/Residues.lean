module

public import Erdos1110.Entropy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section MenuMod

/-! Natural-number labels. All inversions act on finite residues. -/

namespace Erdos1110.Menu

variable {A P Q R S k x y z m n a b c d : ℕ}

/-- Solve a translated unit congruence by permuting the finite residue set. -/
theorem solve (hm : 0 < m) (hc : Nat.Coprime m P) (x y : ℕ) :
    ∃ z : ℕ, P * z + x ≡ y [MOD m] := by
  let f : Fin m → Fin m := fun j => ⟨(P * j.val + x) % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    intro i j he
    have he' : P * i.val + x ≡ P * j.val + x [MOD m] := congrArg Fin.val he
    apply Fin.ext
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' x he')).eq_of_lt_of_lt i.isLt j.isLt
  obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, rfl⟩ |>.2 ⟨y % m, Nat.mod_lt y hm⟩
  exact ⟨i.val, congrArg Fin.val hi⟩

/-- Once the lower residue is right, one extra block suffices. -/
theorem extend (hm : 0 < m) (hn : 0 < n) (hx : x ≡ y [MOD m]) :
    ∃ j : Fin n, x + m * j.val ≡ y [MOD m * n] := by
  have hmn := Nat.mul_pos hm hn
  have hle : x ≤ y + m * n * x :=
    (Nat.le_mul_of_pos_left x hmn).trans (Nat.le_add_left _ _)
  have hy : y + m * n * x ≡ y [MOD m * n] := by
    simpa only [add_zero] using
      ((dvd_mul_right (m * n) x).modEq_zero_nat.add_left y)
  have hx' := hx.trans ((hy.of_mul_right n).symm)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hx'
  have he : x + m * t = y + m * n * x := by omega
  refine ⟨⟨t % n, Nat.mod_lt t hn⟩, ?_⟩
  exact (((Nat.mod_modEq t n).mul_left' m).add_left x).trans (by rw [he]; exact hy)

/-- To prescribe a joined label, the last digit is fixed modulo A. -/
theorem prefix_label (hA : 0 < A) (hQ : 0 < Q) (hc : Nat.Coprime (A * Q) P)
    (hP : P ≡ 1 [MOD A]) (hd : A ∣ Q) (hx : x ≡ 1 [MOD A]) :
    ∃ z : ℕ, z ≡ 1 [MOD A] ∧ P * z + Q ≡ x [MOD A * Q] := by
  obtain ⟨z, hz⟩ := solve (Nat.mul_pos hA hQ) hc Q x
  refine ⟨z, ?_, hz⟩
  have he := ((hP.mul_right z).add hd.modEq_zero_nat).symm.trans
    ((hz.of_mul_right Q).trans hx)
  simpa only [one_mul, add_zero] using he

theorem suffix_label (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hz : P * z + Q ≡ x [MOD A * Q]) :
    ∃ v : ℕ, v ≡ 1 [MOD A] ∧ ∀ d, d ≡ v [MOD A * R] →
      P * z + Q * d ≡ x [MOD A * (Q * R)] := by
  obtain ⟨j, hj⟩ := extend (Nat.mul_pos hA hQ) hR hz
  refine ⟨1 + A * j.val, ?_, ?_⟩
  · simpa only [add_zero] using ((dvd_mul_right A j.val).modEq_zero_nat.add_left 1)
  intro d hd
  have he := (hd.mul_left' Q).add_left (P * z)
  rw [show Q * (A * R) = A * (Q * R) by ring,
      show P * z + Q * (1 + A * j.val) = P * z + Q + A * Q * j.val by ring] at he
  exact he.trans (by simpa only [Nat.mul_assoc] using hj)

end Erdos1110.Menu

end MenuMod

section PriceGainDefs

/-! Interfaces for the two finite adaptive label selections. At a node
(j,x), A is the log relative mass of the label at its selected profile
and R counts the rescue steps used in that profile. -/

open Finset

namespace Erdos1110.Price

def child {Q : ℕ} (j x : ℕ) (t : Fin Q) : ℕ := x + t.val * Q^j

def FirstStep (Q : ℕ) (δ : ℝ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ) (j x : ℕ) : Prop :=
  (∃ r : Fin Q → ℝ, (∑ t, r t) = Q ∧ ∀ t : Fin Q,
    1-δ ≤ r t ∧ r t ≤ 1+δ ∧ R (j+1) (child j x t) = R j x ∧
      A (j+1) (child j x t) = A j x + Real.log (r t)) ∨
  (∀ t : Fin Q, R (j+1) (child j x t) = R j x + 1 ∧
    A j x + δ / (2*Q) ≤ A (j+1) (child j x t))

def SecondStep (Q : ℕ) (ε : ℝ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ) (j x : ℕ) : Prop :=
  (∀ t : Fin Q, R (j+1) (child j x t) = R j x ∧
    A j x - 4*ε ≤ A (j+1) (child j x t)) ∨
  (∀ t : Fin Q, R (j+1) (child j x t) = R j x + 1 ∧
    A j x + Real.log 2 ≤ A (j+1) (child j x t))

noncomputable def mix {Q : ℕ} {α : Type*} (C : Fin Q → ℝ) (s : Finset α)
    (μ : α → ℝ) (σ : α → Equiv.Perm (Fin Q)) (t : Fin Q) : ℝ :=
  (Q : ℝ) * ∑ a ∈ s, μ a * C (σ a t)

noncomputable def partialMass {Q : ℕ} (C : Fin Q → ℝ) (s : Finset (Fin Q))
    (σ : Equiv.Perm (Fin Q)) : ℝ :=
  (Q : ℝ) * (∑ a ∈ s, C (σ a)) / s.card

open scoped Classical in
noncomputable def goodLabels (Q n : ℕ) (η : ℝ) (R : ℕ → ℕ → ℕ) : Finset ℕ :=
  (range (Q^n)).filter fun x => (R n x : ℝ) ≤ η*n

end Erdos1110.Price

end PriceGainDefs

section PriceDefs

/-! A menu of antichain sums in one rectangle. The large modulus is the
one on which the digits must be distinct. This convention reverses the
two arguments of the inverse-word pressure table. -/

namespace Erdos1110

def StrictMenu (p q : ℕ) (c : ℝ) : Prop :=
  ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ q^w < p^h ∧
    (∀ d ∈ D, BoxRep p q h w d) ∧ Set.InjOn (fun d => d % p^h) (D : Set ℕ) ∧
    q^w < D.card ∧
    c * (Real.log ((p^h : ℕ) : ℝ) - Real.log ((q^w : ℕ) : ℝ)) <
      Real.log (D.card : ℝ) - Real.log ((q^w : ℕ) : ℝ)

def paired_prices (p q : ℕ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ c < 1 ∧ 0 < d ∧ d < 1 ∧ 1 < c + d ∧
    StrictMenu p q c ∧ StrictMenu q p d

end Erdos1110

end PriceDefs

section AntichainPrice

/-!
# Physical menu concatenation

Take all pairs of digits from two menus, shift them into opposite
corners of the combined rectangle and retain the ordinary sums. The
residue of the sum recovers the second digit, then the first. All
cardinalities below count the actual sums, including across repetitions.
-/

namespace Erdos1110
open Finset

variable {p q h w h' w' P Q R n C : ℕ} {A B : Finset ℕ}

def joinMenu (P Q : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun x => P * x.1 + Q * x.2)

theorem mem_joinMenu {d : ℕ} : d ∈ joinMenu P Q A B ↔
    ∃ x ∈ A, ∃ y ∈ B, P * x + Q * y = d := by
  simp [joinMenu, and_assoc, exists_and_left]

theorem joinMenu_box (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (ha : ∀ x ∈ A, BoxRep p q h w x) (hb : ∀ y ∈ B, BoxRep p q h' w' y) :
    ∀ d ∈ joinMenu (p ^ h') (q ^ w) A B, BoxRep p q (h + h') (w + w') d := by
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_joinMenu.mp hd
  exact (ha x hx).join (hb y hy) hp hq hc

private theorem join_pair_eq (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % R) (A : Set ℕ))
    (hb : Set.InjOn (fun y => y % P) (B : Set ℕ))
    {x y : ℕ × ℕ} (hx : x ∈ A ×ˢ B) (hy : y ∈ A ×ˢ B)
    (he : P * x.1 + Q * x.2 ≡ P * y.1 + Q * y.2 [MOD R * P]) : x = y := by
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_product.mp hy
  have he₂ := hb hx₂ hy₂ (peel_last hc he)
  rw [he₂] at he
  exact Prod.ext (ha hx₁ hy₁ (peel_prefix hp he)) he₂

theorem joinMenu_card (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % R) (A : Set ℕ))
    (hb : Set.InjOn (fun y => y % P) (B : Set ℕ)) :
    (joinMenu P Q A B).card = A.card * B.card := by
  rw [joinMenu, card_image_of_injOn, card_product]
  intro x hx y hy he
  exact join_pair_eq hp hc ha hb hx hy (congrArg (· % (R * P)) he)

theorem joinMenu_injOn (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % R) (A : Set ℕ))
    (hb : Set.InjOn (fun y => y % P) (B : Set ℕ)) :
    Set.InjOn (fun x => x % (R * P)) (joinMenu P Q A B : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
  rw [join_pair_eq hp hc ha hb ha' hb' he]

/-- Group ordinary letters into a single digit. No arithmetic reduction is
made in this definition. -/
def groupMenu (P Q : ℕ) (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => joinMenu P (Q ^ n) (groupMenu P Q A n) A

theorem groupMenu_box (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (ha : ∀ x ∈ A, BoxRep p q h w x) (n : ℕ) :
    ∀ d ∈ groupMenu (p ^ h) (q ^ w) A n, BoxRep p q (h * n) (w * n) d := by
  induction n with
  | zero =>
    intro d hd
    simp only [groupMenu, mem_singleton] at hd
    subst d
    exact BoxRep.zero _ _ _ _
  | succ n ih =>
    rw [groupMenu, Nat.mul_succ, Nat.mul_succ, ← pow_mul]
    exact joinMenu_box hp hq hc ih ha

theorem groupMenu_injOn (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % P) (A : Set ℕ)) (n : ℕ) :
    Set.InjOn (fun x => x % (P ^ n)) (groupMenu P Q A n : Set ℕ) := by
  induction n with
  | zero =>
    intro a ha b hb _
    simp only [groupMenu, mem_coe, mem_singleton] at ha hb
    exact ha.trans hb.symm
  | succ n ih =>
    rw [groupMenu, pow_succ P n]
    exact joinMenu_injOn hp (hc.pow_right n) ih ha

theorem groupMenu_card (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % P) (A : Set ℕ)) (n : ℕ) :
    (groupMenu P Q A n).card = A.card ^ n := by
  induction n with
  | zero => simp [groupMenu]
  | succ n ih =>
    rw [groupMenu, joinMenu_card hp (hc.pow_right n) (groupMenu_injOn hp hc ha n) ha,
      ih, pow_succ]

theorem wordValue_congr {F D E : ℕ → ℕ} (h : ∀ i < n, D i = E i) :
    wordValue Q F D n = wordValue Q F E n := by
  rw [wordValue_eq_sum, wordValue_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem mem_groupMenu {d : ℕ} : d ∈ groupMenu P Q A n ↔
    ∃ D : ℕ → ℕ, (∀ i < n, D i ∈ A) ∧ wordValue Q (fun _ => P) D n = d := by
  induction n generalizing d with
  | zero => simp [groupMenu, eq_comm]
  | succ n ih =>
    rw [groupMenu, mem_joinMenu]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨D, hD, rfl⟩ := ih.mp hx
      let E (i : ℕ) := if i = n then y else D i
      have he (i : ℕ) (hi : i < n) : E i = D i := ite_eq_right hi.ne
      refine ⟨E, ?_, ?_⟩
      · intro i hi
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
        · simpa [E] using hy
        · rw [he i h]
          exact hD i h
      · rw [wordValue_succ, wordValue_congr he, show E n = y by simp [E]]
    · rintro ⟨D, hD, rfl⟩
      exact ⟨_, ih.mpr ⟨D, fun i hi => hD i (by omega), rfl⟩, D n, hD n (by omega), rfl⟩

theorem groupMenu_bound (ha : ∀ x ∈ A, x + Q * C ≤ P * C) (n : ℕ) :
    ∀ d ∈ groupMenu P Q A n, d + Q ^ n * C ≤ P ^ n * C := by
  intro d hd
  obtain ⟨D, hD, rfl⟩ := mem_groupMenu.mp hd
  simpa using (wordValue_bound (Q := Q) (P := fun _ => P) (D := D) (C := C)
    (n := n) fun i hi => ha (D i) (hD i hi))

end Erdos1110

/-!
# Strict price survives grouping

A fixed column and a fixed number of rows can be budgeted before adding
the front singleton. The grouped width can be required to be divisible
by the row overhead.
-/

open Real
namespace Erdos1110

variable {p q P Q M x y t : ℕ} {c : ℝ}

private theorem dominates {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b < n * a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (b / a)
  exact ⟨N, fun n hn => (div_lt_iff₀ ha).mp (hN.trans_le (by exact_mod_cast hn))⟩

private theorem logco_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a : ℝ) < Real.log (b : ℝ) ↔ a < b := by
  rw [Real.log_lt_log_iff (by positivity) (by positivity)]
  exact Nat.cast_lt

private theorem logco_mul_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Real.log ((a ^ n * b : ℕ) : ℝ) = n * Real.log (a : ℝ) + Real.log (b : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]

private theorem grouped_rates (hQ : 0 < Q) (hP : Q < P) (hM : Q < M)
    (hprice : c * (log (P : ℝ) - log (Q : ℝ)) < log (M : ℝ) - log (Q : ℝ))
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ t ∣ n ∧ Q ^ n * y < P ^ n * x ∧ Q ^ n * y < M ^ n ∧
    c * (log ((P ^ n * x : ℕ) : ℝ) - log ((Q ^ n * y : ℕ) : ℝ)) <
      log ((M ^ n : ℕ) : ℝ) - log ((Q ^ n * y : ℕ) : ℝ) := by
  have p0 := hQ.trans hP
  have m0 := hQ.trans hM
  obtain ⟨a, ha⟩ := dominates (sub_pos.mpr ((logco_lt hQ p0).mpr hP))
    (log (y : ℝ) - log (x : ℝ))
  obtain ⟨b, hb⟩ := dominates (sub_pos.mpr ((logco_lt hQ m0).mpr hM)) (log (y : ℝ))
  obtain ⟨d, hd⟩ := dominates (sub_pos.mpr hprice)
    (log (y : ℝ) + c * (log (x : ℝ) - log (y : ℝ)))
  let n := t * (a + b + d + 1)
  have hn : a + b + d + 1 ≤ n := Nat.le_mul_of_pos_left _ ht
  refine ⟨n, by omega, dvd_mul_right _ _, ?_, ?_, ?_⟩
  · rw [← logco_lt (by positivity) (by positivity), logco_mul_pow hQ hy, logco_mul_pow p0 hx]
    linarith only [ha n (by omega)]
  · rw [← logco_lt (by positivity) (by positivity), logco_mul_pow hQ hy, Nat.cast_pow, log_pow]
    linarith only [hb n (by omega)]
  · rw [logco_mul_pow p0 hx, logco_mul_pow hQ hy, Nat.cast_pow, log_pow]
    linarith only [hd n (by omega)]

/-- Pack enough copies to pay fixed overheads of `r` columns and `s` rows,
with an independently prescribed positive divisor `t` of the grouped width. -/
theorem StrictMenu.budget (hs : StrictMenu p q c) (hp : 1 < p) (hq : 1 < q)
    (hc : Nat.Coprime p q) (ht : 0 < t) (r s : ℕ) :
    ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ t ∣ w ∧ q^(w+s) < p^(h+r) ∧
      (∀ d ∈ D, BoxRep p q h w d) ∧ Set.InjOn (fun d => d % p^h) (D : Set ℕ) ∧
      q^(w+s) < D.card ∧ c * (log ((p^(h+r) : ℕ) : ℝ) - log ((q^(w+s) : ℕ) : ℝ)) <
      log (D.card : ℝ) - log ((q^(w+s) : ℕ) : ℝ) := by
  obtain ⟨h, w, A, hh, hw, hlt, hrep, hinj, hm, hg⟩ := hs
  have p0 : 0 < p := by omega
  have q0 : 0 < q := by omega
  obtain ⟨n, hn, htn, h₁, h₂, h₃⟩ :=
    grouped_rates (Nat.pow_pos q0) hlt hm hg
      (show 0 < p ^ r from Nat.pow_pos p0) (show 0 < q ^ s from Nat.pow_pos q0) ht
  have hjoin := hc.pow h w
  have hcap := Nat.pow_pos (n := h) p0
  refine ⟨h * n, w * n, groupMenu (p ^ h) (q ^ w) A n,
    Nat.mul_pos hh hn, Nat.mul_pos hw hn, dvd_mul_of_dvd_right htn w, ?_,
    groupMenu_box hp hq hc hrep n, ?_, ?_, ?_⟩
  · simpa only [pow_add, pow_mul] using h₁
  · rw [pow_mul]
    exact groupMenu_injOn hcap hjoin hinj n
  · rw [groupMenu_card hcap hjoin hinj]
    simpa only [pow_add, pow_mul] using h₂
  · rw [groupMenu_card hcap hjoin hinj]
    simpa only [pow_add, pow_mul] using h₃

theorem StrictMenu.overhead (hs : StrictMenu p q c) (hp : 1 < p) (hq : 1 < q)
    (hc : Nat.Coprime p q) (_hc0 : 0 < c) (ht : 0 < t) :
    ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ t ∣ w ∧ q^(w+t) < p^(h+1) ∧
      (∀ d ∈ D, BoxRep p q h w d) ∧ Set.InjOn (fun d => d % p^h) (D : Set ℕ) ∧
      q^(w+t) < D.card ∧ c * (log ((p^(h+1) : ℕ) : ℝ) - log ((q^(w+t) : ℕ) : ℝ)) <
      log (D.card : ℝ) - log ((q^(w+t) : ℕ) : ℝ) :=
  hs.budget hp hq hc ht 1 t

end Erdos1110

end AntichainPrice

section MenuCarry

/-! Finite label counts for one more adaptive choice. The outgoing label
is tested on ordinary numerators. A residue modulo Q records all the
extra information about the prefix that the next transition needs. -/

namespace Erdos1110.Menu

open Finset Price
variable {Q M j x y d s : ℕ}

section One
variable {P : ℕ}

/-- The carry residue determines which next target is hit. -/
theorem next_test {i t : Fin Q} (hq : 0 < Q)
    (hs : s ≡ M * x + Q^j * i.val [MOD Q^(j+1)]) :
    P * s + Q^j * d ≡ M * P * child j x t [MOD Q^(j+1)] ↔
      P * i.val + d ≡ M * P * t.val [MOD Q] := by
  have hu := (hs.mul_left P).add_right (Q^j * d)
  rw [show P * (M * x + Q^j * i.val) + Q^j * d =
    P * (M*x) + Q^j * (P * i.val + d) by ring] at hu
  rw [show M * P * child j x t = P * (M*x) + Q^j * (M*P*t.val) by unfold child; ring]
  constructor
  · intro h
    have he := Nat.ModEq.add_left_cancel' _ (hu.symm.trans h)
    rw [pow_succ] at he
    exact Nat.ModEq.mul_left_cancel' (Nat.pow_pos hq).ne' he
  · intro h
    apply hu.trans
    rw [pow_succ]
    exact (h.mul_left' (Q^j)).add_left (P * (M*x))

/-- Solving for the carry gives a permutation of the next target digit. -/
noncomputable def solveFin (hq : 0 < Q) (hp : Nat.Coprime Q P) (x y : ℕ) : Fin Q :=
  ⟨(Classical.choose (solve hq hp x y)) % Q, Nat.mod_lt _ hq⟩

theorem solveFin_spec (hq : 0 < Q) (hp : Nat.Coprime Q P) (x y : ℕ) :
    P * (solveFin hq hp x y).val + x ≡ y [MOD Q] :=
  (((Nat.mod_modEq _ Q).mul_left P).add_right x).trans (Classical.choose_spec (solve hq hp x y))

noncomputable def sigma (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (d : ℕ) : Equiv.Perm (Fin Q) :=
  let f := fun t : Fin Q => solveFin hq hp d (M * P * t.val)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨by
      intro t u he
      have ht : P * (f t).val + d ≡ M * P * t.val [MOD Q] := solveFin_spec hq hp _ _
      rw [he] at ht
      have hu : P * (f u).val + d ≡ M * P * u.val [MOD Q] := solveFin_spec hq hp _ _
      exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (hm.mul_right hp)
        (ht.symm.trans hu)).eq_of_lt_of_lt t.isLt u.isLt), rfl⟩)

theorem sigma_iff (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M)
    (d : ℕ) (t i : Fin Q) :
    sigma hq hp hm d t = i ↔ P*i.val + d ≡ M*P*t.val [MOD Q] := by
  have h : P*(sigma hq hp hm d t).val + d ≡ M*P*t.val [MOD Q] :=
    solveFin_spec hq hp _ _
  constructor
  · rintro rfl
    exact h
  · intro hi
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hp
      (Nat.ModEq.add_right_cancel' _ (h.trans hi.symm))).eq_of_lt_of_lt
      (sigma hq hp hm d t).isLt i.isLt)

theorem sigma_label (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M)
    (d e : ℕ) (t : Fin Q) :
    sigma hq hp hm d t = sigma hq hp hm e t ↔ d ≡ e [MOD Q] := by
  rw [sigma_iff]
  have he := (sigma_iff hq hp hm e t _).mp rfl
  exact ⟨fun hd => Nat.ModEq.add_left_cancel' _ (hd.trans he.symm),
    fun hd => (hd.add_left _).trans he⟩

/-- With the target digit fixed, varying the digit residue is also a permutation. -/
noncomputable def residuePerm (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (t : Fin Q) : Equiv.Perm (Fin Q) :=
  let f := fun d : Fin Q => sigma hq hp hm d.val t
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun d e he => Fin.ext (((sigma_label hq hp hm d.val e.val t).mp he).eq_of_lt_of_lt
      d.isLt e.isLt), rfl⟩)

end One

variable {P : ℕ → ℕ} {D : ℕ → Finset ℕ}

def mult (P : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, P i

def words (D : ℕ → Finset ℕ) (j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun i : Fin j => D i.val)

def labelCount (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ) : ℕ :=
  fiber Q P D j (mult P j * x)

def carrySet (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ)
    (i : Fin Q) : Finset (Fin j → ℕ) :=
  (words D j).filter (fun s => wordValue Q P (rawWord s) j ≡
    mult P j * x + Q^j * i.val [MOD Q^(j+1)])

noncomputable def carryLaw (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ)
    (i : Fin Q) : ℝ :=
  ((carrySet Q P D j x i).card : ℝ) / labelCount Q P D j x

theorem carry_sum (hQ : 0 < Q) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ) :
    ∑ i, (carrySet Q P D j x i).card = labelCount Q P D j x := by
  let S := carrySet Q P D j x
  have he : (univ.biUnion S) = fiberSet Q P D j (mult P j * x) := by
    ext d
    constructor
    · intro hd
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
      obtain ⟨hm, h⟩ := mem_filter.mp hi
      rw [pow_succ] at h
      have ht := (dvd_mul_right (Q^j) i.val).modEq_zero_nat.add_left (mult P j * x)
      rw [add_zero] at ht
      exact mem_filter.mpr ⟨hm, (h.of_mul_right Q).trans ht⟩
    · intro hd
      obtain ⟨hm, h⟩ := mem_filter.mp hd
      obtain ⟨i, hi⟩ := extend (Nat.pow_pos hQ) hQ h.symm
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hm,
        by simpa only [pow_succ] using hi.symm⟩⟩
  have hdis : ((univ : Finset (Fin Q)) : Set (Fin Q)).PairwiseDisjoint S := by
    intro i _ i' _ hi
    apply disjoint_left.mpr
    intro d hd hd'
    have h := (mem_filter.mp hd).2.symm.trans (mem_filter.mp hd').2
    rw [pow_succ] at h
    apply hi
    exact Fin.ext ((Nat.ModEq.mul_left_cancel' (Nat.pow_pos hQ).ne'
      (Nat.ModEq.add_left_cancel' _ h)).eq_of_lt_of_lt i.isLt i'.isLt)
  exact (card_biUnion hdis).symm.trans (congrArg Finset.card he)

theorem carry_one (hQ : 0 < Q) (hd : 0 < labelCount Q P D j x) :
    ∑ i, carryLaw Q P D j x i = 1 := by
  unfold carryLaw
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, carry_sum hQ, mul_inv_cancel₀]
  exact_mod_cast hd.ne'

theorem wordValue_init (Q : ℕ) (P : ℕ → ℕ) (s : Fin (j+1) → ℕ) :
    wordValue Q P (rawWord s) (j+1) =
      P j * wordValue Q P (rawWord (Fin.init s)) j + Q^j * s (Fin.last j) := by
  have he (i : ℕ) (hi : i < j) :
      rawWord s i = rawWord (Fin.init s) i := by
    simp only [rawWord, dite_eq_left hi, dite_eq_left (show i < j+1 by omega), Fin.init]
    rfl
  have hlast : rawWord s j = s (Fin.last j) := by
    simp only [rawWord, dite_eq_left (Nat.lt_succ_self j)]
    rfl
  rw [wordValue_succ, wordValue_congr he, hlast]

theorem wordValue_step_iff (hQ : 0 < Q) (hp : Nat.Coprime Q (P j))
    (hm : Nat.Coprime Q (mult P j)) (t : Fin Q) (s : Fin (j+1) → ℕ) :
    wordValue Q P (rawWord s) (j+1) ≡ mult P (j+1) * child j x t [MOD Q^(j+1)] ↔
      wordValue Q P (rawWord (Fin.init s)) j ≡ mult P j * x +
        Q^j * (sigma hQ hp hm (s (Fin.last j)) t).val [MOD Q^(j+1)] := by

  let i := sigma hQ hp hm (s (Fin.last j)) t
  let u := mult P j * x + Q^j * i.val
  have hu : u ≡ mult P j * x + Q^j * i.val [MOD Q^(j+1)] := Nat.ModEq.refl _
  have hnext := (next_test (t := t) (d := s (Fin.last j)) (P := P j) hQ hu).mpr
    ((sigma_iff hQ hp hm (s (Fin.last j)) t i).mp rfl)
  rw [wordValue_init, show mult P (j+1) = mult P j * P j by exact prod_range_succ P j]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (hp.pow_left (j+1))
      (Nat.ModEq.add_right_cancel' _ (h.trans hnext.symm))
  · intro h
    exact ((h.mul_left (P j)).add_right _).trans hnext

theorem label_step (hQ : 0 < Q) (hp : Nat.Coprime Q (P j))
    (hm : Nat.Coprime Q (mult P j)) (D : ℕ → Finset ℕ) (x : ℕ) (t : Fin Q) :
    labelCount Q P D (j+1) (child j x t) =
      ∑ d ∈ D j, (carrySet Q P D j x (sigma hQ hp hm d t)).card := by
  let S := fiberSet Q P D (j+1) (mult P (j+1) * child j x t)
  let last := fun s : Fin (j+1) → ℕ => s (Fin.last j)
  have hs (s : Fin (j+1) → ℕ) : s ∈ S ↔ last s ∈ D j ∧
      Fin.init s ∈ carrySet Q P D j x (sigma hQ hp hm (last s) t) := by
    simp only [S, fiberSet, mem_filter, Fintype.mem_piFinset, Fin.forall_fin_succ',
      wordValue_step_iff hQ hp hm, carrySet, words, and_assoc]
    exact and_left_comm
  have hmem : Set.MapsTo last S ↑(D j) := fun s sh => ((hs s).mp sh).1

  change S.card = _
  rw [card_eq_sum_card_fiberwise hmem]
  refine sum_congr rfl ?_
  intro d hd
  let append (u : Fin j → ℕ) : Fin (j+1) → ℕ := Fin.snoc u d
  refine card_bij' (fun s _ => Fin.init s) (fun u _ => append u) ?_ ?_ ?_ ?_
  · intro s h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hh := ((hs s).mp h₁).2
    rw [h₂] at hh
    exact hh
  · intro u hu
    have he : last (append u) = d := Fin.snoc_last _ _
    refine mem_filter.mpr ⟨(hs _).mpr ?_, he⟩
    rw [he, show Fin.init (append u) = u by exact Fin.init_snoc _ _]
    exact ⟨hd,hu⟩
  · intro s sh
    have he : s (Fin.last j) = d := (mem_filter.mp sh).2
    change append (Fin.init s) = s
    unfold append
    rw [← he]
    exact Fin.snoc_init_self s
  · intro u _
    exact Fin.init_snoc _ _

end Erdos1110.Menu

end MenuCarry

section PriceGainLocal

/-! One-step gains for the adaptive selections. All laws are finite.
The arbitrary permutations include multiplication by units and translation
by a chosen residue. -/

open Finset Real
namespace Erdos1110.Price

variable {Q : ℕ} {δ ε : ℝ} {C : Fin Q → ℝ}

lemma log_quadratic {x : ℝ} (hδu : δ ≤ 1/2) (lo : 1-δ ≤ x) (hi : x ≤ 1+δ) :
    x-1-2*δ^2 ≤ log x := by
  have hx : 0 < x := by linarith
  apply le_trans _ (one_sub_inv_le_log_of_pos hx)
  apply le_of_mul_le_mul_right _ hx
  rw [sub_mul 1, inv_mul_cancel₀ hx.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sq_nonneg δ)]

lemma log_linear {x : ℝ} (hδ : 0 ≤ δ) (hδu : δ ≤ 1/2) (lo : 1-δ ≤ x) :
    -2*δ ≤ log x := by
  have hp : 0 < 1-δ := by linarith
  apply le_trans _ (Real.log_le_log hp lo)
  nlinarith [log_quadratic hδu (le_refl (1-δ)) (by linarith)]

lemma first_split (hQ : 0 < Q) (hδ : 0 ≤ δ) (hs : ∑ t, C t = 1) :
    (∀ t, 1-δ ≤ (Q:ℝ)*C t ∧ (Q:ℝ)*C t ≤ 1+δ) ∨
    ∃ t, 1 + δ/Q ≤ (Q:ℝ)*C t := by
  by_cases h : ∃ t, 1 + δ/Q ≤ (Q:ℝ)*C t
  · exact Or.inr h
  push Not at h
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hu : δ/Q ≤ δ := div_le_self hδ (by exact_mod_cast hQ : 1 ≤ (Q:ℝ))
  have hs' : (∑ t, (1 + δ/Q - (Q:ℝ)*C t)) = δ := by
    rw [sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  left
  intro t
  have hi : 1 + δ/Q - (Q:ℝ)*C t ≤ δ := by
    exact (single_le_sum (f := fun j => 1 + δ/Q - (Q:ℝ)*C j)
      (fun j _ => sub_nonneg.mpr (h j).le) (mem_univ t)).trans_eq hs'
  constructor
  · linarith [div_nonneg hδ hq.le]
  · linarith [h t]

lemma first_rescue (hQ : 0 < Q) (hδ : 0 ≤ δ) (hδu : δ ≤ 1/2)
    {x : ℝ} (hx : 1 + δ/Q ≤ x) :
    0 < x ∧ δ / (2*Q) ≤ log x := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hu : δ/Q ≤ δ := div_le_self hδ (by exact_mod_cast hQ : 1 ≤ (Q:ℝ))
  have hz := div_nonneg hδ hq.le
  have hp : 0 < 1+δ/Q := by linarith
  refine ⟨hp.trans_le hx, ?_⟩
  apply le_trans _ (Real.log_le_log hp hx)
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [show δ/(2*Q) = δ/Q/2 by ring]
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul 1, inv_mul_cancel₀ hp.ne']
  nlinarith [mul_nonneg hz (show 0 ≤ 1-δ/Q by linarith)]

theorem first_normal {α : Type*} {s : Finset α} {μ : α → ℝ}
    (hs : ∑ t, C t = 1)
    (hc : ∀ t, 1-δ ≤ (Q:ℝ)*C t ∧ (Q:ℝ)*C t ≤ 1+δ)
    (hm : ∀ a ∈ s, 0 ≤ μ a) (hm1 : ∑ a ∈ s, μ a = 1)
    (σ : α → Equiv.Perm (Fin Q)) :
    (∑ t, mix C s μ σ t) = Q ∧
      ∀ t, 1-δ ≤ mix C s μ σ t ∧ mix C s μ σ t ≤ 1+δ := by
  have he (t : Fin Q) : mix C s μ σ t = ∑ a ∈ s, μ a * ((Q:ℝ) * C (σ a t)) := by
    rw [mix, mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  constructor
  · simp_rw [he]
    rw [sum_comm]
    calc
      _ = ∑ a ∈ s, μ a * Q := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, ← mul_sum, Equiv.sum_comp, hs, mul_one]
      _ = _ := by rw [← sum_mul, hm1, one_mul]
  · intro t
    rw [he]
    constructor
    · calc
        _ = ∑ a ∈ s, μ a * (1-δ) := by rw [← sum_mul, hm1, one_mul]
        _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc _).1 (hm a ha)
    · calc
        _ ≤ ∑ a ∈ s, μ a * (1+δ) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc _).2 (hm a ha)
        _ = _ := by rw [← sum_mul, hm1, one_mul]

lemma second_rescue {x : ℝ} (hx : 2 < x) : 0 < x ∧ log 2 ≤ log x :=
  ⟨by linarith, Real.log_le_log (by norm_num) hx.le⟩

/-- A dense set omits relative mass at most twice its omitted fraction.
We use the weaker lower bound 1−2ε to keep the proof independent of
rounding the number of available residues. -/
theorem second_normal (hQ : 0 < Q) (hε : 0 ≤ ε) (hεu : ε ≤ 1/4)
    (hs : ∑ t, C t = 1) (hc : ∀ t, (Q:ℝ)*C t ≤ 2)
    {s : Finset (Fin Q)} (hd : (1-ε)*(Q:ℝ) ≤ s.card)
    (σ : Equiv.Perm (Fin Q)) :
    1-2*ε ≤ partialMass C s σ ∧ 0 < partialMass C s σ ∧
      -4*ε ≤ log (partialMass C s σ) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hp : 0 < (s.card:ℝ) := (mul_pos (by linarith : 0 < 1-ε) hq).trans_le hd
  have hc' : (sᶜ.card:ℝ) + s.card = Q := by
    exact_mod_cast (show sᶜ.card + s.card = Q by simp)
  have ht : (Q:ℝ) * (∑ a ∈ s, C (σ a)) + (∑ a ∈ sᶜ, (Q:ℝ)*C (σ a)) = Q := by
    rw [← mul_sum, ← mul_add, sum_add_sum_compl, Equiv.sum_comp, hs, mul_one]
  have ho : (∑ a ∈ sᶜ, (Q:ℝ)*C (σ a)) ≤ (sᶜ.card:ℝ)*2 := by
    calc
      _ ≤ ∑ _a ∈ sᶜ, (2:ℝ) := sum_le_sum fun a _ => hc _
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hlo : 1-2*ε ≤ partialMass C s σ := by
    rw [partialMass, le_div_iff₀ hp]
    have hsc : (s.card:ℝ) ≤ Q := by linarith [show 0 ≤ (sᶜ.card:ℝ) by positivity]
    have h₁ := mul_le_mul_of_nonneg_left hsc (by linarith : 0 ≤ 1-2*ε)
    linarith
  exact ⟨hlo, by linarith, by
    linarith [log_linear (δ := 2*ε) (by linarith) (by linarith) hlo]⟩

end Erdos1110.Price

end PriceGainLocal

section MenuScores

/-! One-step identities for log relative mass, including a rescue at any
prescribed residue and an incomplete yet equally represented list. -/

namespace Erdos1110.Menu
open Finset Real Price

variable {Q j x P M : ℕ} {D : Finset ℕ} {B : ℕ → ℕ} {W : ℕ → Finset ℕ}

noncomputable def weight (W : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((W i).card : ℝ)

noncomputable def score (Q : ℕ) (B : ℕ → ℕ) (W : ℕ → Finset ℕ) (j x : ℕ) : ℝ :=
  log ((labelCount Q B W j x : ℝ) * (Q : ℝ)^j / weight W j)

noncomputable def ratio (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M)
    (C : Fin Q → ℝ) (D : Finset ℕ) (t : Fin Q) :=
  mix C D (fun _ => ((D.card : ℝ)⁻¹)) (sigma hq hp hm) t

theorem ratio_step (hq : 0 < Q) (hp : Nat.Coprime Q (B j))
    (hm : Nat.Coprime Q (mult B j)) (W : ℕ → Finset ℕ) (x : ℕ) (t : Fin Q) :
    ratio hq hp hm (carryLaw Q B W j x) (W j) t =
      (Q : ℝ) * (labelCount Q B W (j+1) (child j x t) : ℝ) /
        ((W j).card * (labelCount Q B W j x : ℝ)) := by
  rw [label_step hq hp hm, ratio, mix, ← mul_sum]
  simp only [carryLaw]
  simp only [div_eq_mul_inv, mul_inv, Nat.cast_sum]
  rw [← sum_mul]
  ring

theorem score_step (hq : 0 < Q) (hp : Nat.Coprime Q (B j))
    (hm : Nat.Coprime Q (mult B j)) (hw : 0 < weight W j)
    (hc : 0 < labelCount Q B W j x) (hd : 0 < (W j).card)
    (t : Fin Q) (hs : 0 < ratio hq hp hm (carryLaw Q B W j x) (W j) t) :
    0 < labelCount Q B W (j+1) (child j x t) ∧
      score Q B W (j+1) (child j x t) = score Q B W j x +
        log (ratio hq hp hm (carryLaw Q B W j x) (W j) t) := by
  have ht : 0 < labelCount Q B W (j+1) (child j x t) := by
    by_contra! h
    rw [ratio_step, Nat.eq_zero_of_le_zero h] at hs
    simp only [Nat.cast_zero, mul_zero, zero_div, lt_self_iff_false] at hs
  refine ⟨ht, ?_⟩
  have h0 : 0 < (labelCount Q B W j x : ℝ) * (Q : ℝ)^j / weight W j := by positivity
  rw [score, score, ← Real.log_mul h0.ne' hs.ne', ratio_step,
    show weight W (j+1) = weight W j * (W j).card by exact prod_range_succ _ _, pow_succ]
  congr 1
  field_simp

theorem ratio_normal {δ : ℝ} {C : Fin Q → ℝ} (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (hd : 0 < D.card) (hC : ∑ i, C i = 1)
    (hc : ∀ i, 1-δ ≤ (Q:ℝ)*C i ∧ (Q:ℝ)*C i ≤ 1+δ) :
    (∑ i, ratio hq hp hm C D i) = Q ∧
      ∀ i, 1-δ ≤ ratio hq hp hm C D i ∧ ratio hq hp hm C D i ≤ 1+δ := by
  apply Price.first_normal hC hc
  · intro _ _
    positivity
  · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast hd.ne'

/-- Every digit giving the specified offset contributes the same carry mass. -/
theorem ratio_rescue {C : Fin Q → ℝ} (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (hd : 0 < D.card) (t i : Fin Q)
    (hr : ∀ d ∈ D, d ≡ ((residuePerm hq hp hm t).symm i).val [MOD Q]) :
    ratio hq hp hm C D t = (Q:ℝ) * C i := by
  unfold ratio mix
  have he (d : ℕ) (hh : d ∈ D) : sigma hq hp hm d t = i := by
    exact ((sigma_label hq hp hm _ _ _).mpr (hr d hh)).trans
      ((residuePerm hq hp hm t).apply_symm_apply i)
  rw [← mul_sum, sum_congr rfl (fun d hd => congrArg C (he d hd)), sum_const,
    nsmul_eq_mul, ← mul_assoc ((D.card:ℝ)⁻¹), inv_mul_cancel₀, one_mul]
  exact_mod_cast hd.ne'

def residue (hq : 0 < Q) (d : ℕ) : Fin Q := ⟨d % Q, Nat.mod_lt d hq⟩

theorem residue_iff (hq : 0 < Q) (d : ℕ) (i : Fin Q) :
    residue hq d = i ↔ d ≡ i.val [MOD Q] := by
  rw [Fin.ext_iff]
  exact ⟨fun h => h.trans (Nat.mod_eq_of_lt i.isLt).symm,
    fun h => Eq.trans h (Nat.mod_eq_of_lt i.isLt)⟩

def EvenOn (hq : 0 < Q) (G : Finset (Fin Q)) (T : ℕ) (D : Finset ℕ) : Prop :=
  Set.MapsTo (residue hq) (D : Set ℕ) (G : Set (Fin Q)) ∧
  ∀ i ∈ G, (D.filter fun d => residue hq d = i).card = T

theorem EvenOn.card {hq : 0 < Q} {G : Finset (Fin Q)} {T : ℕ} (he : EvenOn hq G T D) :
    D.card = G.card * T := by
  rw [card_eq_sum_card_fiberwise he.1, sum_congr rfl he.2, sum_const, smul_eq_mul]

theorem ratio_partial {C : Fin Q → ℝ} {G : Finset (Fin Q)} {T : ℕ}
    (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M) (t : Fin Q)
    (he : EvenOn hq G T D) (ht : 0 < T) :
    ratio hq hp hm C D t = partialMass C G (residuePerm hq hp hm t) := by
  have hs : (∑ d ∈ D, C (sigma hq hp hm d t)) =
      (T : ℝ) * ∑ i ∈ G, C (residuePerm hq hp hm t i) := by
    rw [← sum_fiberwise_of_maps_to (g := residue hq) (s := D) (t := G)
      (fun _ hd => he.1 hd), mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have hu (d : ℕ) (hd : d ∈ D.filter fun d => residue hq d = i) :
        C (sigma hq hp hm d t) = C (residuePerm hq hp hm t i) :=
      congrArg C ((sigma_label hq hp hm d i.val t).mpr
        ((residue_iff hq d i).mp (mem_filter.mp hd).2))
    rw [sum_congr rfl hu, sum_const, nsmul_eq_mul, he.2 i hi]
  rw [ratio, mix, ← mul_sum, hs, he.card, Nat.cast_mul, partialMass]
  simp only [div_eq_mul_inv, mul_inv]
  rw [show ((G.card:ℝ)⁻¹ * (T:ℝ)⁻¹) * ((T:ℝ) * ∑ i ∈ G,
      C (residuePerm hq hp hm t i)) =
      (G.card:ℝ)⁻¹ * ∑ i ∈ G, C (residuePerm hq hp hm t i) by
        rw [mul_assoc, ← mul_assoc ((T:ℝ)⁻¹), inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_mul]]
  ring

@[simp] theorem label_zero (Q : ℕ) (B : ℕ → ℕ) (W : ℕ → Finset ℕ) :
    labelCount Q B W 0 0 = 1 := by
  simp [labelCount, fiber, fiberSet, Nat.ModEq]

@[simp] theorem score_zero (Q : ℕ) (B : ℕ → ℕ) (W : ℕ → Finset ℕ) :
    score Q B W 0 0 = 0 := by
  simp [score, weight]

theorem score_cap {b : ℝ} (hq : 0 < Q)
    (hw : 0 < weight W j) (hc : 0 < labelCount Q B W j x)
    (hu : (labelCount Q B W j x : ℝ) * (Q : ℝ)^j ≤ exp (j * b) * weight W j) :
    score Q B W j x ≤ j * b :=
  (Real.log_le_iff_le_exp (by positivity :
    0 < (labelCount Q B W j x : ℝ) * (Q : ℝ)^j / weight W j)).mpr
    ((div_le_iff₀ hw).mpr hu)

end Erdos1110.Menu

end MenuScores

section MenuBank

/-! A finite choice of digit sets, one ordinary and one rescue per residue.
A profile is read only up to its current depth. -/

namespace Erdos1110.Menu
open Finset Price

abbrev Profile (Q : ℕ) := ℕ → Option (Fin Q)

def increment {Q : ℕ} : Option (Fin Q) → ℕ
  | none => 0
  | some _ => 1

def rescues {Q : ℕ} (j : ℕ) (s : Profile Q) : ℕ :=
  ∑ i ∈ range j, increment (s i)

structure Bank (Q : ℕ) where
  pos : 0 < Q
  modulus : Option (Fin Q) → ℕ
  digits : Option (Fin Q) → Finset ℕ
  tall : ∀ a, Q < modulus a
  prime : ∀ a, Nat.Coprime Q (modulus a)
  size : ∀ a, Q ≤ (digits a).card
  peel : ∀ a, Set.InjOn (fun d => d % modulus a) (digits a : Set ℕ)
  fixed : ∀ i j, modulus (some i) = modulus (some j)
  rescue : ∀ i, ∀ d ∈ digits (some i), d ≡ i.val [MOD Q]

namespace Bank

variable {Q j x n : ℕ} (b : Bank Q) (s : Profile Q)

def P : ℕ → ℕ := fun i => b.modulus (s i)

def W : ℕ → Finset ℕ := fun i => b.digits (s i)

def count (j x : ℕ) := labelCount Q (b.P s) (b.W s) j x

def valid (j x : ℕ) (s : Profile Q) := 0 < b.count s j x

noncomputable def F (j x : ℕ) (s : Profile Q) := score Q (b.P s) (b.W s) j x

noncomputable def C (j x : ℕ) := carryLaw Q (b.P s) (b.W s) j x

theorem prime_mult (j : ℕ) : Nat.Coprime Q (mult (b.P s) j) := by
  induction j with
  | zero => simp [mult]
  | succ j ih =>
    rw [mult, prod_range_succ]
    exact ih.mul_right (b.prime (s j))

noncomputable def gain (j x : ℕ) (a : Option (Fin Q)) (t : Fin Q) : ℝ :=
  ratio b.pos (b.prime a) (b.prime_mult s j) (b.C s j x) (b.digits a) t

theorem weight_pos (j : ℕ) : 0 < weight (b.W s) j :=
  prod_pos fun i _ => Nat.cast_pos.mpr (b.pos.trans_le (b.size (s i)))

theorem prefix_eq {u : Profile Q} (hu : ∀ i < j, s i = u i) (x : ℕ) :
    mult (b.P s) j = mult (b.P u) j ∧
    b.count s j x = b.count u j x ∧
    b.F j x s = b.F j x u ∧ b.C s j x = b.C u j x := by
  have hm : mult (b.P s) j = mult (b.P u) j :=
    prod_congr rfl fun i hi => congrArg b.modulus (hu i (mem_range.mp hi))
  have hw : weight (b.W s) j = weight (b.W u) j :=
    prod_congr rfl fun i hi => by simp only [W, hu i (mem_range.mp hi)]
  have hD : (fun i : Fin j => b.W s i.val) = (fun i : Fin j => b.W u i.val) :=
    funext fun i => congrArg b.digits (hu i.val i.isLt)
  have hV (d : Fin j → ℕ) : wordValue Q (b.P s) (rawWord d) j =
      wordValue Q (b.P u) (rawWord d) j := by
    suffices ∀ k ≤ j, wordValue Q (b.P s) (rawWord d) k =
        wordValue Q (b.P u) (rawWord d) k from this j le_rfl
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [wordValue_succ, wordValue_succ, ih (by omega),
        show b.P s k = b.P u k from congrArg b.modulus (hu k hk)]
  have hc : labelCount Q (b.P s) (b.W s) j x = labelCount Q (b.P u) (b.W u) j x := by
    unfold labelCount fiber fiberSet
    rw [hm, hD]
    simp_rw [hV]
  refine ⟨hm, hc, ?_, ?_⟩
  · unfold F score
    rw [hc, hw]
  · funext i
    unfold C carryLaw carrySet words
    rw [hc, hm, hD]
    simp_rw [hV]

theorem ratio_congr {P P' M M' : ℕ} {hQ : 0 < Q} {hp : Nat.Coprime Q P}
    {hp' : Nat.Coprime Q P'} {hm : Nat.Coprime Q M} {hm' : Nat.Coprime Q M'}
    {C C' : Fin Q → ℝ} {D D' : Finset ℕ} {t : Fin Q}
    (hP : P = P') (hM : M = M') (hC : C = C') (hD : D = D') :
    ratio hQ hp hm C D t = ratio hQ hp' hm' C' D' t := by
  subst P M C D
  rfl

theorem advance (hv : b.valid j x s) (a : Option (Fin Q)) (t : Fin Q)
    (hg : 0 < b.gain s j x a t) :
    ∃ u : Profile Q, b.valid (j+1) (child j x t) u ∧
      rescues (j+1) u = rescues j s + increment a ∧
      b.F (j+1) (child j x t) u = b.F j x s + Real.log (b.gain s j x a t) := by
  let u := Function.update s j a
  have hu : u j = a := Function.update_self _ _ _
  have he (i : ℕ) (hi : i < j) : s i = u i := (Function.update_of_ne hi.ne _ _).symm
  obtain ⟨hm,hc,hF,hC⟩ := b.prefix_eq s he x
  have hr : rescues (j+1) u = rescues j s + increment a := by
    rw [rescues, sum_range_succ, hu, rescues]
    exact congrArg (· + increment a) (sum_congr rfl (fun i hi =>
      congrArg increment (he i (mem_range.mp hi)).symm))
  have hvu : 0 < labelCount Q (b.P u) (b.W u) j x :=
    (show 0 < b.count s j x from hv).trans_eq hc
  have hg' : b.gain s j x a t = b.gain u j x (u j) t := by
    exact ratio_congr (congrArg b.modulus hu.symm) hm hC (congrArg b.digits hu.symm)
  rw [hg'] at hg
  obtain ⟨hv',hF'⟩ := score_step b.pos (b.prime (u j)) (b.prime_mult u j)
    (b.weight_pos u j) hvu (b.pos.trans_le (b.size (u j))) t hg
  refine ⟨u,hv',hr,?_⟩
  rw [hF, hg']
  exact hF'

theorem rescue_move (hv : b.valid j x s) (i : Fin Q)
    (hi : 0 < (Q : ℝ) * b.C s j x i) :
    ∃ next : Fin Q → Profile Q,
      (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      ∀ t, rescues (j+1) (next t) = rescues j s + 1 ∧
        b.F (j+1) (child j x t) (next t) =
          b.F j x s + Real.log ((Q : ℝ) * b.C s j x i) := by
  let hp := b.prime (some i)
  let hm := b.prime_mult s j
  have one (t : Fin Q) :
      ∃ u, b.valid (j+1) (child j x t) u ∧
      rescues (j+1) u = rescues j s + 1 ∧
      b.F (j+1) (child j x t) u = b.F j x s + Real.log ((Q : ℝ) * b.C s j x i) := by
    let r := (residuePerm b.pos hp hm t).symm i
    have hg : b.gain s j x (some r) t = (Q : ℝ) * b.C s j x i := by
      exact (ratio_congr (b.fixed r i) rfl rfl rfl).trans
        (ratio_rescue b.pos hp hm (b.pos.trans_le (b.size (some r))) t i (b.rescue r))
    rw [← hg]
    exact b.advance s hv (some r) t (hg.symm ▸ hi)
  choose next hv' hr hF using one
  exact ⟨next,hv',fun t => ⟨hr t,hF t⟩⟩

theorem normal_move (hv : b.valid j x s)
    (hi : ∀ t, 0 < b.gain s j x none t) :
    ∃ next : Fin Q → Profile Q,
      (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      ∀ t, rescues (j+1) (next t) = rescues j s ∧
        b.F (j+1) (child j x t) (next t) = b.F j x s + Real.log (b.gain s j x none t) := by
  choose next hv' hr hF using (fun t => b.advance s hv none t (hi t))
  exact ⟨next,hv',fun t => ⟨hr t,hF t⟩⟩

/-- Every profile obeys the same cap because the set of available actions is finite. -/
theorem uniform (hu : UniformTransport Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ x < Q^n, ∀ s, b.valid n x s → b.F n x s ≤ n*ε := by
  let B := univ.sup fun i => b.modulus i + (b.digits i).sup id
  obtain ⟨N,hN⟩ := hu B ε hε
  refine ⟨N, fun n hn x _ u hv => ?_⟩
  have hpu : ValidProfile Q B n (b.P u) (b.W u) := by
    intro i _
    have hB : b.modulus (u i) + (b.digits (u i)).sup id ≤ B :=
      le_sup (f := fun i => b.modulus i + (b.digits i).sup id) (mem_univ _)
    refine ⟨b.tall _, (Nat.le_add_right _ _).trans hB, (b.prime _).symm,
      b.size _, ?_, b.peel _⟩
    intro d hd
    exact (show d ≤ (b.digits (u i)).sup id from le_sup (f := id) hd).trans
      ((Nat.le_add_left _ _).trans hB)
  exact score_cap b.pos (b.weight_pos u n) hv (hN n hn _ _ hpu _)

end Bank

end Erdos1110.Menu

end MenuBank

section PriceGain

/-!
# Adaptive profile selection in two finite passes

The common upper bound for every deterministic profile enters only as
a bound on the score at a leaf. No stochastic independence of the
selected profile is assumed. The first pass controls the average number
of rescues. The second controls it separately at every leaf.
-/

open Finset Real
open scoped Classical

namespace Erdos1110.Price

variable {Q n : ℕ} {A : ℕ → ℕ → ℝ} {R : ℕ → ℕ → ℕ} {δ ε η b : ℝ}

lemma sum_children (Q j : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ range (Q^(j+1)), f y) =
      ∑ x ∈ range (Q^j), ∑ t : Fin Q, f (child j x t) := by
  have blocks (a k : ℕ) :
      (∑ i ∈ range (a*k), f i) = ∑ i ∈ range a, ∑ x ∈ range k, f (x+i*k) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
      exact congrArg (_ + ·) (sum_congr rfl fun x _ => by rw [add_comm])
  rw [pow_succ', blocks, sum_comm]
  exact sum_congr rfl fun x _ => (Fin.sum_univ_eq_sum_range (fun t => f (x+t*Q^j)) Q).symm

lemma tree_pointwise (hQ : 0 < Q) (F : ℕ → ℕ → ℝ) (h0 : 0 ≤ F 0 0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ t : Fin Q, F j x ≤ F (j+1) (child j x t)) :
    ∀ x < Q^n, 0 ≤ F n x := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    rw [show x=0 by omega]
    exact h0
  | succ n ih =>
    intro x hx
    have hp : 0 < Q^n := Nat.pow_pos hQ
    have he : x / Q^n < Q :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ'] at hx)
    let t : Fin Q := ⟨x/Q^n, he⟩
    have hm := Nat.mod_lt x hp
    have a := ih (fun j hj => step j (Nat.lt_succ_of_lt hj)) _ hm
    have e : child n (x%Q^n) t = x := by
      unfold child t
      dsimp only
      rw [mul_comm, Nat.mod_add_div]
    exact e ▸ a.trans (step n (Nat.lt_succ_self n) _ hm t)

lemma tree_mean (Q : ℕ) (F : ℕ → ℕ → ℝ) (h0 : 0 ≤ F 0 0)
    (step : ∀ j < n, ∀ x < Q^j,
      Q * F j x ≤ ∑ t : Fin Q, F (j+1) (child j x t)) :
    0 ≤ ∑ x ∈ range (Q^n), F n x := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [sum_children]
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    apply le_trans (mul_nonneg (Nat.cast_nonneg Q) prev)
    rw [mul_sum]
    exact sum_le_sum fun x hx => step n (Nat.lt_succ_self n) x (mem_range.mp hx)

noncomputable def score (Q : ℕ) (δ : ℝ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ)
    (j x : ℕ) : ℝ :=
  A j x + 2*δ^2*j - (δ/(2*Q)) * R j x

lemma first_score (hδu : δ ≤ 1/2) {j x : ℕ} (st : FirstStep Q δ A R j x) :
    Q * score Q δ A R j x ≤
      ∑ t : Fin Q, score Q δ A R (j+1) (child j x t) := by
  rcases st with ⟨r, hr, he⟩ | he
  · calc
      _ = ∑ t : Fin Q, (score Q δ A R j x + r t - 1) := by
        rw [sum_sub_distrib, sum_add_distrib, hr, sum_const, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        obtain ⟨lo,hi,hr',ha⟩ := he t
        unfold score
        rw [hr', ha, Nat.cast_add, Nat.cast_one]
        linarith [log_quadratic hδu lo hi]
  · calc
      _ = ∑ _t : Fin Q, score Q δ A R j x := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        obtain ⟨hr,ha⟩ := he t
        unfold score
        rw [hr]
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [sq_nonneg δ]

lemma first_mean (hQ : 0 < Q) (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hb : b ≤ δ^2)
    (ha : A 0 0 = 0) (hr : R 0 0 = 0)
    (steps : ∀ j < n, ∀ x < Q^j, FirstStep Q δ A R j x)
    (cap : ∀ x < Q^n, A n x ≤ n*b) :
    (∑ x ∈ range (Q^n), (R n x : ℝ)) ≤ 6*Q*δ*n*(Q:ℝ)^n := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hm := tree_mean (n := n) Q (score Q δ A R) (by simp [score, ha, hr])
    (fun j hj x hx => first_score hδu (steps j hj x hx))
  have hi : (δ/(2*Q)) * (∑ x ∈ range (Q^n), (R n x : ℝ)) ≤
      (Q:ℝ)^n * (3*δ^2*n) := by
    have hbound : 0 ≤ ∑ x ∈ range (Q^n), (3*δ^2*n - (δ/(2*Q)) * R n x) := by
      refine hm.trans (sum_le_sum fun x hx => ?_)
      unfold score
      linarith [cap x (mem_range.mp hx), mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, ← mul_sum] at hbound
    exact sub_nonneg.mp hbound
  apply le_of_mul_le_mul_left _ (show 0 < δ/(2*Q) by positivity)
  exact hi.trans_eq (by field_simp; ring)

theorem first_pass (hQ : 0 < Q) (hn : 0 < n) (hδ : 0 < δ) (hδu : δ ≤ 1/2)
    (hη : 0 < η) (hb : b ≤ δ^2) (ha : A 0 0 = 0) (hr : R 0 0 = 0)
    (steps : ∀ j < n, ∀ x < Q^j, FirstStep Q δ A R j x)
    (cap : ∀ x < Q^n, A n x ≤ n*b) :
    (∀ x < Q^n, -2*δ*n ≤ A n x) ∧
      (1-6*Q*δ/η)*(Q:ℝ)^n ≤ (goodLabels Q n η R).card := by
  constructor
  · have aux : ∀ x < Q^n, 0 ≤ A n x + 2*δ*n := by
      refine tree_pointwise (n := n) hQ (fun j x => A j x + 2*δ*j) (by simp [ha]) ?_
      intro j hj x hx t
      rw [Nat.cast_add, Nat.cast_one]
      rcases steps j hj x hx with ⟨r, _, he⟩ | he
      · obtain ⟨lo, _, _, hg⟩ := he t
        linarith [log_linear hδ.le hδu lo]
      · have hd : 0 ≤ δ/(2*Q) := by positivity
        linarith [(he t).2]
    exact fun x hx => by linarith [aux x hx]
  · have hm := first_mean hQ hδ hδu hb ha hr steps cap
    have h₁ : ∑ _x ∈ range (Q^n), η*n ≤
        ∑ x ∈ range (Q^n), ((R n x : ℝ) + if (R n x : ℝ) ≤ η*n then η*n else 0) := by
      refine sum_le_sum fun x _ => ?_
      split
      · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      · rename_i he
        rw [add_zero]
        exact (not_le.mp he).le
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, sum_add_distrib,
      ← sum_filter, sum_const, nsmul_eq_mul] at h₁
    apply le_of_mul_le_mul_right _ (show 0 < η*n by positivity)
    unfold goodLabels
    calc
      _ = (Q:ℝ)^n*(η*n) - 6*Q*δ*n*(Q:ℝ)^n := by field_simp
      _ ≤ _ := by linarith

theorem second_pass (hQ : 0 < Q) (hε : 0 ≤ ε) (ha : A 0 0 = 0) (hr : R 0 0 = 0)
    (steps : ∀ j < n, ∀ x < Q^j, SecondStep Q ε A R j x)
    (cap : ∀ x < Q^n, A n x ≤ n*b) :
    ∀ x < Q^n, -4*ε*n ≤ A n x ∧ (R n x : ℝ) ≤ (4*ε+b)*n/log 2 := by
  let F (j x : ℕ) := A j x + 4*ε*j - log 2 * R j x
  have aux : ∀ x < Q^n, 0 ≤ F n x := by
    refine tree_pointwise hQ F (by simp [F,ha,hr]) ?_
    intro j hj x hx t
    unfold F
    rcases steps j hj x hx with he | he
    · rw [(he t).1, Nat.cast_add, Nat.cast_one]
      linarith [(he t).2]
    · rw [(he t).1]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [(he t).2]
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  intro x hx
  have h := aux x hx
  unfold F at h
  constructor
  · linarith [mul_nonneg hl.le (Nat.cast_nonneg (R n x))]
  · rw [le_div_iff₀ hl]
    linarith [cap x hx]

end Erdos1110.Price

end PriceGain

section PriceBudget

/-!
# An explicit budget for the two passes

For a single normal step let e = log(L/Q), u = log(P/Q). The extra
log cost per rescue is h and the first padding costs j. The second
padding may have any fixed cost after n has been chosen. Both integer
roundings of the number of rescues are charged. The last conclusion
allows arbitrarily large drift and arbitrarily large additive slack.
-/

open Real Filter

namespace Erdos1110.Price

noncomputable def rawCount (e δ : ℝ) (n : ℕ) : ℕ :=
  ⌊exp (n*(e-2*δ))⌋₊

noncomputable def macroRate (e δ ε : ℝ) (n : ℕ) : ℝ :=
  log ((1-ε)*rawCount e δ n) - 4*ε

noncomputable def macroCount (e δ ε : ℝ) (n N : ℕ) : ℕ :=
  ⌊exp (N*macroRate e δ ε n)⌋₊

noncomputable def paddedDrift (u h j η : ℝ) (n : ℕ) : ℝ :=
  n*u + ⌈(n:ℝ)*η⌉₊*h + j

noncomputable def upperDrift (u h j j₂ η ε : ℝ) (n N : ℕ) : ℝ :=
  N*paddedDrift u h j η n + (⌈(5*ε/log 2)*N⌉₊:ℝ)*n*h + j₂

lemma rawCount_le {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) :
    Q^n * rawCount (log ((L:ℝ)/Q)) δ n ≤ L^n := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have e : (rawCount (log ((L:ℝ)/Q)) δ n : ℝ) ≤ (L:ℝ)^n / (Q:ℝ)^n := by
    calc
      _ ≤ exp (n*(log ((L:ℝ)/Q)-2*δ)) := Nat.floor_le (exp_pos _).le
      _ ≤ exp (n*log ((L:ℝ)/Q)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow]
  rw [le_div_iff₀ (by positivity)] at e
  rw [mul_comm]
  exact_mod_cast e

private lemma floor_log {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌊exp x⌋₊ ∧ x - log 2 < log (⌊exp x⌋₊ : ℝ) := by
  have hpos := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hx)
  have ha : (1:ℝ) ≤ ⌊exp x⌋₊ := by exact_mod_cast hpos
  have hl : exp x < (⌊exp x⌋₊ : ℝ) * 2 := by linarith [Nat.lt_floor_add_one (exp x)]
  have he := Real.log_lt_log (exp_pos _) hl
  rw [Real.log_exp, Real.log_mul (by linarith) (by norm_num)] at he
  exact ⟨hpos, by linarith⟩

private lemma eventually_large {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < n*a := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B/a)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (div_lt_iff₀ ha).mp (hm.trans_le (by exact_mod_cast hn))

private lemma choose_tolerances {Q : ℕ} {e u c h : ℝ} (hQ : 0 < Q) (hc : 0 < c)
    (hh : 0 < h) (he : c*u < e) :
    ∃ δ η ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧ η ≤ 1/4 ∧
      0 < ε ∧ ε ≤ 1/4 ∧ ε = 6*(Q:ℝ)*δ/η ∧
      c*(u+η*h+(5*ε/log 2)*h) < e-2*δ := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hq1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  let D := 2+c*h*(1+5/log 2)
  have hD : 0 < D := by unfold D; positivity
  let t := min (1/4) ((e-c*u)/(2*D))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht' : t ≤ 1/4 := min_le_left _ _
  have hloss : t*(2*D) ≤ e-c*u :=
    (le_div_iff₀ (by positivity : 0 < 2*D)).mp (min_le_right _ _)
  let δ := t*t/(6*(Q:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hdt : δ ≤ t := (div_le_iff₀ (by positivity : 0 < 6*(Q:ℝ))).mpr
    (mul_le_mul_of_nonneg_left (by linarith) ht.le)
  refine ⟨δ,t,t,hd,by linarith,ht,ht',ht,ht',?_,?_⟩
  · unfold δ
    field_simp
  · have hh' : c*(u+t*h+(5*t/log 2)*h) + 2*δ ≤ c*u + t*D := by
      unfold D
      rw [show 5*t/log 2 = (5/log 2)*t by ring]
      linarith
    linarith

private lemma final_budget {e u c h j δ η ε : ℝ} {n : ℕ}
    (hn : 0 < n) (hu : 0 < u) (hc : 0 < c) (hh : 0 < h) (hε : 0 < ε)
    (hr : 0 < macroRate e δ ε n)
    (hgap : c*(paddedDrift u h j η n + (5*ε/log 2)*n*h) < macroRate e δ ε n)
    (B j₂ : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < macroCount e δ ε n N ∧
      B < (n:ℝ)*N*u ∧
      c*upperDrift u h j j₂ η ε n N + B < log (macroCount e δ ε n N : ℝ) := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  filter_upwards [eventually_ge_atTop 1, eventually_large (mul_pos hn' hu) B,
      eventually_large (sub_pos.mpr hgap) (log 2 + c*(n*h+j₂) + B)] with N hN hB hM
  have hfloor := floor_log (mul_nonneg (Nat.cast_nonneg N) hr.le)
  refine ⟨hN, hfloor.1, by linarith, ?_⟩
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ (5*ε/log 2)*N by positivity)
  have hextra := mul_le_mul_of_nonneg_right hc'.le (mul_pos hn' hh).le
  have huf : upperDrift u h j j₂ η ε n N ≤
      N * (paddedDrift u h j η n + (5*ε/log 2)*n*h) + (n*h+j₂) := by
    unfold upperDrift
    linarith
  unfold macroCount
  linarith [hfloor.2, mul_le_mul_of_nonneg_left huf hc.le]

/-- Choose fixed tolerances first. Take n sufficiently large. Only after n
is fixed does the second padding cost have to be given. The two upper
transport errors may be taken at most δ² and ε respectively. -/
theorem price_budget {Q : ℕ} {e u c h j : ℝ} (hQ : 0 < Q) (hu : 0 < u)
    (hc : 0 < c) (hh : 0 < h) (hj : 0 ≤ j) (he : c*u < e) (B : ℝ) :
    ∃ δ η ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧ η ≤ 1/4 ∧
      0 < ε ∧ ε ≤ 1/4 ∧ ε = 6*(Q:ℝ)*δ/η ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 ≤ rawCount e δ n ∧
        ⌈(n:ℝ)*η⌉₊*h + j < n*h ∧ 0 < macroRate e δ ε n ∧
        ∀ j₂ : ℝ, ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < macroCount e δ ε n N ∧
          B < (n:ℝ)*N*u ∧
          c*upperDrift u h j j₂ η ε n N + B < log (macroCount e δ ε n N : ℝ) := by
  obtain ⟨δ,η,ε,hd,hdu,ht,htu,hε,hεu,hformula,hgap⟩ := choose_tolerances hQ hc hh he
  refine ⟨δ,η,ε,hd,hdu,ht,htu,hε,hεu,hformula,?_⟩
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hraw : 0 < e-2*δ := lt_trans (by positivity) hgap
  have hs : 0 < (1-η)*h := mul_pos (by linarith) hh
  filter_upwards [eventually_ge_atTop 1, eventually_large hraw (log 2),
      eventually_large hs (h+j),
      eventually_large (sub_pos.mpr hgap) (log 2 - log (1-ε) + 4*ε + c*(h+j))]
      with n hn hnT hnH hnM
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hm : 2 ≤ rawCount e δ n := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat]
    exact ((Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mp hnT).le
  have hf := floor_log (mul_pos hn' hraw).le
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*η by positivity)
  have hextra := mul_le_mul_of_nonneg_right hceil.le hh.le
  have huf : paddedDrift u h j η n + (5*ε/log 2)*n*h ≤
      n * (u+η*h+(5*ε/log 2)*h) + (h+j) := by
    unfold paddedDrift
    linarith
  have hgap' : c*(paddedDrift u h j η n + (5*ε/log 2)*n*h) < macroRate e δ ε n := by
    have hcnt : 0 < (rawCount e δ n : ℝ) := by exact_mod_cast (show 0 < rawCount e δ n by omega)
    unfold macroRate
    rw [Real.log_mul (by linarith) hcnt.ne']
    have hrnd : n*(e-2*δ) - log 2 < log (rawCount e δ n : ℝ) := hf.2
    linarith [mul_le_mul_of_nonneg_left huf hc.le]
  have hr : 0 < macroRate e δ ε n := by
    apply lt_trans _ hgap'
    unfold paddedDrift
    positivity
  refine ⟨hn, hm, by linarith, hr, ?_⟩
  exact final_budget hn hu hc hh hε hr hgap' B

/-! Converting a score and a number of rescue steps back to integer counts. -/

private lemma leaf_count {Q k f : ℕ} {a e M : ℝ} (hQ : 0 < Q) (hf : 0 < f)
    (hM : 0 < M) (hm : (Q:ℝ)^k * exp (k*e) ≤ M)
    (hs : -a*k ≤ log ((f:ℝ)*Q^k/M)) :
    ⌊exp (k*(e-a))⌋₊ ≤ f := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have he := (le_div_iff₀ hM).mp ((Real.le_log_iff_exp_le (by positivity)).mp hs)
  have hu : exp (k*(e-a)) ≤ (f:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hq k)
    calc
      _ = exp (-a*k) * ((Q:ℝ)^k * exp (k*e)) := by
        rw [show k*(e-a) = -a*k + k*e by ring, Real.exp_add]
        ring
      _ ≤ exp (-a*k) * M := mul_le_mul_of_nonneg_left hm (exp_pos _).le
      _ ≤ _ := he
  exact_mod_cast (Nat.floor_le (exp_pos _).le).trans hu

lemma first_count {Q L n f : ℕ} {δ : ℝ} (hQ : 0 < Q) (hL : 0 < L)
    (hf : 0 < f) (hs : -2*δ*n ≤ log ((f:ℝ)*Q^n/(L:ℝ)^n)) :
    rawCount (log ((L:ℝ)/Q)) δ n ≤ f := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold rawCount
  refine leaf_count hQ hf (pow_pos hl n) ?_ ?_
  · rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow,
      mul_div_cancel₀ _ (pow_pos hq n).ne']
  · linarith

lemma second_count {Q n N f : ℕ} {δ ε e M : ℝ} (hQ : 0 < Q) (hf : 0 < f)
    (hM : 0 < M) (hε : ε < 1) (ht : 0 < rawCount e δ n)
    (hm : ((1-ε)*(Q:ℝ)^n*rawCount e δ n)^N ≤ M)
    (hs : -4*ε*N ≤ log ((f:ℝ)*((Q^n:ℕ):ℝ)^N/M)) :
    macroCount e δ ε n N ≤ f := by
  have ht' : 0 < (rawCount e δ n:ℝ) := by exact_mod_cast ht
  unfold macroCount macroRate
  refine leaf_count (Q := Q^n) (Nat.pow_pos hQ) hf hM ?_ ?_
  · rw [Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (mul_pos (sub_pos.mpr hε) ht'),
      ← mul_pow, mul_left_comm, ← mul_assoc]
    exact hm
  · linarith

lemma first_rescue_count {n R : ℕ} {η : ℝ} (hr : (R:ℝ) ≤ η*n) :
    R ≤ ⌈(n:ℝ)*η⌉₊ := by
  have h := Nat.le_ceil ((n:ℝ)*η)
  exact_mod_cast (hr.trans (by simpa only [mul_comm η] using h :
    η*n ≤ (⌈(n:ℝ)*η⌉₊:ℝ)))

lemma second_rescue_count {N R : ℕ} {ε b : ℝ} (hb : b ≤ ε)
    (hr : (R:ℝ) ≤ (4*ε+b)*N/log 2) :
    R ≤ ⌈(5*ε/log 2)*N⌉₊ := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have h : (R:ℝ) ≤ (5*ε/log 2)*N := by
    rw [div_mul_eq_mul_div]
    exact hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hlog.le)
  exact_mod_cast h.trans (Nat.le_ceil _)

end Erdos1110.Price

end PriceBudget

section PriceTree

/-!
# Simultaneous adaptive choices on a finite tree

At each node the next state may depend on the next requested digit.
The same parent is used for all of those choices. The upper bound is
required only for individual valid states at terminal labels.
-/

open Finset Real
open scoped Classical

namespace Erdos1110.Price

variable {S : Type*} {Q n : ℕ} {δ ε η b : ℝ}

def FirstMove (Q : ℕ) (δ : ℝ) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ)
    (j x : ℕ) (s : S) (next : Fin Q → S) : Prop :=
  (∃ r : Fin Q → ℝ, (∑ t, r t) = Q ∧ ∀ t : Fin Q,
    1-δ ≤ r t ∧ r t ≤ 1+δ ∧ R (j+1) (next t) = R j s ∧
      F (j+1) (child j x t) (next t) = F j x s + log (r t)) ∨
  (∀ t : Fin Q, R (j+1) (next t) = R j s + 1 ∧
    F j x s + δ/(2*Q) ≤ F (j+1) (child j x t) (next t))

def SecondMove (Q : ℕ) (ε : ℝ) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ)
    (j x : ℕ) (s : S) (next : Fin Q → S) : Prop :=
  (∀ t : Fin Q, R (j+1) (next t) = R j s ∧
    F j x s - 4*ε ≤ F (j+1) (child j x t) (next t)) ∨
  (∀ t : Fin Q, R (j+1) (next t) = R j s + 1 ∧
    F j x s + log 2 ≤ F (j+1) (child j x t) (next t))

lemma choose_tree (hQ : 0 < Q) (V : ℕ → ℕ → S → Prop)
    (move : ℕ → ℕ → S → (Fin Q → S) → Prop) (s0 : S) (hv : V 0 0 s0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ s, V j x s →
      ∃ next : Fin Q → S, (∀ t, V (j+1) (child j x t) (next t)) ∧ move j x s next) :
    ∃ T : ℕ → ℕ → S, T 0 0 = s0 ∧ (∀ j ≤ n, ∀ x < Q^j, V j x (T j x)) ∧
      ∀ j < n, ∀ x < Q^j, move j x (T j x) (fun t => T (j+1) (child j x t)) := by
  have pick (j x : ℕ) (s : S) :
      ∃ f : Fin Q → S, j < n → x < Q^j → V j x s →
        (∀ t, V (j+1) (child j x t) (f t)) ∧ move j x s f := by
    by_cases h : j < n ∧ x < Q^j ∧ V j x s
    · obtain ⟨f,hf⟩ := step j h.1 x h.2.1 s h.2.2
      exact ⟨f, fun _ _ _ => hf⟩
    · exact ⟨fun _ => s0, fun hj hx hs => (h ⟨hj,hx,hs⟩).elim⟩
  let f (j x : ℕ) (s : S) := (pick j x s).choose
  have hf (j x : ℕ) (s : S) := (pick j x s).choose_spec
  let T : ℕ → ℕ → S := Nat.rec (motive := fun _ => ℕ → S) (fun _ => s0) (fun j prev y =>
    f j (y%Q^j) (prev (y%Q^j)) ⟨y/Q^j % Q, Nat.mod_lt _ hQ⟩)
  have he (j x : ℕ) (hx : x < Q^j) (t : Fin Q) :
      T (j+1) (child j x t) = f j x (T j x) t := by
    let y := child j x t
    have hm : y % Q^j = x := by
      unfold y child
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hd : y/Q^j % Q = t.val := by
      unfold y child
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hQ), Nat.div_eq_of_lt hx, zero_add,
        Nat.mod_eq_of_lt t.isLt]
    change f j (y%Q^j) (T j (y%Q^j)) ⟨y/Q^j % Q, Nat.mod_lt _ hQ⟩ = _
    rw [hm, show (⟨y/Q^j % Q, Nat.mod_lt _ hQ⟩ : Fin Q) = t from Fin.ext hd]
  have ht : ∀ j ≤ n, ∀ x < Q^j, V j x (T j x) := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [pow_zero] at hx
      rw [show x = 0 by omega]
      exact hv
    | succ j ih =>
      intro hj y hy
      have hdiv : y / Q^j < Q := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hQ)).mpr
        (by rwa [pow_succ'] at hy)
      let t : Fin Q := ⟨y/Q^j, hdiv⟩
      have hx : y % Q^j < Q^j := Nat.mod_lt y (Nat.pow_pos hQ)
      have h : V (j+1) (child j (y%Q^j) t) (f j (y%Q^j) (T j (y%Q^j)) t) :=
        (hf j (y%Q^j) _ hj hx (ih (by omega) _ hx)).1 t
      rw [← he j (y%Q^j) hx t] at h
      have eq : child j (y%Q^j) t = y := by
        change y % Q^j + y / Q^j * Q^j = y
        rw [mul_comm, Nat.mod_add_div]
      rwa [eq] at h
  refine ⟨T, rfl, ht, ?_⟩
  intro j hj x hx
  rw [show (fun t : Fin Q => T (j+1) (child j x t)) = f j x (T j x) from funext (he j x hx)]
  exact (hf j x _ hj hx (ht j hj.le x hx)).2

theorem select_first (hQ : 0 < Q) (hn : 0 < n) (hδ : 0 < δ) (hδu : δ ≤ 1/2)
    (hη : 0 < η) (hb : b ≤ δ^2)
    (V : ℕ → ℕ → S → Prop) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ) (s0 : S)
    (hv : V 0 0 s0) (ha : F 0 0 s0 = 0) (hr : R 0 s0 = 0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ s, V j x s →
      ∃ next : Fin Q → S, (∀ t, V (j+1) (child j x t) (next t)) ∧
        FirstMove Q δ F R j x s next)
    (cap : ∀ x < Q^n, ∀ s, V n x s → F n x s ≤ n*b) :
    ∃ G : Finset ℕ, G ⊆ range (Q^n) ∧ (1-6*Q*δ/η)*(Q:ℝ)^n ≤ G.card ∧
      ∀ x ∈ G, ∃ s, V n x s ∧ -2*δ*n ≤ F n x s ∧ R n s ≤ ⌈(n:ℝ)*η⌉₊ := by
  obtain ⟨T,he,ht,hm⟩ := choose_tree hQ V (FirstMove Q δ F R) s0 hv step
  let A (j x : ℕ) := F j x (T j x)
  let B (j x : ℕ) := R j (T j x)
  have cmp (x : ℕ) (hx : x < Q^n) := cap x hx (T n x) (ht n le_rfl x hx)
  obtain ⟨low,size⟩ := first_pass (A := A) (R := B) hQ hn hδ hδu hη hb
    (by simp [A,he,ha]) (by simp [B,he,hr]) hm cmp
  refine ⟨goodLabels Q n η B, filter_subset _ _, size, ?_⟩
  intro x hx
  have h := mem_range.mp (mem_filter.mp hx).1
  exact ⟨T n x, ht n le_rfl x h, low x h, first_rescue_count (mem_filter.mp hx).2⟩

theorem select_second (hQ : 0 < Q) (hε : 0 ≤ ε) (hb : b ≤ ε)
    (V : ℕ → ℕ → S → Prop) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ) (s0 : S)
    (hv : V 0 0 s0) (ha : F 0 0 s0 = 0) (hr : R 0 s0 = 0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ s, V j x s →
      ∃ next : Fin Q → S, (∀ t, V (j+1) (child j x t) (next t)) ∧
        SecondMove Q ε F R j x s next)
    (cap : ∀ x < Q^n, ∀ s, V n x s → F n x s ≤ n*b) :
    ∀ x < Q^n, ∃ s, V n x s ∧ -4*ε*n ≤ F n x s ∧ R n s ≤ ⌈(5*ε/log 2)*n⌉₊ := by
  obtain ⟨T,he,ht,hm⟩ := choose_tree hQ V (SecondMove Q ε F R) s0 hv step
  let A (j x : ℕ) := F j x (T j x)
  let B (j x : ℕ) := R j (T j x)
  have cmp (x : ℕ) (hx : x < Q^n) := cap x hx (T n x) (ht n le_rfl x hx)
  intro x hx
  obtain ⟨low,limit⟩ := second_pass (A := A) (R := B) hQ hε
    (by simp [A,he,ha]) (by simp [B,he,hr]) hm cmp x hx
  exact ⟨T n x, ht n le_rfl x hx, low, second_rescue_count hb limit⟩

end Erdos1110.Price

end PriceTree

section PriceHeight

/-! The two-pass numerical budget in the natural heights and widths used
for physical antichain alphabets. The second padding may depend on the
entire first construction. -/

open Real Filter
namespace Erdos1110.Price

noncomputable def firstHeight (h0 hR r1 : ℕ) (η : ℝ) (n : ℕ) : ℕ :=
  n*h0 + ⌈(n:ℝ)*η⌉₊*(hR-h0) + r1

noncomputable def secondHeight (h0 hR r1 r2 : ℕ) (η ε : ℝ) (n N : ℕ) : ℕ :=
  N*firstHeight h0 hR r1 η n + ⌈(5*ε/log 2)*N⌉₊*n*(hR-h0) + r2

noncomputable def physicalDrift (p q h w : ℕ) : ℝ :=
  log ((p^h:ℕ):ℝ) - log ((q^w:ℕ):ℝ)

variable {p q w h0 hR L : ℕ}

lemma drift_eq (p q h w : ℕ) : physicalDrift p q h w = h*log p - w*log q := by
  simp only [physicalDrift, Nat.cast_pow, Real.log_pow]

lemma first_drift (p q w : ℕ) (hh : h0 ≤ hR) (r1 : ℕ) (η : ℝ) (n : ℕ) :
    physicalDrift p q (firstHeight h0 hR r1 η n) (w*n) =
      paddedDrift (physicalDrift p q h0 w)
        (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) (log ((p^r1:ℕ):ℝ)) η n := by
  simp only [drift_eq, firstHeight, paddedDrift, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh,
    Nat.cast_pow, Real.log_pow]
  ring

lemma second_drift (p q w : ℕ) (hh : h0 ≤ hR) (r1 r2 : ℕ) (η ε : ℝ) (n N : ℕ) :
    physicalDrift p q (secondHeight h0 hR r1 r2 η ε n N) (w*n*N) =
      upperDrift (physicalDrift p q h0 w)
        (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) (log ((p^r1:ℕ):ℝ))
        (log ((p^r2:ℕ):ℝ)) η ε n N := by
  unfold upperDrift
  rw [← first_drift p q w hh]
  simp only [drift_eq, secondHeight, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh,
    Nat.cast_pow, Real.log_pow]
  ring

lemma firstHeight_strict (hp : 1 < p) (hpow : q^w < p^h0)
    (hR r1 : ℕ) (η : ℝ) {n : ℕ} (hn : 0 < n) :
    q^(w*n) < p^(firstHeight h0 hR r1 η n) := by
  rw [pow_mul]
  refine (pow_lt_pow_left₀ hpow (Nat.zero_le _) hn.ne').trans_le ?_
  rw [← pow_mul, mul_comm h0]
  apply Nat.pow_le_pow_right hp.le
  unfold firstHeight
  omega

lemma secondHeight_strict (hp : 1 < p) (hpow : q^w < p^h0)
    (hR r1 r2 : ℕ) (η ε : ℝ) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    q^(w*n*N) < p^(secondHeight h0 hR r1 r2 η ε n N) := by
  rw [pow_mul _ (w*n)]
  refine (pow_lt_pow_left₀ (firstHeight_strict hp hpow hR r1 η hn)
    (Nat.zero_le _) hN.ne').trans_le ?_
  rw [← pow_mul, mul_comm (firstHeight _ _ _ _ _)]
  apply Nat.pow_le_pow_right hp.le
  unfold secondHeight
  omega

lemma firstHeight_lt (hp : 1 < p) (hh : h0 ≤ hR) {r1 n : ℕ} {η : ℝ}
    (h : ⌈(n:ℝ)*η⌉₊ * (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) +
        log ((p^r1:ℕ):ℝ) < n*(log ((p^hR:ℕ):ℝ)-log ((p^h0:ℕ):ℝ))) :
    firstHeight h0 hR r1 η n < n*hR := by
  have hl : 0 < log p := Real.log_pos (by exact_mod_cast hp)
  suffices h' : (firstHeight h0 hR r1 η n:ℝ) < ((n*hR:ℕ):ℝ) by exact_mod_cast h'
  apply lt_of_mul_lt_mul_right _ hl.le
  simp only [Nat.cast_pow, Real.log_pow] at h
  simp only [firstHeight, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hh]
  linarith

theorem height_budget (hp : 1 < p) (hq : 0 < q) (hpow : q^w < p^h0) (hh : h0 < hR)
    {c : ℝ} (hc : 0 < c)
    (he : c * (log ((p^h0:ℕ):ℝ) - log ((q^w:ℕ):ℝ)) < log ((L:ℝ)/((q^w:ℕ):ℝ)))
    (r1 : ℕ) (B : ℝ) :
    let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
    ∃ δ η ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧ η ≤ 1/4 ∧
      0 < ε ∧ ε ≤ 1/4 ∧ ε = 6*((q^w:ℕ):ℝ)*δ/η ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 ≤ rawCount e δ n ∧
        firstHeight h0 hR r1 η n < n*hR ∧ 0 < macroRate e δ ε n ∧
        ∀ r2 : ℕ, ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < macroCount e δ ε n N ∧
          B < physicalDrift p q (secondHeight h0 hR r1 r2 η ε n N) (w*n*N) ∧
          c * physicalDrift p q (secondHeight h0 hR r1 r2 η ε n N) (w*n*N) + B <
            log (macroCount e δ ε n N : ℝ) := by
  have hQ : 0 < q^w := Nat.pow_pos hq
  have hl : 0 < log p := Real.log_pos (by exact_mod_cast hp)
  have hu : 0 < physicalDrift p q h0 w :=
    sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hQ) (by exact_mod_cast hpow))
  have hd : 0 < log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ) := by
    simp only [Nat.cast_pow, Real.log_pow, ← sub_mul]
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hh)) hl
  have hj (r : ℕ) : 0 ≤ log ((p^r:ℕ):ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg _) hl.le
  obtain ⟨δ,η,ε,hδ,hδu,hη,hηu,hε,hεu,heq,hfirst⟩ :=
    price_budget hQ hu hc hd (hj r1) he B
  refine ⟨δ,η,ε,hδ,hδu,hη,hηu,hε,hεu,heq,?_⟩
  filter_upwards [hfirst] with n hn
  obtain ⟨hn, ht, hgt, hf, hsecond⟩ := hn
  refine ⟨hn, ht, firstHeight_lt hp hh.le hgt, hf, ?_⟩
  intro r2
  filter_upwards [hsecond (log ((p^r2:ℕ):ℝ))] with N hN
  obtain ⟨hN, hk, hB, hs⟩ := hN
  rw [second_drift p q w hh.le]
  refine ⟨hN, hk, hB.trans_le ?_, hs⟩
  have firstExtra : 0 ≤ (⌈(n:ℝ)*η⌉₊:ℝ) *
      (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) + log ((p^r1:ℕ):ℝ) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) (hj _)
  have secondExtra : 0 ≤ (⌈(5*ε/log 2)*N⌉₊:ℝ)*n *
      (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) + log ((p^r2:ℕ):ℝ) :=
    add_nonneg (mul_nonneg (by positivity) hd.le) (hj _)
  unfold upperDrift paddedDrift
  linarith [mul_nonneg (Nat.cast_nonneg N) firstExtra]

end Erdos1110.Price

end PriceHeight

section PricePad

/-! Natural arithmetic of height padding. The first operation translates
the whole word upwards to the common height H. The second enlarges
the rectangle by J columns without moving the word. -/

open Finset Real
namespace Erdos1110.Price

variable {p Q n N h0 hR r r1 r2 k h H J C : ℕ} {η ε : ℝ}

lemma cap_columns (hp : 1 < p) (hr : 0 < r) (C : ℕ) :
    ∃ J : ℕ, r ∣ J ∧ C < p^J :=
  ⟨r*C, dvd_mul_right _ _, (Nat.lt_pow_self hp).trans_le
    (Nat.pow_le_pow_right hp.le (Nat.le_mul_of_pos_left C hr))⟩

lemma padded_word_lt {P D : ℕ → ℕ} (hp : 1 < p)
    (hP : ∀ i < n, Q < P i) (hd : ∀ i < n, D i ≤ C)
    (he : (∏ i ∈ range n, P i) = p^h) (hh : h ≤ H) (hC : C < p^J) :
    p^(H-h) * wordValue Q P D n < p^(H+J) := by
  have hi : ∀ i < n, D i + Q*C ≤ P i*C := by
    intro i hi
    calc
      _ ≤ C + Q*C := Nat.add_le_add_right (hd i hi) _
      _ = (Q+1)*C := by rw [Nat.succ_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right C (hP i hi)
  have hbound := wordValue_bound hi
  rw [he] at hbound
  calc
    _ ≤ p^(H-h)*(p^h*C) :=
      Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hbound)
    _ = p^H*C := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hh]
    _ < p^H*p^J := Nat.mul_lt_mul_of_pos_left hC (Nat.pow_pos (Nat.zero_lt_of_lt hp))
    _ = _ := (pow_add _ _ _).symm

lemma active_sum (hh : h0 ≤ hR) (n : ℕ) (res : ℕ → Prop) [DecidablePred res] :
    (∑ i ∈ range n, if res i then hR else h0) =
      n*h0 + ((range n).filter res).card * (hR-h0) := by
  calc
    _ = ∑ i ∈ range n, (h0 + if res i then hR-h0 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
        smul_eq_mul, smul_eq_mul]

lemma rescue_ceil_le (hη : η ≤ 1) (n : ℕ) : ⌈(n:ℝ)*η⌉₊ ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hη)

lemma first_pad (hr : r ∣ hR-h0) (hk : k ≤ ⌈(n:ℝ)*η⌉₊) (r1 : ℕ) :
    n*h0+k*(hR-h0) ≤ firstHeight h0 hR r1 η n-r1 ∧
    r ∣ (firstHeight h0 hR r1 η n-r1)-(n*h0+k*(hR-h0)) := by
  rw [firstHeight, Nat.add_sub_cancel, Nat.add_sub_add_left]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _,
    Nat.dvd_sub (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hr _)⟩

lemma macro_gap (hh : h0 ≤ hR) (r1 : ℕ) (η : ℝ) (n : ℕ) :
    n*hR-firstHeight h0 hR r1 η n = (n-⌈(n:ℝ)*η⌉₊)*(hR-h0)-r1 := by
  have he : n*hR = n*h0+n*(hR-h0) := by
    rw [← mul_add, Nat.add_sub_of_le hh]
  rw [firstHeight, he, Nat.sub_add_eq, Nat.add_sub_add_left, Nat.sub_mul]

lemma macro_gap_dvd (hh : h0 ≤ hR) (hr : r ∣ hR-h0) (hr1 : r ∣ r1) (η : ℝ) (n : ℕ) :
    r ∣ n*hR-firstHeight h0 hR r1 η n := by
  rw [macro_gap hh]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hr _) hr1

lemma second_pad (hh : h0 ≤ hR) (hr : r ∣ hR-h0) (hr1 : r ∣ r1)
    (hk : k ≤ ⌈(5*ε/log 2)*N⌉₊) (r2 : ℕ) (η : ℝ) (n : ℕ) :
    let h1 := firstHeight h0 hR r1 η n
    let h2 := secondHeight h0 hR r1 r2 η ε n N
    N*h1 + k*(n*hR-h1) ≤ h2-r2 ∧
      r ∣ (h2-r2)-(N*h1 + k*(n*hR-h1)) := by
  dsimp only
  rw [secondHeight, Nat.add_sub_cancel, Nat.add_sub_add_left]
  have bound : n*hR - firstHeight h0 hR r1 η n ≤ n*(hR-h0) := by
    rw [macro_gap hh]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le n _))
  constructor
  · rw [mul_assoc ⌈(5*ε/log 2)*N⌉₊]
    exact Nat.add_le_add_left (Nat.mul_le_mul hk bound) _
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right hr _)
      (dvd_mul_of_dvd_right (macro_gap_dvd hh hr hr1 η n) _)

lemma period_power {A d : ℕ} (h : p^r ≡ 1 [MOD A]) (hd : r ∣ d) :
    p^d ≡ 1 [MOD A] := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using h.pow k

end Erdos1110.Price

end PricePad

section MenuSeeds

/-! Constant-width seed menus for both orientations of each hard pair.
The finite calculations use the kernel's ordinary decision procedure. -/

namespace Erdos1110

/-- A terminal pair lies in one residue and differs by exactly the period. -/
def TerminalPair (p q A t : ℕ) : Prop :=
  ∃ v : ℕ, v ≡ 1 [MOD A] ∧ BoxRep p q 10 (2*t) v ∧
    BoxRep p q 10 (2*t) (v + A * q ^ (2*t))

/-- Width t fills the basic residue classes. Iterating this width needs
no further power tests. -/
structure MenuSeed (p q A a t r : ℕ) : Prop where
  hp : 1 < p
  hq : 1 < q
  hc : Nat.Coprime p q
  hA : 1 < A
  ha : a ≤ A
  hqA : q ∣ A^2
  ht : 0 < t
  hr : 0 < r
  hB : A ∣ q^t
  hpa : p * a ≡ 1 [MOD A]
  period : p^r ≡ 1 [MOD A * q^t]
  cover : ∀ j : Fin (q^t), ∃ g : Fin r, p^g.val ≡ 1 + A * j.val [MOD A * q^t]
  pair : TerminalPair p q A t

variable {p q A a t r g i j w : ℕ}

private theorem pair_term (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hi : i < g) (hg : g < 10) (hj : 0 < j) (hw : j < w) :
    BoxRep p q 10 w (p ^ g + q ^ j * p ^ i) := by
  have x : BoxRep p q 1 j 1 := (BoxRep.one p q).mono le_rfl hj
  have y : BoxRep p q g 1 (p ^ i) := by
    simpa using (BoxRep.single (p := p) (q := q) hi Nat.zero_lt_one)
  simpa only [mul_one] using (x.join y hp hq hc).mono (h' := 10) (w' := w)
    (by omega) (by omega)

theorem seed92 : MenuSeed 9 2 8 1 3 8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨225, by decide, ?_, ?_⟩
  · exact pair_term (g := 2) (i := 1) (j := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term (g := 3) (i := 0) (j := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem seed29 : MenuSeed 2 9 3 2 1 18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨13, by decide, ?_, ?_⟩
  · exact pair_term (g := 2) (i := 0) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact BoxRep.single (i := 8) (j := 0) (by decide) (by decide)

theorem seed53 : MenuSeed 5 3 3 2 1 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨1, by decide, ?_, ?_⟩
  · exact (BoxRep.one 5 3).mono (by decide) (by decide)
  · exact pair_term (g := 2) (i := 0) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem seed35 : MenuSeed 3 5 5 2 1 20 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨1, by decide, ?_, ?_⟩
  · exact (BoxRep.one 3 5).mono (by decide) (by decide)
  · exact pair_term (g := 4) (i := 2) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos1110

end MenuSeeds

section MenuDefs

/-! Finite multiplicity along a physical residue class. -/

namespace Erdos1110.Menu

/-- Equal counts at every extension of one fixed class. -/
def Balanced (A Q K c : ℕ) (D : Finset ℕ) : Prop :=
  (∀ d ∈ D, d ≡ c [MOD A]) ∧
  ∀ z : ℕ, z ≡ c [MOD A] → (D.filter (fun d => d ≡ z [MOD A * Q])).card = K

/-- The terminal patch gives an exact pair in the same class. -/
def ExactPair (A Q : ℕ) (D : Finset ℕ) : Prop :=
  ∃ d ∈ D, d + A * Q ∈ D

end Erdos1110.Menu

end MenuDefs

section MenuNormalize

/-! Nonnegative normalised digits. Replacing a by a−A changes the usual
normalised digit by P−Q. The shifts telescope on every variable profile. -/

namespace Erdos1110.Menu

open Finset

variable {A a p q t r P Q R x y d c k h w : ℕ} {D E : Finset ℕ}

def shift (A a P Q : ℕ) : ℕ := (P-Q) * (A-a)

def normDigit (A a P Q d : ℕ) : ℕ := (d + shift A a P Q) / A

def normalize (A a P Q : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.image (normDigit A a P Q)

/-- The physical congruence is equivalent to integrality of the normalised digit. -/
theorem shift_mod (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q) :
    P * a + shift A a P Q ≡ 0 [MOD A] := by
  have he : P * a + shift A a P Q = Q * a + (P-Q) * A := by
    unfold shift
    have hr := congrArg (· * a) (Nat.sub_add_cancel hP)
    have hs := congrArg ((P-Q) * ·) (Nat.sub_add_cancel ha)
    rw [add_mul] at hr
    rw [mul_add] at hs
    omega
  rw [he]
  exact (dvd_add (hQ.trans (dvd_mul_right Q a)) (dvd_mul_left A (P-Q))).modEq_zero_nat

theorem shift_integral (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hd : d ≡ P * a [MOD A]) : A ∣ d + shift A a P Q :=
  Nat.modEq_zero_iff_dvd.mp ((hd.add_right _).trans (shift_mod ha hP hQ))

theorem normDigit_eq (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hd : d ≡ P * a [MOD A]) :
    A * normDigit A a P Q d = d + shift A a P Q :=
  Nat.mul_div_cancel' (shift_integral ha hP hQ hd)

theorem normDigit_injOn (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) :
    Set.InjOn (normDigit A a P Q) (D : Set ℕ) := by
  intro x hx y hy he
  have hh := congrArg (A * ·) he
  rw [normDigit_eq ha hP hQ (hc x hx), normDigit_eq ha hP hQ (hc y hy)] at hh
  exact Nat.add_right_cancel hh

theorem normalize_card (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) :
    (normalize A a P Q D).card = D.card :=
  card_image_of_injOn (normDigit_injOn ha hP hQ hc)

theorem normalize_inj (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A])
    (hi : Set.InjOn (fun x => x % P) (D : Set ℕ)) :
    Set.InjOn (fun x => x % P) (normalize A a P Q D : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
  have h := Nat.ModEq.mul_left A (n := P) he
  rw [normDigit_eq ha hP hQ (hc _ hx'), normDigit_eq ha hP hQ (hc _ hy')] at h
  exact congrArg (normDigit A a P Q) (hi hx' hy' (Nat.ModEq.add_right_cancel' _ h))

theorem normalize_pair (ha : a ≤ A) (hA : 0 < A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) (hh : ExactPair A Q D) :
    ExactPair 1 Q (normalize A a P Q D) := by
  obtain ⟨d, hd, hd'⟩ := hh
  refine ⟨normDigit A a P Q d, mem_image_of_mem _ hd, ?_⟩
  refine mem_image.mpr ⟨d + A * Q, hd', ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hA
  rw [normDigit_eq ha hP hQ (hc _ hd'), one_mul, mul_add, normDigit_eq ha hP hQ (hc _ hd)]
  ac_rfl

/-- Translate between the residue labels before and after normalising.
The prescribed shift need only be solved once per target. -/
theorem normal_residue (ha : a ≤ A) (hA : 0 < A) (hP : Q ≤ P)
    (hQ : A ∣ Q) (hq : 0 < Q) (z : ℕ) :
    ∃ x : ℕ, x ≡ P * a [MOD A] ∧ ∀ d, d ≡ P * a [MOD A] →
      (normDigit A a P Q d ≡ z [MOD Q] ↔ d ≡ x [MOD A * Q]) := by
  let b := shift A a P Q
  let x := A * z + (A * Q * b - b)
  have hle : b ≤ A * Q * b := Nat.le_mul_of_pos_left b (Nat.mul_pos hA hq)
  have hx : x + b ≡ A*z [MOD A*Q] := by
    unfold x
    rw [add_assoc, Nat.sub_add_cancel hle]
    simpa only [add_zero] using ((dvd_mul_right (A*Q) b).modEq_zero_nat.add_left (A*z))

  refine ⟨x, Nat.ModEq.add_right_cancel' b (((hx.of_mul_right Q).trans
    (dvd_mul_right A z).modEq_zero_nat).trans (shift_mod ha hP hQ).symm), ?_⟩
  intro d hd
  constructor
  · intro h
    have h' := h.mul_left' A
    rw [normDigit_eq ha hP hQ hd] at h'
    exact Nat.ModEq.add_right_cancel' b (h'.trans hx.symm)
  · intro h
    apply Nat.ModEq.mul_left_cancel' hA.ne'
    rw [normDigit_eq ha hP hQ hd]
    exact (h.add_right b).trans hx

theorem Balanced.normalize (hb : Balanced A Q k (P*a) D)
    (ha : a ≤ A) (hA : 0 < A) (hP : Q ≤ P) (hQ : A ∣ Q) (hq : 0 < Q) :
    Balanced 1 Q k 0 (Menu.normalize A a P Q D) := by
  refine ⟨fun _ _ => Nat.modEq_one, ?_⟩
  intro z _
  obtain ⟨x, hx, hl⟩ := normal_residue ha hA hP hQ hq z
  rw [one_mul, Menu.normalize, filter_image]
  have he := filter_congr (s := D) (fun d hd => hl d (hb.1 d hd))
  rw [he, card_image_of_injOn, hb.2 x hx]
  exact (normDigit_injOn ha hP hQ hb.1).mono (filter_subset _ _)

end Erdos1110.Menu

end MenuNormalize

section MenuSupply

/-! Finite menus with a fixed supply of distinct digits over each row label.
All heights are fixed before the label is requested. -/

namespace Erdos1110
namespace Menu

open Finset

variable {p q A a t r h w j u k l c d x y P Q R : ℕ}

variable {D E : Finset ℕ}

/-- A uniform lower bound on the number of choices over each row label. -/
def Supply (A Q k c : ℕ) (D : Finset ℕ) : Prop :=
  ∀ x : ℕ, x ≡ c [MOD A] → ∃ f : Fin k → ℕ, Function.Injective f ∧
    ∀ i, f i ∈ D ∧ f i ≡ x [MOD A * Q]

/-- The lower label of the first digit is determined even though the last
digit is known only modulo the fixed class modulus. -/
theorem prefix_low (hA : 0 < A) (hQ : 0 < Q) (hc : Nat.Coprime (A * Q) P)
    (hx : x ≡ P * c + Q * d [MOD A]) :
    ∃ z : ℕ, z ≡ c [MOD A] ∧ P * z + Q * d ≡ x [MOD A * Q] := by
  obtain ⟨z, hz⟩ := solve (Nat.mul_pos hA hQ) hc (Q * d) x
  refine ⟨z, Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_left (dvd_mul_right A Q))
    (Nat.ModEq.add_right_cancel' _ ((hz.of_mul_right Q).trans hx)), hz⟩

/-- The higher label is determined separately for every choice in the list. -/
theorem suffix_high (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hz : P * y + Q * d ≡ x [MOD A * Q]) :
    ∃ v : ℕ, v ≡ d [MOD A] ∧ ∀ z, z ≡ v [MOD A * R] →
      P * y + Q * z ≡ x [MOD A * (Q * R)] := by
  obtain ⟨i, hi⟩ := extend (Nat.mul_pos hA hQ) hR hz
  refine ⟨d + A * i.val, ?_, ?_⟩
  · simpa only [add_zero] using ((dvd_mul_right A i.val).modEq_zero_nat.add_left d)
  intro z hd
  have he := (hd.mul_left' Q).add_left (P * y)
  rw [show Q * (A * R) = A * (Q * R) by ring,
      show P * y + Q * (d + A * i.val) = P * y + Q * d + A * Q * i.val by ring] at he
  exact he.trans (by simpa only [Nat.mul_assoc] using hi)

theorem Supply.join (hn : Supply A Q k c D) (hm : Supply A R l d E)
    (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hp : 0 < P) (hc : Nat.Coprime (A * Q) P)
    (hinj : Set.InjOn (fun x => x % P) (E : Set ℕ)) :
    Supply A (Q*R) (k*l) (P*c+Q*d) (joinMenu P Q D E) := by
  intro x hx
  obtain ⟨z, hz, ha⟩ := prefix_low hA hQ hc hx
  obtain ⟨f, hf, hf'⟩ := hn z hz
  have lifts (i : Fin k) : ∃ g : Fin l → ℕ, Function.Injective g ∧
      ∀ b, g b ∈ E ∧ P * f i + Q * g b ≡ x [MOD A * (Q * R)] := by
    have hi := ((((hf' i).2.mul_left P).add_right (Q * d)).trans ha)
    obtain ⟨v, hv, hz'⟩ := suffix_high hA hQ hR hi
    obtain ⟨g, hg, hg'⟩ := hm v hv
    exact ⟨g, hg, fun b => ⟨(hg' b).1, hz' _ (hg' b).2⟩⟩

  choose g hg hrel using lifts
  let J : Fin k × Fin l → ℕ := fun z => P * f z.1 + Q * g z.1 z.2
  have inj : Function.Injective J := by
    rintro ⟨i,b⟩ ⟨i',b'⟩ he
    change P * f i + Q * g i b = P * f i' + Q * g i' b' at he
    have he' : P * f i + Q * g i b ≡ P * f i' + Q * g i' b' [MOD 1 * P] :=
      congrArg (· % (1 * P)) he
    have hlast := hinj (hrel i b).1 (hrel i' b').1
      (peel_last (hc.of_dvd_left (dvd_mul_left Q A)).symm he')
    rw [hlast] at he
    have hi := hf (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he))
    subst i'
    have hb := hg i hlast
    subst b'
    rfl
  refine ⟨J ∘ finProdFinEquiv.symm, inj.comp finProdFinEquiv.symm.injective, ?_⟩
  intro i
  let z : Fin k × Fin l := finProdFinEquiv.symm i
  exact ⟨mem_joinMenu.mpr ⟨_, (hf' z.1).1, _, (hrel z.1 z.2).1, rfl⟩, (hrel z.1 z.2).2⟩

theorem Supply.relabel (hn : Supply A Q k c D) (hd : d ≡ c [MOD A]) :
    Supply A Q k d D :=
  fun x hx => hn x (hx.trans hd)

/-- A complete list can be iterated. The output class obeys the same
recurrence as the arithmetic numerators. -/
theorem Supply.group (hn : Supply A Q k c D)
    (hA : 0 < A) (hQ : 0 < Q) (hp : 0 < P)
    (hc : Nat.Coprime (A * Q) P) (hd : A ∣ Q)
    (hinj : Set.InjOn (fun x => x % P) (D : Set ℕ))
    (n : ℕ) (hnn : 0 < n) :
    Supply A (Q^n) (k^n) (P^(n-1)*c) (groupMenu P Q D n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      have he : groupMenu P Q D 1 = D := by
        ext x
        simp [groupMenu, mem_joinMenu]
      simpa only [he, Nat.zero_add, pow_one, Nat.sub_self, pow_zero, one_mul] using hn
    have ha := hc.of_dvd_left (dvd_mul_right A Q)
    have hb := hc.of_dvd_left (dvd_mul_left Q A)
    have hi := (ih (by omega)).join hn hA (Nat.pow_pos hQ) hQ hp
      (ha.mul_left (hb.pow_left n)) hinj
    rw [groupMenu, pow_succ Q n, pow_succ k n]
    apply hi.relabel
    have hz := ((hd.trans (dvd_pow_self Q hn0)).trans (dvd_mul_right (Q^n) c)).zero_modEq_nat
    have he : P ^ (n + 1 - 1) * c = P * (P ^ (n - 1) * c) := by
      rw [← mul_assoc, ← pow_succ', show n + 1 - 1 = n - 1 + 1 by omega]
    rw [he]
    simpa only [add_zero] using hz.add_left (P * (P ^ (n - 1) * c))

open scoped Classical in
noncomputable def board (p q h w : ℕ) : Finset ℕ :=
  (range (p^h)).filter (BoxRep p q h w)

@[simp] theorem mem_board : x ∈ board p q h w ↔ x < p^h ∧ BoxRep p q h w x := by
  simp [board]

theorem board_inj : Set.InjOn (fun d => d % p^h) (board p q h w : Set ℕ) := by
  intro x hx y hy he
  exact Nat.ModEq.eq_of_lt_of_lt he (mem_board.mp hx).1 (mem_board.mp hy).1

end Menu

namespace MenuSeed
open Menu

variable {p q A a t r k h w : ℕ}

theorem coprime (s : MenuSeed p q A a t r) : Nat.Coprime A p :=
  (s.hc.symm.pow_left t).of_dvd_left s.hB

theorem powers (s : MenuSeed p q A a t r) (hk : r*k ≤ h) :
    Supply A (q^t) k 1 (board p q h t) := by
  intro x hx
  obtain ⟨j, hj⟩ := Menu.extend (Nat.zero_lt_of_lt s.hA)
    (Nat.pow_pos (Nat.zero_lt_of_lt s.hq)) hx.symm
  obtain ⟨g, hg⟩ := s.cover j
  let f (i : Fin k) := g.val + r * i.val
  have f_lt (i : Fin k) : f i < h := by
    have hi := Nat.mul_le_mul_left r i.isLt
    rw [Nat.mul_succ] at hi
    dsimp [f]
    omega
  refine ⟨fun i => p ^ f i, ?_, ?_⟩
  · intro i j he
    have hh : f i = f j := (Nat.pow_right_injective s.hp) he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left s.hr (Nat.add_left_cancel hh))
  intro i
  refine ⟨mem_board.mpr ⟨(Nat.pow_lt_pow_iff_right s.hp).mpr (f_lt i), ?_⟩, ?_⟩
  · simpa only [pow_zero, mul_one] using
      (BoxRep.single (p := p) (q := q) (f_lt i) (show 0 < t from s.ht))
  · change p ^ f i ≡ x [MOD A * q^t]
    rw [show f i = g.val + r * i.val by rfl, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hg.trans hj).mul (s.period.pow i.val)

end MenuSeed
end Erdos1110

end MenuSupply

section MenuBalance

/-! Keep the same number of choices over each physical residue. -/

namespace Erdos1110.Menu
open Finset

variable {A Q R P k l x y c d : ℕ} {D E : Finset ℕ}

theorem label_unique (hA : 0 < A) {i j : Fin Q}
    (h : c + A * i.val ≡ c + A * j.val [MOD A * Q]) : i = j :=
  Fin.ext ((Nat.ModEq.mul_left_cancel' hA.ne'
    (Nat.ModEq.add_left_cancel' c h)).eq_of_lt_of_lt i.isLt j.isLt)

theorem label_cover (A c : ℕ) {Q : ℕ} (i : Fin Q) : c + A * i.val ≡ c [MOD A] := by
  simpa only [add_zero] using (dvd_mul_right A i.val).modEq_zero_nat.add_left c

/-- Evaluate a menu specified by one distinct list at each of the Q labels. -/
theorem enumerate (hA : 0 < A) (hQ : 0 < Q)
    (f : Fin Q → Fin k → ℕ) (hfi : ∀ i, Function.Injective (f i))
    (hf : ∀ i b, f i b ≡ c + A * i.val [MOD A * Q]) :
    let D := (univ : Finset (Fin Q × Fin k)).image (Function.uncurry f)
    Balanced A Q k c D ∧ D.card = Q * k := by
  let F := Function.uncurry f
  let D := (univ : Finset (Fin Q × Fin k)).image F
  have inj : Function.Injective F := by
    rintro ⟨i,b⟩ ⟨j,e⟩ he
    change f i b = f j e at he
    have hi : i = j := label_unique hA ((hf i b).symm.trans (by rw [he]; exact hf j e))
    subst j
    have hb := hfi i he
    subst e
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨⟨i,b⟩, _, rfl⟩ := mem_image.mp hz
    exact ((hf i b).of_mul_right Q).trans (label_cover A c i)

  · intro z hz
    obtain ⟨i, hi⟩ := extend hA hQ hz.symm
    have he : D.filter (fun n => n ≡ z [MOD A * Q]) = univ.image (f i) := by
      ext n
      constructor
      · intro h
        obtain ⟨hn, hz'⟩ := mem_filter.mp h
        obtain ⟨⟨j,b⟩, _, rfl⟩ := mem_image.mp hn
        have hj : j = i :=
          label_unique hA ((hf j b).symm.trans (hz'.trans hi.symm))
        subst j
        exact mem_image.mpr ⟨b, mem_univ b, rfl⟩
      · intro h
        obtain ⟨b, _, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,b), mem_univ _, rfl⟩, (hf i b).trans hi⟩
    change (D.filter (fun n => n ≡ z [MOD A * Q])).card = k
    rw [he, card_image_of_injective _ (hfi i), card_univ, Fintype.card_fin]
  · change D.card = _
    dsimp only [D]
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]

theorem Supply.pick (h : Supply A Q k c D) (hA : 0 < A) (hQ : 0 < Q) :
    ∃ E ⊆ D, Balanced A Q k c E ∧ E.card = Q * k := by
  choose f hf hg using fun i : Fin Q => h _ (label_cover A c i)
  refine ⟨(univ : Finset (Fin Q × Fin k)).image (Function.uncurry f), ?_,
    enumerate hA hQ f hf (fun i b => (hg i b).2)⟩
  exact image_subset_iff.mpr (fun i _ => (hg i.1 i.2).1)

theorem Supply.balanced (h : Supply A Q k c D) (hA : 0 < A) (hQ : 0 < Q)
    (hd : D.card = Q * k) : Balanced A Q k c D := by
  obtain ⟨E, hE, hb, hk⟩ := h.pick hA hQ
  exact (eq_of_subset_of_card_le hE (hd.trans hk.symm).le) ▸ hb

theorem Balanced.supply (h : Balanced A Q k c D) : Supply A Q k c D := by
  intro x hx
  let s := D.filter (fun n => n ≡ x [MOD A * Q])
  have hs : Fintype.card s = k := (Fintype.card_coe s).trans (h.2 x hx)
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hs).symm
  exact ⟨fun i => e i, fun _ _ hi => e.injective (Subtype.ext hi),
    fun i => mem_filter.mp (e i).property⟩

theorem Balanced.card (h : Balanced A Q k c D) (hA : 0 < A) (hQ : 0 < Q) :
    D.card = Q*k := by
  obtain ⟨E, hE, hb, hk⟩ := h.supply.pick hA hQ
  have hD : D ⊆ E := by
    intro x hx
    have hc := h.1 _ hx
    have he := eq_of_subset_of_card_le
      (filter_subset_filter (fun n => n ≡ x [MOD A * Q]) hE)
      ((h.2 x hc).trans (hb.2 x hc).symm).le
    have hf : x ∈ E.filter (fun n => n ≡ x [MOD A * Q]) := by
      rw [he]
      exact mem_filter.mpr ⟨hx, Nat.ModEq.refl x⟩
    exact (mem_filter.mp hf).1
  rw [Subset.antisymm hD hE, hk]

/-- Exact balance survives physical concatenation. -/
theorem Balanced.join (hn : Balanced A Q k c D) (hm : Balanced A R l d E)
    (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hp : 0 < P) (hc : Nat.Coprime (A * Q) P)
    {U : ℕ} (ha : Set.InjOn (fun x => x % U) (D : Set ℕ))
    (hb : Set.InjOn (fun x => x % P) (E : Set ℕ)) :
    Balanced A (Q*R) (k*l) (P*c+Q*d) (joinMenu P Q D E) := by
  apply (hn.supply.join hm.supply hA hQ hR hp hc hb).balanced hA (Nat.mul_pos hQ hR)
  rw [joinMenu_card hp (hc.of_dvd_left (dvd_mul_left Q A)).symm ha hb,
    hn.card hA hQ, hm.card hA hR]
  ring

end Erdos1110.Menu

end MenuBalance

section MenuConstruction

/-! Physical menu construction from a price certificate and the width-t seeds. -/

namespace Erdos1110

namespace Menu

open Finset

variable {p q A a h w t r k c m : ℕ} {D E : Finset ℕ}

/-- All support and label constraints used by the finite selection argument. -/
structure Physical (p q A a h w : ℕ) (D : Finset ℕ) : Prop where
  drift : q^w < p^h
  width : A ∣ q^w
  box : ∀ d ∈ D, BoxRep p q h w d
  peel : Set.InjOn (fun d => d % p^h) (D : Set ℕ)
  label : ∀ d ∈ D, d ≡ p^h*a [MOD A]

theorem Physical.subset (hd : Physical p q A a h w D) (he : E ⊆ D) :
    Physical p q A a h w E :=
  ⟨hd.drift, hd.width, fun d h => hd.box d (he h), hd.peel.mono he,
    fun d h => hd.label d (he h)⟩

theorem Physical.unit (hd : Physical p q A a h w D) (s : MenuSeed p q A a t r)
    (d : ℕ) (hh : d ∈ D) : Nat.Coprime d q := by
  have hc : Nat.Coprime a A := (Nat.coprime_of_mul_modEq_one p
    (show a * p ≡ 1 [MOD A] by rw [mul_comm]; exact s.hpa))
  have hm : Nat.Coprime d A := ((hd.label d hh).gcd_eq).trans
    (((s.coprime.symm.pow_left h).mul_left hc) : Nat.gcd (p^h*a) A = 1)
  exact (hm.pow_right 2).of_dvd_right s.hqA

/-- Prepend a fixed one-term digit, making the required low class automatic. -/
theorem front (s : MenuSeed p q A a t r)
    (drift : q^(w+t) < p^(h+1))
    (hb : ∀ d ∈ D, BoxRep p q h w d)
    (hi : Set.InjOn (fun d => d % p^h) (D : Set ℕ)) :
    ∃ E : Finset ℕ, E.card = D.card ∧ Physical p q A a (h+1) (w+t) E := by
  let E := joinMenu (p^h) (q^t) {1} D
  have hu : Set.InjOn (fun x => x % p^1) (({1} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy _
    simp only [mem_coe, mem_singleton] at hx hy
    exact hx.trans hy.symm
  have ht : ∀ d ∈ ({1} : Finset ℕ), BoxRep p q 1 t d := by
    intro d hd
    rw [mem_singleton.mp hd]
    exact (BoxRep.one p q).mono le_rfl s.ht
  have hp0 : 0 < p ^ h := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  refine ⟨E, ?_, drift, s.hB.trans (pow_dvd_pow q (Nat.le_add_left _ _)), ?_, ?_, ?_⟩
  · simp only [E, joinMenu_card hp0 (s.hc.pow h t) hu hi, card_singleton, one_mul]
  · rw [add_comm h, add_comm w]
    exact joinMenu_box s.hp s.hq s.hc ht hb
  · rw [add_comm h, pow_add]
    exact joinMenu_injOn hp0 (s.hc.pow h t) hu hi
  · intro d hd
    obtain ⟨x, hx, z, _, rfl⟩ := mem_joinMenu.mp hd
    rw [mem_singleton.mp hx, mul_one, pow_succ, mul_assoc]
    have ha := (s.hB.trans (dvd_mul_right (q^t) z)).modEq_zero_nat.add_left (p^h)
    rw [add_zero] at ha
    exact ha.trans (by simpa only [mul_one] using s.hpa.symm.mul_left (p^h))

theorem normal (s : MenuSeed p q A a t r) {b : ℝ} (hs : StrictMenu p q b) :
    ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ t ∣ w ∧ Physical p q A a h w D ∧
      q^w < D.card ∧ b * (Real.log ((p^h : ℕ) : ℝ) - Real.log ((q^w : ℕ) : ℝ)) <
        Real.log (D.card : ℝ) - Real.log ((q^w : ℕ) : ℝ) := by
  obtain ⟨h,w,D,_,hw,ht,hP,hb,hi,hk,hu⟩ := hs.budget s.hp s.hq s.hc s.ht 1 t
  obtain ⟨E, he, hf⟩ := front s hP hb hi
  exact ⟨h+1,w+t,E,Nat.succ_pos _,by omega,dvd_add ht dvd_rfl,hf,by rw [he]; exact hk,
    by rw [he]; exact hu⟩

theorem Supply.shift_columns (hn : Supply A Q k c D)
    (hA : 0 < A) (hQ : 0 < Q) {P : ℕ} (hp : 0 < P) (hc : Nat.Coprime (A * Q) P) :
    Supply A Q k (P*c) (joinMenu P Q D {0}) := by
  have hm : Supply A 1 1 0 {0} := by
    intro x hx
    exact ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨mem_singleton_self _, by rw [mul_one]; exact hx.symm⟩⟩
  have hi : Set.InjOn (fun x => x % P) (({0} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy _
    simp only [mem_coe, mem_singleton] at hx hy
    exact hx.trans hy.symm
  simpa only [mul_one, mul_zero, add_zero] using hn.join hm hA hQ Nat.zero_lt_one hp hc hi

theorem Supply.weaken (hn : Supply A w m c D) (hk : k ≤ m) : Supply A w k c D := by
  intro x hx
  obtain ⟨f, hf, hg⟩ := hn x hx
  exact ⟨fun i => f (Fin.castLE hk i), fun _ _ e =>
    Fin.ext (congrArg (@Fin.val m) (hf e)), fun _ => hg _⟩

theorem seed_group (s : MenuSeed p q A a t r) (n : ℕ) (hn : 0 < n) (_hk : 0 < k) :
    let H := (r*k) * n
    ∃ D : Finset ℕ, Supply A (q^(t*n)) k 1 D ∧
      (∀ d ∈ D, BoxRep p q H (t*n) d) ∧
      Set.InjOn (fun d => d % p^H) (D : Set ℕ) ∧ p^H ≡ 1 [MOD A] := by
  have hd := s.powers (k := k) le_rfl
  have hp : 0 < p^(r*k) := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  have hg := hd.group (Nat.zero_lt_of_lt s.hA) (Nat.pow_pos (Nat.zero_lt_of_lt s.hq)) hp
      ((s.coprime.mul_left (s.hc.symm.pow_left t)).pow_right (r*k)) s.hB board_inj n hn
  have hP : p^(r*k) ≡ 1 [MOD A] := by
    rw [pow_mul]
    simpa only [one_pow] using (s.period.of_mul_right (q^t)).pow k
  refine ⟨groupMenu (p^(r*k)) (q^t) (board p q (r*k) t) n, ?_, ?_, ?_, ?_⟩
  · rw [pow_mul q t n]
    apply (hg.weaken (Nat.le_self_pow hn.ne' k)).relabel
    simpa only [mul_one, one_pow] using (hP.pow (n-1)).symm
  · exact groupMenu_box s.hp s.hq s.hc (fun _ h => (mem_board.mp h).2) n
  · rw [pow_mul p (r*k) n]
    exact groupMenu_injOn hp (s.hc.pow (r*k) t) board_inj n
  · rw [pow_mul p (r*k) n]
    simpa only [one_pow] using hP.pow n

theorem rescue (s : MenuSeed p q A a t r) (hh : 0 < h) (hw : 0 < w) (ht : t ∣ w)
    (hP : q^w < p^h) (hk : 0 < k) :
    ∃ (m : ℕ) (E : Finset ℕ), h < m ∧ r ∣ m-h ∧ Physical p q A a m w E ∧
      Balanced A (q^w) k (p^m*a) E := by
  obtain ⟨n, rfl⟩ := ht
  have hn : 0 < n := by
    by_contra hm
    have he : n = 0 := by omega
    simp [he] at hw
  let H := r*k*n
  obtain ⟨D,hd,hb,hi,hg⟩ := seed_group s n hn hk
  let Q := q^(t*n)
  have hr : 0 < H := Nat.mul_pos (Nat.mul_pos s.hr hk) hn
  have hA := Nat.zero_lt_of_lt s.hA
  have hQ : 0 < Q := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  have hqA : A ∣ Q := s.hB.trans (pow_dvd_pow q (Nat.le_mul_of_pos_right t hn))
  have hp : 0 < p^(h-1) := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  have hc := (s.coprime.mul_left (s.hc.symm.pow_left (t*n))).pow_right (h-1)
  have hl := hd.shift_columns hA hQ hp hc
  have he : p^(H+h)*a ≡ p^(h-1) * 1 [MOD A] := by
    rw [pow_add, show p^h = p^(h-1)*p by rw [← pow_succ, Nat.sub_add_cancel hh], mul_assoc,
      mul_assoc]
    simpa only [one_mul] using hg.mul (s.hpa.mul_left (p^(h-1)))
  obtain ⟨E, hE, hhE, _⟩ := (hl.relabel he).pick hA hQ
  refine ⟨H+h,E,by omega,?_,?_,hhE⟩
  · rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

  · refine ⟨hP.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.hp)
      (Nat.le_add_left h H)), hqA, ?_, ?_, hhE.1⟩
    · intro d hde
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_joinMenu.mp (hE hde)
      rw [mem_singleton.mp hy]
      exact ((hb x hx).join (BoxRep.zero p q (h-1) 0) s.hp s.hq s.hc).mono
        (by dsimp [H]; omega) (by omega)
    · have hz : Set.InjOn (fun x => x % p^(h-1)) (({0} : Finset ℕ) : Set ℕ) := by
        intro x hx y hy _
        simp only [mem_coe, mem_singleton] at hx hy
        exact hx.trans hy.symm
      have hj := joinMenu_injOn hp (s.hc.pow (h-1) (t*n)) hi hz
      intro x hx y hy hxy
      have hv : p^H * p^(h-1) ∣ p^(H+h) := by
        rw [← pow_add]
        exact pow_dvd_pow p (by omega)
      exact hj (hE hx) (hE hy) (Nat.ModEq.of_dvd hv hxy)

end Menu
end Erdos1110

end MenuConstruction

section PriceGroup

/-! A repeated rescue alphabet supplies a full list for each macro label.
No extra columns are charged for grouping the rescue steps. -/

namespace Erdos1110.Menu

variable {p q A a H w t r L n : ℕ} {E : Finset ℕ}

theorem Physical.group (h : Physical p q A a H w E) (s : MenuSeed p q A a t r)
    (hb : Balanced A (q^w) L (p^H*a) E) (hn : 0 < n) :
    ∃ D, Physical p q A a (n*H) (w*n) D ∧
      Balanced A (q^(w*n)) (L^n) (p^(n*H)*a) D := by
  have hA := Nat.zero_lt_of_lt s.hA
  have hp : 0 < p^H := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  have hq : 0 < q^w := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  have hc := s.hc.pow H w
  have hs := hb.supply.group hA hq hp
    ((s.coprime.mul_left (s.hc.symm.pow_left w)).pow_right H) h.width h.peel n hn
  have he : (p^H)^n*a ≡ (p^H)^(n-1)*(p^H*a) [MOD A] := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hb' := (hs.relabel he).balanced hA (Nat.pow_pos hq)
    (by rw [groupMenu_card hp hc h.peel, hb.card hA hq, mul_pow])
  rw [← pow_mul q w n, ← pow_mul p H n] at hb'
  rw [Nat.mul_comm n H]
  refine ⟨groupMenu (p^H) (q^w) E n, ⟨?_,?_,groupMenu_box s.hp s.hq s.hc h.box n,
    ?_,hb'.1⟩, hb'⟩
  · rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ h.drift (Nat.zero_le _) hn.ne'
  · exact h.width.trans (pow_dvd_pow q (Nat.le_mul_of_pos_right w hn))
  · rw [pow_mul]
    exact groupMenu_injOn hp hc h.peel n

end Erdos1110.Menu

end PriceGroup

section MenuTerminal

/-! An exact period pair in the final physical menu. -/

namespace Erdos1110.Menu
open Finset

variable {p q A a t r h w k v x y c z P Q R : ℕ} {D E : Finset ℕ}

/-- Replace the two entries in one list by a prescribed pair. -/
theorem Supply.pair (hs : Supply A Q 2 1 D)
    (hA : 0 < A) (hQ : 0 < Q) (hv : v ≡ 1 [MOD A]) :
    ∃ E ⊆ insert v (insert (v + A * Q) D), Balanced A Q 2 1 E ∧ ExactPair A Q E := by
  obtain ⟨j, hj⟩ := extend hA hQ hv.symm
  choose f hf hg using fun i : Fin Q => hs _ (label_cover A 1 i)
  let g (i : Fin Q) (b : Fin 2) :=
    if i = j then v + A*Q*b.val else f i b
  have hgi (i : Fin Q) : Function.Injective (g i) := by
    intro b b' he
    by_cases h : i = j
    · simp only [g, ite_eq_left h] at he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hQ) (Nat.add_left_cancel he))
    · simp only [g, ite_eq_right h] at he
      exact hf i he
  have hgc (i : Fin Q) (b : Fin 2) : g i b ≡ 1 + A * i.val [MOD A * Q] := by
    by_cases h : i = j
    · subst i
      simp only [g, ite_true]
      have he := (dvd_mul_right (A*Q) b.val).modEq_zero_nat.add_left v
      rw [add_zero] at he
      exact he.trans hj.symm
    · simp only [g, ite_eq_right h]
      exact (hg i b).2

  refine ⟨(univ : Finset (Fin Q × Fin 2)).image (Function.uncurry g),
    ?_, (enumerate hA hQ g hgi hgc).1, v, ?_, ?_⟩
  · apply image_subset_iff.mpr
    rintro ⟨i,b⟩ _
    change g i b ∈ _
    by_cases h : i = j
    · have hb : b.val = 0 ∨ b.val = 1 := by omega
      rcases hb with hb | hb <;> simp [g,h,hb]
    · exact mem_insert_of_mem (mem_insert_of_mem (by simpa [g,h] using (hg i b).1))
  · exact mem_image.mpr ⟨(j,0), mem_univ _, by simp [Function.uncurry,g]⟩
  · exact mem_image.mpr ⟨(j,1), mem_univ _, by simp [Function.uncurry,g]⟩

/-- The seed table supplies a fixed terminal height independent of the
long menu to which it will be appended. -/
theorem terminal (s : MenuSeed p q A a t r) :
    ∃ (J : ℕ) (D : Finset ℕ), q^(2*t) < p^J ∧ (∀ d ∈ D, BoxRep p q J (2*t) d ∧ d < p^J) ∧
      Balanced A (q^(2*t)) 2 1 D ∧ ExactPair A (q^(2*t)) D := by
  obtain ⟨v, hv, hvb, hvb'⟩ := s.pair
  obtain ⟨D, hd, hb, _, _⟩ := seed_group s 2 (by decide) (k := 2) (by decide)
  rw [Nat.mul_comm t 2] at hd hb
  have hp := Nat.zero_lt_of_lt s.hq
  obtain ⟨E, hE, hh, he⟩ := hd.pair (Nat.zero_lt_of_lt s.hA) (Nat.pow_pos hp) hv
  let J := E.sup id + (r*2)*2 + 10 + q^(2*t)
  refine ⟨J, E, ?_, ?_, hh, he⟩
  · exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self s.hp)

  intro d hd'
  refine ⟨?_, ?_⟩
  · have hm := hE hd'
    simp only [mem_insert] at hm
    rcases hm with rfl | rfl | hdD
    · exact hvb.mono (by dsimp [J]; omega) le_rfl
    · exact hvb'.mono (by dsimp [J]; omega) le_rfl
    · exact (hb _ hdD).mono (by dsimp [J]; omega) le_rfl
  · have hl : d ≤ E.sup id := le_sup (f := id) hd'
    exact lt_of_le_of_lt (by dsimp [J]; omega : d ≤ J) (Nat.lt_pow_self s.hp)

theorem ExactPair.join (he : ExactPair A R E) (hd : D.Nonempty) (P Q : ℕ) :
    ExactPair A (Q * R) (joinMenu P Q D E) := by
  obtain ⟨v, hv, hv'⟩ := he
  obtain ⟨d, hd'⟩ := hd
  exact ⟨P*d + Q*v, mem_joinMenu.mpr ⟨_,hd',_,hv,rfl⟩,
    mem_joinMenu.mpr ⟨_,hd',_,hv',by ring⟩⟩

/-- The terminal extension gives equal counts and the exact period pair.
A whole period of extra columns preserves the class and restores the cap. -/
theorem patch (s : MenuSeed p q A a t r)
    (hd : Physical p q A a h w D) (hcap : ∀ d ∈ D, d < p^h)
    (hne : D.Nonempty) (hb : Balanced A (q^w) k (p^h*a) D)
    {J : ℕ} (hE : ∀ d ∈ E, BoxRep p q J (2*t) d ∧ d < p^J)
    (he : Balanced A (q^(2*t)) 2 1 E) (hex : ExactPair A (q^(2*t)) E)
    (hJ : q^(2*t) < p^J) :
    ∃ S : Finset ℕ, Physical p q A a (h+J+r) (w+2*t) S ∧
      (∀ d ∈ S, d < p^(h+J+r)) ∧
      Balanced A (q^(w+2*t)) (k*2) (p^(h+J+r)*a) S ∧ ExactPair A (q^(w+2*t)) S := by
  let S := joinMenu (p^J) (q^w) D E
  have hi : Set.InjOn (fun x => x % p^J) (E : Set ℕ) := by
    intro x hx y hy heq
    exact Nat.ModEq.eq_of_lt_of_lt heq (hE _ hx).2 (hE _ hy).2

  have hp := Nat.zero_lt_of_lt s.hp
  have hq := Nat.zero_lt_of_lt s.hq
  have hw : 0 < q^w := Nat.pow_pos hq
  have hj : 0 < p^J := Nat.pow_pos hp
  have hP : q^(w+2*t) < p^(h+J+r) := by
    rw [pow_add q]
    have hh : q^w * q^(2*t) < p^h * p^J :=
      (Nat.mul_le_mul_right _ hd.drift.le).trans_lt (Nat.mul_lt_mul_of_pos_left hJ (Nat.pow_pos hp))
    rw [← pow_add p h J] at hh
    exact hh.trans_le (Nat.pow_le_pow_right hp (Nat.le_add_right _ _))
  have hb' := hb.join he (Nat.zero_lt_of_lt s.hA) hw (Nat.pow_pos hq) hj
    ((s.coprime.mul_left (s.hc.symm.pow_left w)).pow_right J) hd.peel hi
  rw [← pow_add q] at hb'
  have hcos : p^J * (p^h * a) + q^w * 1 ≡ p^(h+J+r)*a [MOD A] := by
    have hper := (s.period.of_mul_right (q^t)).symm
    have h1 := hd.width.modEq_zero_nat.add_left (p^J * (p^h * a))
    rw [add_zero] at h1
    rw [mul_one, pow_add p (h+J) r]
    apply h1.trans
    have h2 := (hper.mul_left (p^(h+J))).mul_right a
    rw [mul_one] at h2
    rw [← mul_assoc (p^J) (p^h) a, ← pow_add p J h, add_comm J h]
    exact h2
  have hbal : Balanced A (q^(w+2*t)) (k*2) (p^(h+J+r)*a) S :=
    ⟨fun d hh => (hb'.1 d hh).trans hcos, fun z hz => hb'.2 z (hz.trans hcos.symm)⟩

  have cap (z : ℕ) (hz : z ∈ S) : z < p^(h+J+r) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_joinMenu.mp hz
    have hu := Nat.mul_lt_mul_of_pos_left (hcap x hx) hj
    have hv := (Nat.mul_le_mul_right y hd.drift.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (hE y hy).2 (Nat.pow_pos hp))
    rw [mul_comm (p^J) (p^h)] at hu
    have hpr : 2 ≤ p^r := (show 2 ≤ p from s.hp).trans (Nat.le_self_pow s.hr.ne' p)
    rw [pow_add p (h+J) r, pow_add p h J]
    exact (Nat.add_lt_add hu hv).trans_le
      (by simpa only [mul_two] using Nat.mul_le_mul_left (p^h * p^J) hpr)
  refine ⟨S, ⟨hP, hd.width.trans (pow_dvd_pow q (Nat.le_add_right _ _)),
    ?_, ?_, hbal.1⟩, cap, hbal, ?_⟩
  · intro d hx
    exact (joinMenu_box s.hp s.hq s.hc hd.box (fun _ h => (hE _ h).1) d hx).mono
      (Nat.le_add_right _ _) le_rfl
  · intro x hx y hy hxy
    exact Nat.ModEq.eq_of_lt_of_lt hxy (cap _ hx) (cap _ hy)
  · rw [pow_add q]
    exact hex.join hne _ _

end Erdos1110.Menu

end MenuTerminal

section PricePatch

/-!
# Affording the fixed terminal patch

The patch increases the drift by a fixed positive amount and doubles
every multiplicity. One application of the core theorem pays for it.
-/

open Real Finset

namespace Erdos1110.Menu

def CoreMenus (p q A a : ℕ) (c : ℝ) : Prop :=
  ∀ B : ℝ, ∃ (h w k : ℕ) (D : Finset ℕ), 0 < w ∧ 0 < k ∧ Physical p q A a h w D ∧
    (∀ d ∈ D, d < p^h) ∧ Balanced A (q^w) k (p^h*a) D ∧
    B < Price.physicalDrift p q h w ∧
    c * Price.physicalDrift p q h w + B < Real.log (k:ℝ)

variable {p q A a t r h w : ℕ} {c : ℝ}

private lemma three_of_drift (hp : 1 < p) (hq : 1 < q)
    (he : Real.log 3 < Price.physicalDrift p q h w) : 3*q^w ≤ p^h := by
  have hP : 0 < ((p^h:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt hp)
  have hQ : 0 < ((q^w:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt hq)
  have h₃ : (3:ℝ) * ((q^w:ℕ):ℝ) < ((p^h:ℕ):ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hP, Real.log_mul (by norm_num) hQ.ne']
    exact lt_sub_iff_add_lt.mp he
  exact_mod_cast h₃.le

theorem core_patch (s : MenuSeed p q A a t r) (hc : 0 < c)
    (h : CoreMenus p q A a c) (B : ℝ) :
    ∃ (h w k : ℕ) (D : Finset ℕ), 0 < w ∧ 0 < k ∧ Physical p q A a h w D ∧
      (∀ d ∈ D, d < p^h) ∧ Balanced A (q^w) k (p^h*a) D ∧ ExactPair A (q^w) D ∧
      3*q^w ≤ p^h ∧ B < Price.physicalDrift p q h w ∧
      c * Price.physicalDrift p q h w + B < Real.log (k:ℝ) := by
  obtain ⟨J,E,hJ,hE,he,hex⟩ := terminal s
  let Δ := Price.physicalDrift p q (J+r) (2*t)
  have hΔ : 0 < Δ := by
    have hpow := hJ.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.hp)
        (Nat.le_add_right J r))
    exact sub_pos.mpr (Real.log_lt_log
      (by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt s.hq)) (by exact_mod_cast hpow))
  obtain ⟨H,W,k,D,hW,hk,hd,hcap,hb,hB,hcB⟩ := h (max B (log 3) + c*Δ)
  have hne : D.Nonempty := by
    have eq := hb.2 (p^H*a) (Nat.ModEq.refl _)
    rw [← eq] at hk
    obtain ⟨d,hmem⟩ := card_pos.mp hk
    exact ⟨d,(mem_filter.mp hmem).1⟩
  obtain ⟨S,hS,hcap',hb',hex'⟩ := patch s hd hcap hne hb hE he hex hJ
  have hsum : Price.physicalDrift p q (H+J+r) (W+2*t) =
      Price.physicalDrift p q H W + Δ := by
    simp only [Δ, Price.drift_eq, Nat.cast_add]
    ring
  have large : max B (log 3) < Price.physicalDrift p q (H+J+r) (W+2*t) := by
    rw [hsum]
    exact ((lt_add_of_pos_right _ (mul_pos hc hΔ)).trans hB).trans (lt_add_of_pos_right _ hΔ)
  refine ⟨H+J+r, W+2*t, k*2, S, by omega, by omega, hS, hcap', hb', hex',
    three_of_drift s.hp s.hq ((le_max_right _ _).trans_lt large),
    (le_max_left _ _).trans_lt large, ?_⟩
  rw [hsum]
  have hlog : log (k:ℝ) ≤ log ((k*2:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast (show k ≤ k*2 by omega))
  linarith [le_max_left B (log 3)]

end Erdos1110.Menu

end PricePatch

section MenuSelect

/-! Telescoping normalisation for variable-height words. Shifting to
a common height and then adding empty columns induces one affine
permutation of the outgoing labels. -/

namespace Erdos1110.Menu
open Finset

variable {A a Q R P U V n W S x : ℕ}

theorem shift_join (A a : ℕ) (hP : Q ≤ P) (hU : R ≤ U) :
    U * shift A a P Q + Q * shift A a U R = shift A a (P*U) (Q*R) := by
  unfold shift
  rw [← mul_assoc, ← mul_assoc Q, ← add_mul]
  congr 1
  apply Nat.eq_sub_of_add_eq
  rw [add_assoc, ← mul_add, Nat.sub_add_cancel hU, mul_comm Q U, ← mul_add,
    Nat.sub_add_cancel hP, mul_comm]

theorem word_shift {M D E : ℕ → ℕ}
    (hP : ∀ i < n, Q ≤ M i)
    (hD : ∀ i < n, A * D i = E i + shift A a (M i) Q) :
    Q^n ≤ ∏ i ∈ range n, M i ∧
    A * wordValue Q M D n =
      wordValue Q M E n + shift A a (∏ i ∈ range n, M i) (Q^n) := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    obtain ⟨hp,he⟩ := ih (fun i hi => hP i (by omega)) (fun i hi => hD i (by omega))
    have hn := hP n (by omega)
    rw [pow_succ, prod_range_succ]
    refine ⟨Nat.mul_le_mul hp hn, ?_⟩
    rw [wordValue_succ, wordValue_succ, mul_add, mul_left_comm A (M n),
      mul_left_comm A (Q^n), he, hD n (by omega), ← shift_join A a hp hn]
    ring

def offset (A a P V : ℕ) := ((P*V-P)*(A-a)) / A

theorem offset_eq (A a P : ℕ) (hv : 1 ≤ V) (hV : V ≡ 1 [MOD A]) :
    A * offset A a P V = (P*V-P)*(A-a) := by
  have h : P*V ≡ P [MOD A] := by simpa only [mul_one] using hV.mul_left P
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right _ hv)).mp h.symm) _)

theorem pad_shift_aux (A a : ℕ) (hP : Q ≤ P) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    shift A a (U*P*V) Q =
      U * shift A a P Q + Q*(U-1)*(A-a) + (U*P*V-U*P)*(A-a) := by
  unfold shift
  rw [← mul_assoc U, ← add_mul, ← add_mul]
  have he : U*(P-Q)+Q*(U-1)+Q = U*P := by
    rw [add_assoc, show Q*(U-1)+Q = U*Q by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hU, mul_comm], ← mul_add,
      Nat.sub_add_cancel hP]
  congr 1
  symm
  apply Nat.eq_sub_of_add_eq
  rw [add_right_comm _ _ Q, he, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hV)]

theorem pad_shift (hA : 0 < A) (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hU : U ≡ 1 [MOD A]) (hV : V ≡ 1 [MOD A])
    (hW : A * W = S + shift A a P Q) (hw : W ≡ P*x [MOD Q]) :
    U*S ≡ U*P*V*a [MOD A] ∧
      normDigit A a (U*P*V) Q (U*S) ≡ U*P*x + offset A a (U*P) V [MOD Q] := by
  have hp := (hP.trans (Nat.le_mul_of_pos_left _ hu)).trans (Nat.le_mul_of_pos_right _ hv)
  have hD : A*Q ∣ Q*(U-1)*(A-a) := by
    rw [mul_comm A Q]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left Q ((Nat.modEq_iff_dvd' hu).mp hU.symm)) _
  have hE : U*S + shift A a (U*P*V) Q ≡ A*(U*P*x + offset A a (U*P) V) [MOD A*Q] := by
    have he : U*S + U*shift A a P Q = A*(U*W) := by
      rw [← mul_add, ← hW, mul_left_comm]
    rw [pad_shift_aux A a hP hu hv, ← add_assoc, ← add_assoc, he, mul_add A,
      offset_eq A a (U*P) hv hV]
    apply Nat.ModEq.add_right
    have hh : A*(U*W) + Q*(U-1)*(A-a) ≡ A*(U*W) [MOD A*Q] := by
      simpa only [add_zero] using hD.modEq_zero_nat.add_left (A*(U*W))
    rw [mul_assoc U P x]
    exact hh.trans ((hw.mul_left U).mul_left' A)
  have hS : U*S ≡ U*P*V*a [MOD A] := by
    apply Nat.ModEq.add_right_cancel' (shift A a (U*P*V) Q)
    exact ((hE.of_mul_right Q).trans (dvd_mul_right _ _).modEq_zero_nat).trans
      (shift_mod ha hp hQ).symm
  refine ⟨hS, Nat.ModEq.mul_left_cancel' hA.ne' ?_⟩
  rw [normDigit_eq ha hp hQ hS]
  exact hE

end Erdos1110.Menu

/-! A physical normal alphabet and a complete set of rescue lists. -/

namespace Erdos1110.Menu
open Finset

variable {p q A a h H w L t r n Q : ℕ} {s : MenuSeed p q A a t r}

structure Pool (s : MenuSeed p q A a t r) (h H w L : ℕ) where
  D : Finset ℕ
  E : Finset ℕ
  normal : Physical p q A a h w D
  extra : Physical p q A a H w E
  enough : q^w ≤ D.card
  many : q^w ≤ L
  tall : h ≤ H
  equal : Balanced A (q^w) L (p^H*a) E

namespace Pool
variable (u : Pool s h H w L)

def height (h H : ℕ) : Option (Fin Q) → ℕ
  | none => h
  | some _ => H

def alphabet : Option (Fin (q^w)) → Finset ℕ
  | none => u.D
  | some i => u.E.filter fun d => normDigit A a (p^H) (q^w) d ≡ i.val [MOD q^w]

theorem physical (i : Option (Fin (q^w))) :
    Physical p q A a (height h H i) w (u.alphabet i) := by
  cases i with
  | none => exact u.normal
  | some i => exact u.extra.subset (filter_subset _ _)

def letters (i : Option (Fin (q^w))) : Finset ℕ :=
  normalize A a (p^(height h H i)) (q^w) (u.alphabet i)

theorem size_none : (u.letters none).card = u.D.card :=
  normalize_card s.ha u.normal.drift.le u.normal.width u.normal.label

theorem size_some (i : Fin (q^w)) : (u.letters (some i)).card = L := by
  have h := u.equal.normalize s.ha (Nat.zero_lt_of_lt s.hA) u.extra.drift.le u.extra.width
    (Nat.pow_pos (Nat.zero_lt_of_lt s.hq))
  have e := h.2 i.val Nat.modEq_one
  rw [one_mul, normalize, filter_image] at e
  exact e

theorem letter_rescue (i : Fin (q^w)) (d : ℕ) (hd : d ∈ u.letters (some i)) :
    d ≡ i.val [MOD q^w] := by
  obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
  exact (mem_filter.mp hd').2

def bank : Bank (q^w) where
  pos := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  modulus := fun i => p^(height h H i)
  digits := u.letters
  tall := fun i => (u.physical i).drift
  prime := fun _ => s.hc.symm.pow _ _
  size := by
    intro i
    cases i with
    | none => rw [u.size_none]; exact u.enough
    | some i => rw [u.size_some]; exact u.many
  peel := fun i => normalize_inj s.ha (u.physical i).drift.le (u.physical i).width
    (u.physical i).label (u.physical i).peel
  fixed := fun _ _ => rfl
  rescue := u.letter_rescue

/-- Inverse of normalisation on each actual digit set. -/
def decode (i : Option (Fin (q^w))) (d : ℕ) :=
  A*d - shift A a (u.bank.modulus i) (q^w)

theorem decode_spec (i : Option (Fin (q^w))) (d : ℕ) (hd : d ∈ u.letters i) :
    u.decode i d ∈ u.alphabet i ∧
    A*d = u.decode i d + shift A a (u.bank.modulus i) (q^w) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have hp := u.physical i
  have he : A * normDigit A a (u.bank.modulus i) (q^w) x =
      x + shift A a (u.bank.modulus i) (q^w) :=
    normDigit_eq s.ha hp.drift.le hp.width (hp.label _ hx)
  unfold decode
  change A * normDigit A a (u.bank.modulus i) (q^w) x - _ ∈ _ ∧
      A * normDigit A a (u.bank.modulus i) (q^w) x =
        A * normDigit A a (u.bank.modulus i) (q^w) x - shift A a (u.bank.modulus i) (q^w) +
          shift A a (u.bank.modulus i) (q^w)
  rw [he, Nat.add_sub_cancel]
  exact ⟨hx,rfl⟩

def cap : ℕ := max (u.D.sup id) (u.E.sup id)

theorem le_cap (i : Option (Fin (q^w))) (d : ℕ) (hd : d ∈ u.alphabet i) :
    d ≤ u.cap := by
  cases i with
  | none => exact le_max_of_le_left (le_sup (f := id) hd)
  | some _ => exact le_max_of_le_right (le_sup (f := id) (mem_filter.mp hd).1)

def active (h H : ℕ) (χ : Profile Q) (n : ℕ) := ∑ i ∈ range n, height h H (χ i)

theorem active_eq (χ : Profile Q) (n : ℕ) (hh : h ≤ H) :
    active h H χ n = n*h + rescues n χ*(H-h) := by
  unfold active rescues
  have he : n*h = ∑ _i ∈ range n, h := by rw [sum_const, smul_eq_mul, card_range]
  rw [sum_mul, he, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases χ i <;> simp [increment,height,Nat.add_sub_of_le hh]

theorem mult_eq (χ : Profile (q^w)) (n : ℕ) :
    mult (u.bank.P χ) n = p^(active h H χ n) := by
  change (∏ i ∈ range n, p^(height h H (χ i))) = _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

end Pool
end Erdos1110.Menu

/-! Convert a lower bound on the count of a target label into an
actual list of distinct antichain numerators in the common rectangle. -/

namespace Erdos1110.Menu.Pool
open Finset

variable {p q A a h H w L t r n x J K T : ℕ} {s : MenuSeed p q A a t r}
  (u : Pool s h H w L) (χ : Profile (q^w))

def target (n x : ℕ) :=
  fiberSet (q^w) (u.bank.P χ) (u.bank.W χ) n (mult (u.bank.P χ) n * x)

theorem target_letter {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) (i : ℕ) (hi : i < n) :
    rawWord d i ∈ u.letters (χ i) := by
  rw [rawWord, dite_eq_left hi]
  exact Fintype.mem_piFinset.mp (mem_filter.mp hd).1 ⟨i,hi⟩

theorem recover {d e : Fin n → ℕ} (hd : d ∈ u.target χ n x) (he : e ∈ u.target χ n x)
    (hw : wordValue (q^w) (u.bank.P χ) (rawWord d) n =
      wordValue (q^w) (u.bank.P χ) (rawWord e) n) : d = e := by
  have hh := wordValue_peel (Q := q^w) (P := u.bank.P χ) (n := n)
    (D := rawWord d) (E := rawWord e)
    (fun i _ => u.bank.pos.trans (u.bank.tall (χ i)))
    (fun i _ => (u.bank.prime (χ i)).symm)
    (fun i hi => u.bank.peel (χ i) (u.target_letter χ hd i hi)
      (u.target_letter χ he i hi)) (by rw [hw])
  funext i
  simpa only [rawWord, dite_eq_left i.isLt] using hh i.val i.isLt

def rawPhysical (d : Fin n → ℕ) (i : ℕ) := u.decode (χ i) (rawWord d i)

def value (d : Fin n → ℕ) :=
  wordValue (q^w) (u.bank.P χ) (u.rawPhysical χ d) n

theorem value_shift {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) :
    (q^w)^n ≤ p^(active h H χ n) ∧
    A*wordValue (q^w) (u.bank.P χ) (rawWord d) n =
      u.value χ d + shift A a (p^(active h H χ n)) ((q^w)^n) := by
  rw [← u.mult_eq]
  exact word_shift (fun i _ => (u.bank.tall (χ i)).le)
    (fun i hi => (u.decode_spec (χ i) _ (u.target_letter χ hd i hi)).2)

theorem value_inj (n x : ℕ) :
    Set.InjOn (u.value χ) (u.target χ n x : Set (Fin n → ℕ)) := by
  intro d hd e he hv
  apply u.recover χ hd he
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt s.hA)
  rw [(u.value_shift χ hd).2, (u.value_shift χ he).2, hv]

theorem value_box {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) :
    BoxRep p q (active h H χ n) (w*n) (u.value χ d) :=
  wordValue_box (H := fun i => height h H (χ i)) s.hp s.hq s.hc (fun i hi =>
    (u.physical (χ i)).box _ (u.decode_spec (χ i) _ (u.target_letter χ hd i hi)).1)

def padded (K : ℕ) (d : Fin n → ℕ) :=
  p^(K-active h H χ n) * u.value χ d

theorem padded_inj (n x K : ℕ) :
    Set.InjOn (u.padded χ K) (u.target χ n x : Set (Fin n → ℕ)) := by
  intro d hd e he hv
  exact u.value_inj χ n x hd he (Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (Nat.zero_lt_of_lt s.hp)) hv)

theorem padded_spec (hn : 0 < n) (hK : active h H χ n ≤ K)
    (hper : r ∣ K-active h H χ n) (hJ : r ∣ J) (hcap : u.cap < p^J)
    {d : Fin n → ℕ} (hd : d ∈ u.target χ n x) :
    u.padded χ K d < p^(K+J) ∧ BoxRep p q (K+J) (w*n) (u.padded χ K d) ∧
    u.padded χ K d ≡ p^(K+J)*a [MOD A] ∧
    normDigit A a (p^(K+J)) (q^(w*n)) (u.padded χ K d) ≡
      p^K*x + offset A a (p^K) (p^J) [MOD q^(w*n)] := by
  have hp := Nat.zero_lt_of_lt s.hp
  refine ⟨?_, ?_, ?_⟩
  · exact Price.padded_word_lt (D := u.rawPhysical χ d) (Q := q^w) s.hp
      (fun i _ => u.bank.tall (χ i)) (fun i hi => u.le_cap (χ i) _
        (u.decode_spec (χ i) _ (u.target_letter χ hd i hi)).1)
      (u.mult_eq χ n) hK hcap
  · have hb := (u.value_box χ hd).join (BoxRep.zero p q (K-active h H χ n) 0)
      s.hp s.hq s.hc
    rw [mul_zero, add_zero, add_zero, Nat.add_sub_of_le hK] at hb
    exact hb.mono (Nat.le_add_right _ _) le_rfl
  obtain ⟨hpw,hval⟩ := u.value_shift χ hd
  have hw : wordValue (q^w) (u.bank.P χ) (rawWord d) n ≡
      p^(active h H χ n)*x [MOD (q^w)^n] := by
    rw [← u.mult_eq]
    exact (mem_filter.mp hd).2
  have hpA := s.period.of_mul_right (q^t)
  have hpad := pad_shift (Nat.zero_lt_of_lt s.hA) s.ha hpw
    (u.normal.width.trans (dvd_pow_self _ hn.ne'))
    (Nat.pow_pos hp) (Nat.pow_pos hp) (Price.period_power hpA hper)
    (Price.period_power hpA hJ) hval hw
  rw [← pow_add p (K-active h H χ n), Nat.sub_add_cancel hK, ← pow_add p K J,
    ← pow_mul q w n] at hpad
  exact hpad

theorem padded_list (hn : 0 < n) (hK : active h H χ n ≤ K)
    (hper : r ∣ K-active h H χ n) (hJ : r ∣ J) (hcap : u.cap < p^J)
    (hsize : T ≤ u.bank.count χ n x) :
    ∃ F : Finset ℕ, F.card = T ∧ ∀ d ∈ F, d < p^(K+J) ∧ BoxRep p q (K+J) (w*n) d ∧
      d ≡ p^(K+J)*a [MOD A] ∧
      normDigit A a (p^(K+J)) (q^(w*n)) d ≡
        p^K*x + offset A a (p^K) (p^J) [MOD q^(w*n)] := by
  let D := (u.target χ n x).image (u.padded χ K)
  have hl : T ≤ D.card := by
    rw [show D.card = _ from card_image_of_injOn (u.padded_inj χ n x K)]
    exact hsize
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hl
  refine ⟨F,hc,?_⟩
  intro d hd
  obtain ⟨e,he,rfl⟩ := mem_image.mp (hF hd)
  exact u.padded_spec χ hn hK hper hJ hcap he

end Erdos1110.Menu.Pool

/-! Merge equally long lists from possibly different profiles. Their
common padded height fixes the same affine permutation of all labels. -/

namespace Erdos1110.Menu
open Finset

variable {p q A a h H w L t r n x J K T P Q b : ℕ} {s : MenuSeed p q A a t r}
  {D : Finset ℕ}

theorem even_full {G : Finset (Fin Q)} (ha : a ≤ A) (hA : 0 < A)
    (hP : Q ≤ P) (hd : A ∣ Q) (hQ : 0 < Q)
    (hc : ∀ d ∈ D, d ≡ P*a [MOD A])
    (hg : G.card = Q) (he : EvenOn hQ G T (normalize A a P Q D)) :
    Balanced A Q T (P*a) D := by
  refine ⟨hc,?_⟩
  have hu : G = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, Fintype.card_fin, hg])
  intro z hz
  let i := residue hQ (normDigit A a P Q z)
  have hi := he.2 i (hu.symm ▸ mem_univ i)
  rw [normalize, filter_image, card_image_of_injOn
    ((normDigit_injOn ha hP hd hc).mono (filter_subset _ _))] at hi
  refine Eq.trans (congrArg Finset.card (filter_congr ?_)) hi
  intro d h
  rw [Fin.ext_iff]
  change d ≡ z [MOD A*Q] ↔ normDigit A a P Q d ≡ normDigit A a P Q z [MOD Q]
  constructor
  · intro e
    apply Nat.ModEq.mul_left_cancel' hA.ne'
    rw [normDigit_eq ha hP hd (hc d h), normDigit_eq ha hP hd hz]
    exact e.add_right _
  · intro e
    have m := e.mul_left' A
    rw [normDigit_eq ha hP hd (hc d h), normDigit_eq ha hP hd hz] at m
    exact Nat.ModEq.add_right_cancel' _ m

theorem merge (s : MenuSeed p q A a t r) (hP : q^w < p^h)
    (hd : A ∣ q^w) (hQ : 0 < q^w) {G : Finset ℕ} (hG : G ⊆ range (q^w))
    (hp : Nat.Coprime (q^w) P)
    (hs : ∀ x ∈ G, ∃ F : Finset ℕ, F.card = T ∧ ∀ d ∈ F,
      d < p^h ∧ BoxRep p q h w d ∧ d ≡ p^h*a [MOD A] ∧
        normDigit A a (p^h) (q^w) d ≡ P*x+b [MOD q^w]) :
    ∃ (D : Finset ℕ) (U : Finset (Fin (q^w))),
      Physical p q A a h w D ∧ (∀ d ∈ D, d < p^h) ∧ U.card = G.card ∧
      EvenOn hQ U T (normalize A a (p^h) (q^w) D) := by
  choose! F hF hFD using hs
  let D := G.biUnion F
  let f := fun x => residue hQ (P*x+b)
  have inj : Set.InjOn f (G : Set ℕ) := by
    intro x hx y hy he
    have h : P*x+b ≡ P*y+b [MOD q^w] := congrArg Fin.val he
    exact (Nat.ModEq.cancel_left_of_coprime hp (Nat.ModEq.add_right_cancel' _ h)).eq_of_lt_of_lt
      (mem_range.mp (hG hx)) (mem_range.mp (hG hy))
  have hD (d : ℕ) (hm : d ∈ D) : d < p^h ∧ BoxRep p q h w d ∧ d ≡ p^h*a [MOD A] := by
    obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hm
    obtain ⟨hb,hb',hc,_⟩ := hFD x hx d hf
    exact ⟨hb,hb',hc⟩
  have hres (x : ℕ) (hx : x ∈ G) (d : ℕ) (hm : d ∈ F x) :
      residue hQ (normDigit A a (p^h) (q^w) d) = f x :=
    Fin.ext (hFD x hx d hm).2.2.2
  have phys : Physical p q A a h w D :=
    ⟨hP,hd,fun d h => (hD d h).2.1,fun d e d' e' he =>
      Nat.ModEq.eq_of_lt_of_lt he (hD d e).1 (hD d' e').1,fun d h => (hD d h).2.2⟩
  refine ⟨D,G.image f,phys,fun d h => (hD d h).1,card_image_of_injOn inj,?_,?_⟩
  · intro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,hf⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨x,hx,(hres x hx d hf).symm⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have he : (D.filter fun d => residue hQ (normDigit A a (p^h) (q^w) d) = f x) = F x := by
      ext d
      constructor
      · intro e
        obtain ⟨h,r⟩ := mem_filter.mp e
        obtain ⟨y,hy,hf⟩ := mem_biUnion.mp h
        have hh := inj hy hx ((hres y hy d hf).symm.trans r)
        exact hh ▸ hf
      · intro h
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩,hres x hx d h⟩
    rw [normalize, filter_image, card_image_of_injOn
      ((normDigit_injOn s.ha hP.le hd phys.label).mono (filter_subset _ _)), he,hF x hx]

theorem Pool.materialize (u : Pool s h H w L)
    (hn : 0 < n) (hP : q^(w*n) < p^K)
    (hQ : 0 < q^(w*n)) (hK : J ≤ K) (hJ : r ∣ J) (hcap : u.cap < p^J)
    {G : Finset ℕ} (hG : G ⊆ range ((q^w)^n))
    (hs : ∀ x ∈ G, ∃ χ, T ≤ u.bank.count χ n x ∧
      Pool.active h H χ n ≤ K-J ∧ r ∣ K-J-Pool.active h H χ n) :
    ∃ (D : Finset ℕ) (U : Finset (Fin (q^(w*n)))),
      Physical p q A a K (w*n) D ∧ (∀ d ∈ D, d < p^K) ∧ U.card = G.card ∧
      EvenOn hQ U T (normalize A a (p^K) (q^(w*n)) D) := by
  rw [← pow_mul] at hG
  refine merge (b := offset A a (p^(K-J)) (p^J)) s hP
    (u.normal.width.trans (pow_dvd_pow q (Nat.le_mul_of_pos_right w hn))) hQ hG
    (s.hc.symm.pow _ (K-J)) ?_
  intro x hx
  obtain ⟨χ,hc,hl,hr⟩ := hs x hx
  have hu := u.padded_list χ hn hl hr hJ hcap hc
  rw [Nat.sub_add_cancel hK] at hu
  exact hu

end Erdos1110.Menu

/-! The normal and rescue moves for the two adaptive selections. -/

namespace Erdos1110.Menu.Bank
open Finset Price Real

variable {Q n j x T : ℕ} (b : Bank Q) (s : Profile Q) {δ η ε : ℝ}

theorem first_move (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hv : b.valid j x s) :
    ∃ next, (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      FirstMove Q δ b.F rescues j x s next := by
  have hs : ∑ t, b.C s j x t = 1 := carry_one b.pos hv
  rcases first_split b.pos hδ.le hs with hc | ⟨i,hi⟩
  · obtain ⟨hm,hr⟩ := ratio_normal b.pos (b.prime none) (b.prime_mult s j)
      (b.pos.trans_le (b.size none)) hs hc
    obtain ⟨next,hv',h⟩ := b.normal_move s hv
      (fun t => lt_of_lt_of_le (by linarith : 0 < 1-δ) (hr t).1)
    exact ⟨next,hv', Or.inl ⟨b.gain s j x none,hm,fun t =>
      ⟨(hr t).1,(hr t).2,h t⟩⟩⟩
  · obtain ⟨hp,hg⟩ := first_rescue b.pos hδ.le hδu hi
    obtain ⟨next,hv',h⟩ := b.rescue_move s hv i hp
    exact ⟨next,hv',Or.inr fun t =>
      ⟨(h t).1, (add_le_add le_rfl hg).trans_eq (h t).2.symm⟩⟩

theorem second_move {G : Finset (Fin Q)} (hε : 0 < ε) (hεu : ε ≤ 1/4)
    (hd : (1-ε)*(Q : ℝ) ≤ G.card) (he : EvenOn b.pos G T (b.digits none))
    (ht : 0 < T) (hv : b.valid j x s) :
    ∃ next, (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      SecondMove Q ε b.F rescues j x s next := by
  have hs : ∑ t, b.C s j x t = 1 := carry_one b.pos hv
  by_cases hc : ∀ i, (Q:ℝ) * b.C s j x i ≤ 2
  · have hg (t : Fin Q) : 0 < b.gain s j x none t ∧
        -4*ε ≤ log (b.gain s j x none t) := by
      rw [gain, ratio_partial _ _ _ _ he ht]
      exact (second_normal b.pos hε.le hεu hs hc hd _).2
    obtain ⟨next,hv',h⟩ := b.normal_move s hv (fun t => (hg t).1)
    refine ⟨next,hv',Or.inl (fun t => ⟨(h t).1,?_⟩)⟩
    rw [(h t).2]
    linarith [(hg t).2]
  · push Not at hc
    obtain ⟨i,hi⟩ := hc
    obtain ⟨hp,hg⟩ := second_rescue hi
    obtain ⟨next,hv',h⟩ := b.rescue_move s hv i hp
    exact ⟨next,hv',Or.inr fun t =>
      ⟨(h t).1, (add_le_add le_rfl hg).trans_eq (h t).2.symm⟩⟩

open Filter

theorem select₁ (hu : UniformTransport Q) {L : ℕ} (hL : ∀ a, (b.digits a).card = L)
    (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n →
      ∃ G : Finset ℕ, G ⊆ range (Q^n) ∧ (1-6*Q*δ/η)*(Q:ℝ)^n ≤ G.card ∧
        ∀ x ∈ G, ∃ s, rawCount (log ((L : ℝ)/Q)) δ n ≤ b.count s n x ∧
          rescues n s ≤ ⌈(n:ℝ)*η⌉₊ := by
  obtain ⟨N,hN⟩ := b.uniform hu (show 0 < δ^2 by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro hp
  obtain ⟨G,hG,hd,hg⟩ := select_first b.pos hp hδ hδu hη le_rfl b.valid b.F rescues
    (fun _ => none) (by simp [valid,count]) (by simp [F]) (by simp [rescues])
    (fun _ _ _ _ s hv => b.first_move s hδ hδu hv) (hN n hn)
  refine ⟨G,hG,hd,?_⟩
  intro x hx
  obtain ⟨s,hv,hf,hr⟩ := hg x hx
  refine ⟨s, first_count b.pos (b.pos.trans_le ((b.size none).trans_eq (hL none))) hv ?_,hr⟩
  simpa only [F,score,weight,W,hL,prod_const,card_range,count] using hf

theorem weight_lower (hε : ε ≤ 1/4) (hT : ∀ a, (1-ε)*(Q:ℝ)*T ≤ (b.digits a).card)
    (n : ℕ) : ((1-ε)*(Q:ℝ)*T)^n ≤ weight (b.W s) n := by
  have hp : 0 < 1-ε := by linarith
  calc
    _ = ∏ _i ∈ range n, (1-ε)*(Q:ℝ)*T := by rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hT (s i))

theorem select₂ (hu : UniformTransport Q) {G : Finset (Fin Q)} {q : ℕ} {e : ℝ}
    (hq : 0 < q) (hQ : Q = q^n)
    (hε : 0 < ε) (hεu : ε ≤ 1/4)
    (hd : (1-ε)*(Q : ℝ) ≤ G.card) (he : EvenOn b.pos G (rawCount e δ n) (b.digits none))
    (ht : 0 < rawCount e δ n)
    (hL : ∀ i, Q * rawCount e δ n ≤ (b.digits (some i)).card) :
    ∀ᶠ N : ℕ in atTop, ∀ x < Q^N, ∃ s, macroCount e δ ε n N ≤ b.count s N x ∧
      rescues N s ≤ ⌈(5*ε/log 2)*N⌉₊ := by
  obtain ⟨N₀,hN₀⟩ := b.uniform hu hε
  have hT (a : Option (Fin Q)) : (1-ε)*(Q:ℝ)*rawCount e δ n ≤ (b.digits a).card := by
    cases a with
    | none =>
      rw [he.card, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
    | some i =>
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity : 0 ≤ (Q:ℝ)*rawCount e δ n)
        (by linarith : 1-ε ≤ 1)).trans (by exact_mod_cast hL i)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro x hx
  obtain ⟨s,hv,hf,hr⟩ := select_second b.pos hε.le le_rfl b.valid b.F rescues
    (fun _ => none) (by simp [valid,count]) (by simp [F]) (by simp [rescues])
    (fun _ _ _ _ s hv => b.second_move s hε hεu hd he ht hv) (hN₀ N hN) x hx
  refine ⟨s, second_count hq hv (b.weight_pos s N) (by linarith) ht ?_ ?_,hr⟩
  · rw [← Nat.cast_pow, ← hQ]
    exact b.weight_lower s hεu hT N
  · rw [← hQ]
    exact hf

end Erdos1110.Menu.Bank

/-! The two passes. The second alphabet is obtained by padding the
successful first-pass labels and grouping all first-pass rescues. -/

namespace Erdos1110.Menu
open Finset Price Real Filter

variable {p q A a h H w L t r n x J K T P Q b : ℕ} {s : MenuSeed p q A a t r}
  {D : Finset ℕ} {δ η ε : ℝ}

theorem dense_enough {hQ : 0 < Q} {G : Finset (Fin Q)} (hεu : ε ≤ 1/4)
    (hd : (1-ε)*(Q:ℝ) ≤ G.card) (ht : 2 ≤ T) (he : EvenOn hQ G T D) :
    Q ≤ D.card := by
  rw [he.card]
  have hl : (Q:ℝ) ≤ G.card * (2:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hεu (Nat.cast_nonneg Q), Nat.cast_nonneg (α := ℝ) Q]
  exact (show Q ≤ G.card * 2 by exact_mod_cast hl).trans (Nat.mul_le_mul_left _ ht)

theorem Pool.first_pass (u : Pool s h H w L) (hL : u.D.card = L)
    (hu : UniformTransport (q^w))
    (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hη : 0 < η)
    (hεu : ε ≤ 1/4) (heq : ε = 6*((q^w:ℕ):ℝ)*δ/η)
    (hr : r ∣ H-h) (hJ : r ∣ J) (hcap : u.cap < p^J) :
    let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
    ∀ᶠ n : ℕ in atTop, 0 < n → 2 ≤ rawCount e δ n →
      firstHeight h H J η n < n*H →
      ∃ (v : Pool s (firstHeight h H J η n) (n*H) (w*n) (L^n))
        (U : Finset (Fin (q^(w*n)))),
        (1-ε)*((q^(w*n):ℕ):ℝ) ≤ U.card ∧
        EvenOn v.bank.pos U (rawCount e δ n) (v.bank.digits none) := by
  have hs (i) : (u.bank.digits i).card = L := by
    cases i with
    | none => exact u.size_none.trans hL
    | some i => exact u.size_some i
  filter_upwards [u.bank.select₁ hu hs hδ hδu hη] with n hn
  intro hn' hT hH
  let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
  let h₁ := firstHeight h H J η n
  obtain ⟨G,hG,hg,hχ⟩ := hn hn'
  rw [← heq] at hg
  have hpos : 0 < q^(w*n) := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  have hP := firstHeight_strict s.hp u.normal.drift H J η hn'
  have hpack (x : ℕ) (hx : x ∈ G) : ∃ χ, rawCount e δ n ≤ u.bank.count χ n x ∧
      Pool.active h H χ n ≤ h₁-J ∧ r ∣ h₁-J-Pool.active h H χ n := by
    obtain ⟨χ,hc,hrχ⟩ := hχ x hx
    refine ⟨χ,hc,?_⟩
    rw [Pool.active_eq χ n u.tall]
    exact first_pad hr hrχ J
  obtain ⟨E,U,hE,_,hU,hB⟩ := u.materialize hn' hP hpos
    (Nat.le_add_left _ _) hJ hcap hG hpack
  have hu' : (1-ε)*((q^(w*n):ℕ):ℝ) ≤ U.card := by
    rw [hU, pow_mul, Nat.cast_pow]
    exact hg
  have hsize : q^(w*n) ≤ E.card := by
    rw [← normalize_card s.ha hP.le hE.width hE.label]
    exact dense_enough hεu hu' hT hB
  obtain ⟨F,hF,hb⟩ := u.extra.group s u.equal hn'
  have hpow : q^(w*n) ≤ L^n := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left u.many n
  exact ⟨⟨E,F,hE,hF,hsize,hpow,hH.le,hb⟩, U, hu', hB⟩

theorem Pool.second_pass (v : Pool s (firstHeight h H J η n) (n*H) (w*n) (L^n))
    (hL : 0 < L) (hu : UniformTransport (q^(w*n)))
    (hδ : 0 < δ) (hε : 0 < ε) (hεu : ε ≤ 1/4)
    (hh : h ≤ H) (hr : r ∣ H-h) (hJ : r ∣ J)
    (hK : r ∣ K) (hcap : v.cap < p^K)
    {U : Finset (Fin (q^(w*n)))} (hd : (1-ε)*((q^(w*n):ℕ):ℝ) ≤ U.card)
    (he : EvenOn v.bank.pos U (rawCount (log ((L:ℝ)/((q^w:ℕ):ℝ))) δ n)
      (v.bank.digits none))
    (hT : 0 < rawCount (log ((L:ℝ)/((q^w:ℕ):ℝ))) δ n) :
    let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
    ∀ᶠ N : ℕ in atTop, 0 < N →
      let h₂ := secondHeight h H J K η ε n N
      ∃ E : Finset ℕ, Physical p q A a h₂ (w*n*N) E ∧
        (∀ d ∈ E, d < p^h₂) ∧ Balanced A (q^(w*n*N)) (macroCount e δ ε n N) (p^h₂*a) E := by
  have hq := Nat.zero_lt_of_lt s.hq
  let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
  have hres (i : Fin (q^(w*n))) :
      q^(w*n) * rawCount e δ n ≤ (v.bank.digits (some i)).card := by
    rw [show (v.bank.digits (some i)).card = L^n from v.size_some i, pow_mul]
    exact rawCount_le hL (Nat.pow_pos hq) hδ.le n
  filter_upwards [v.bank.select₂ hu (Nat.pow_pos hq) (pow_mul q w n)
    hε hεu hd he hT hres] with N hN
  intro hN'
  let h₁ := firstHeight h H J η n
  let h₂ := secondHeight h H J K η ε n N
  let G := range ((q^(w*n))^N)
  have hP : q^(w*n*N) < p^h₂ := by
    rw [pow_mul q (w*n) N]
    refine (pow_lt_pow_left₀ v.normal.drift (Nat.zero_le _) hN'.ne').trans_le ?_
    rw [← pow_mul p, mul_comm (firstHeight _ _ _ _ _)]
    exact Nat.pow_le_pow_right s.hp.le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hpack (x : ℕ) (hx : x ∈ G) : ∃ χ, macroCount e δ ε n N ≤ v.bank.count χ N x ∧
      Pool.active h₁ (n*H) χ N ≤ h₂-K ∧ r ∣ h₂-K-Pool.active h₁ (n*H) χ N := by
    obtain ⟨χ,hc,hrχ⟩ := hN x (mem_range.mp hx)
    refine ⟨χ,hc,?_⟩
    rw [Pool.active_eq χ N v.tall]
    exact second_pad hh hr hJ hrχ K η n
  obtain ⟨E,V,hE,hbound,hV,hB⟩ := v.materialize hN' hP (Nat.pow_pos hq)
    (Nat.le_add_left _ _) hK hcap (Subset.refl G) hpack
  refine ⟨E,hE,hbound,even_full s.ha (Nat.zero_lt_of_lt s.hA) hP.le hE.width
    (Nat.pow_pos hq) hE.label ?_ hB⟩
  simpa only [G, card_range, ← pow_mul] using hV

/-- A menu with strict price yields arbitrarily large balanced menus, with
arbitrary fixed additive slack in both the drift and the log count. -/
theorem core_menus (s : MenuSeed p q A a t r) {c : ℝ} (hc : 0 < c)
    (hs : StrictMenu p q c) (hu : ∀ w : ℕ, 0 < w → UniformTransport (q^w)) :
    CoreMenus p q A a c := by
  obtain ⟨h,w,D,hh,hw,ht,hd,hL,he⟩ := normal s hs
  have hq := Nat.zero_lt_of_lt s.hq
  have hQ : 0 < q^w := Nat.pow_pos hq
  have hl := hQ.trans hL
  obtain ⟨H,E,hh',hr,hE,hB⟩ := rescue s hh hw ht hd.drift hl
  let u : Pool s h H w D.card := ⟨D,E,hd,hE,hL.le,hL.le,hh'.le,hB⟩
  obtain ⟨J,hJ,hcap⟩ := cap_columns s.hp s.hr u.cap
  rw [← Real.log_div (by exact_mod_cast hl.ne' : (D.card:ℝ) ≠ 0)
    (by exact_mod_cast hQ.ne' : ((q^w:ℕ):ℝ) ≠ 0)] at he
  intro B
  obtain ⟨δ,η,ε,hδ,hδu,hη,_,hε,hεu,heq,hn⟩ :=
    height_budget s.hp hq hd.drift hh' hc he J B
  have hp := u.first_pass rfl (hu _ hw) hδ hδu hη hεu heq hr hJ hcap
  obtain ⟨n,⟨hn',hT,h₁,_,hN⟩,hn₁⟩ := (hn.and hp).exists
  obtain ⟨v,U,hU,hb⟩ := hn₁ hn' hT h₁
  obtain ⟨K,hK,hcap'⟩ := cap_columns s.hp s.hr v.cap
  have hw' := Nat.mul_pos hw hn'
  have hv := v.second_pass hl (hu _ hw') hδ hε hεu hh'.le hr hJ hK hcap'
    hU hb (lt_of_lt_of_le (by decide : 0 < 2) hT)
  obtain ⟨N,⟨hN',hk,hdr,hcost⟩,hN₁⟩ := ((hN K).and hv).exists
  obtain ⟨F,hF,hcF,hbal⟩ := hN₁ hN'
  exact ⟨_,_,_,F,Nat.mul_pos hw' hN',hk,hF,hcF,hbal,hdr,hcost⟩

end Erdos1110.Menu

end MenuSelect

section ExtraMenuSeeds

/-!
# Seed alphabets for the pairs {2,5}, {2,7} and {3,4}

The index of a covering power is supplied explicitly. The finite tests
check only these witnesses. The two terminal digits are assembled by
the same box join used for arbitrary words.
-/

namespace Erdos1110

namespace ExtraSeed

variable {p q h w A B r g i j k f n : ℕ}

theorem coverBy (index : ℕ → ℕ)
    (ok : ∀ x : Fin B, index x.val < r ∧
      p ^ (index x.val) ≡ 1 + A * x.val [MOD A * B]) :
    ∀ x : Fin B, ∃ y : Fin r, p ^ y.val ≡ 1 + A * x.val [MOD A * B] :=
  fun x => ⟨⟨index x.val, (ok x).1⟩, (ok x).2⟩

theorem lead (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hg : g < h) (hj : 0 < j) (hw : j ≤ w)
    (tail : BoxRep p q g (w-j) n) : BoxRep p q h w (p^g + q^j * n) := by
  have head : BoxRep p q 1 j 1 := (BoxRep.one p q).mono le_rfl hj
  simpa only [mul_one] using
    (head.join tail hp hq hc).mono (h' := h) (w' := w) (by omega) (by omega)

theorem two (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hi : i < g) (hg : g < h) (hj : 0 < j) (hw : j < w) :
    BoxRep p q h w (p^g + q^j * p^i) := by
  refine lead hp hq hc hg hj hw.le ?_
  simpa only [pow_zero, mul_one] using
    BoxRep.single (p := p) (q := q) hi (show 0 < w - j by omega)

theorem three (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hf : f < i) (hi : i < g) (hg : g < h) (hj : 0 < j) (hk : 0 < k)
    (hw : j + k < w) :
    BoxRep p q h w (p^g + q^j * (p^i + q^k * p^f)) :=
  lead hp hq hc hg hj (by omega) (two hp hq hc hf hi hk (by omega))

end ExtraSeed

open ExtraSeed

/-- The terminal digits are 456 and 3581. -/
theorem seed25 : MenuSeed 2 5 5 3 2 100 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 4 * ((2*j + 20*j*(j-1)) % 25)) (by decide), ?_⟩
  refine ⟨456, by decide, ?_, ?_⟩
  · refine two (g := 8) (i := 3) (j := 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine three (g := 8) (i := 7) (f := 0) (j := 2) (k := 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- The terminal digits are 1 and 65. -/
theorem seed52 : MenuSeed 5 2 4 1 2 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, coverBy id (by decide), ?_⟩
  refine ⟨1, by decide, (BoxRep.one 5 2).mono (by decide) (by decide), ?_⟩
  refine two (g := 2) (i := 1) (j := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- The terminal digits are 176 and 519. -/
theorem seed27 : MenuSeed 2 7 7 4 1 21 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 3*j) (by decide), ?_⟩
  refine ⟨176, by decide, ?_, ?_⟩
  · refine two (g := 6) (i := 4) (j := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine two (g := 9) (i := 0) (j := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- The terminal digits are 1 and 4097. -/
theorem seed72 : MenuSeed 7 2 16 7 4 32 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 2 * ((11*j) % 16)) (by decide), ?_⟩
  refine ⟨1, by decide, (BoxRep.one 7 2).mono (by decide) (by decide), ?_⟩
  refine three (g := 4) (i := 2) (f := 0) (j := 5) (k := 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- The terminal digits are 793 and 33561. -/
theorem seed34 : MenuSeed 3 4 8 3 3 128 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    coverBy (fun j => 2 * ((j + 12*j*(j-1)) % 64)) (by decide), ?_⟩
  refine ⟨793, by decide, ?_, ?_⟩
  · refine two (g := 6) (i := 0) (j := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine three (g := 6) (i := 4) (f := 3) (j := 3) (k := 2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- The terminal digits are 1 and 28. -/
theorem seed43 : MenuSeed 4 3 3 1 1 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, coverBy id (by decide), ?_⟩
  refine ⟨1, by decide, (BoxRep.one 4 3).mono (by decide) (by decide), ?_⟩
  refine two (g := 2) (i := 1) (j := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

end Erdos1110

end ExtraMenuSeeds
