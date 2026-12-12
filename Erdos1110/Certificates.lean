module

public import Erdos1110.Residues
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section PriceCheck

/-!
# An aligned price certificate

A state is (e,t) with e the current digit, already aligned to 0 or 1,
and t the remaining preview modulo M. A 1 may receive an extra gap.
The proposed first gap for the next digit is determined modulo q.
Both alignment conditions are tested on every lift.
-/

namespace Erdos1110.Price

structure Table where
  p : Nat
  q : Nat
  M : Nat
  S : Nat
  Z : Nat
  R : Nat
  b : Nat
  d : Nat
  period : Nat
  initials : Nat
  potentialWord : Nat → Nat
  policyWord : Nat → Nat

namespace Table

def digit (a : Nat) : Nat := if Nat.beq a 0 then 0 else 1

def capacity : Nat := 1048576

/-- Unsigned 20-bit entries, first digit 0 then digit 1. -/
def v (T : Table) (e t : Nat) : Nat :=
  let i := Nat.add (Nat.mul e T.M) t
  Nat.mod (Nat.shiftRight (T.potentialWord i) (Nat.mul 20 (Nat.mod i 1024))) capacity

/-- Two bits per lift encode the number of extra periods. -/
def extra (T : Table) (e y : Nat) : Nat :=
  let k := Nat.mod (Nat.shiftRight (T.policyWord y) (Nat.mul 2 (Nat.mod y 8192))) 4
  if Nat.beq e 0 then 0 else Nat.mod (Nat.mul T.period k) 32

def first (T : Table) (z : Nat) : Nat :=
  Nat.mod (Nat.shiftRight T.initials (Nat.mul 3 (Nat.mod z T.q))) 8

def pay (T : Table) (e y : Nat) : Nat :=
  let a := T.extra e y
  let t := Nat.mul (Nat.pow T.p a) (Nat.add e (Nat.mul T.q y))
  let z := Nat.div t T.q
  let g := T.first z
  let u := Nat.mul (Nat.pow T.p g) z
  if Nat.beq (Nat.mod t T.q) e && Nat.beq (Nat.mod u T.q) (digit g) then
    Nat.mul (Nat.div (Nat.mul T.S (Nat.pow T.Z (Nat.add a g))) (Nat.pow T.S (Nat.add a g)))
      (T.v (digit g) (Nat.mod (Nat.div u T.q) T.M))
  else 0

def total (T : Table) (e x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (T.total e x j) (T.pay e (Nat.add x (Nat.mul j T.M)))

def compute (T : Table) (s : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => Nat.ble (Nat.mul T.R (T.v 0 (Nat.add s i))) (T.total 0 (Nat.add s i) T.q)
      && Nat.ble (Nat.mul T.R (T.v 1 (Nat.add s i))) (T.total 1 (Nat.add s i) T.q)
      && T.compute s i

def Block (T : Table) (s n : Nat) : Prop :=
  ∀ x : Nat, s ≤ x → x < s + n → ∀ e ≤ 1, T.R * T.v e x ≤ T.total e x T.q

theorem block_of_compute {T : Table} {s n : Nat} (h : T.compute s n = true) :
    T.Block s n := by
  induction n with
  | zero => intro x hx hy; omega
  | succ n ih =>
    rw [compute, Bool.and_eq_true, Bool.and_eq_true] at h
    intro x h₁ h₂
    by_cases he : x = s + n
    · subst x
      intro e hₑ
      rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
      · exact Nat.le_of_ble_eq_true h.1.1
      · exact Nat.le_of_ble_eq_true h.1.2
    · exact ih h.2 x h₁ (by omega)

theorem Block.append {T : Table} {s a b : Nat} (ha : T.Block s a)
    (hb : T.Block (s+a) b) : T.Block s (a+b) := by
  intro x h₁ h₂
  by_cases h : x < s+a
  · exact ha x h₁ h
  · exact hb x (by omega) (by omega)

structure Valid (T : Table) : Prop where
  hp : 1 < T.p
  hq : 1 < T.q
  cop : Nat.gcd T.p T.q = 1
  hM : 0 < T.M
  hS : 0 < T.S
  hZ : 0 < T.Z
  hZS : T.Z ≤ T.S
  hR : 0 < T.R
  hb : 0 < T.b
  hbd : T.b < T.d
  hv : 0 < T.v 0 0
  tilt : T.Z ^ T.d * T.p ^ (T.d - T.b) ≤ T.S ^ T.d
  growth : T.q ^ T.b * T.S ^ T.d < T.R ^ T.d
  rows : T.Block 0 T.M

end Table
end Erdos1110.Price

end PriceCheck

section PriceProjection

/-!
# Projecting aligned certificates to distinct source labels

Before each step a gap g has already aligned the low digit of p^g x.
The remaining preview y is read modulo M. Unrevealed digits of x
give all q lifts of y once each. The extra gap a extends the current
digit. The next forced gap k is charged in advance.
-/

open Finset
open scoped Classical

namespace Erdos1110.Price

private lemma projection_blocks (n b : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (n*b), f x) = ∑ i ∈ range n, ∑ j ∈ range b, f (j+i*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [add_comm])

private lemma projection_affine {m h : ℕ} (hm : 0 < m) (hc : h.Coprime m)
    (a : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range m, f ((a+h*j)%m)) = ∑ j ∈ range m, f j := by
  let g (j : ℕ) := (a+h*j)%m
  have inj : Set.InjOn g (range m : Set ℕ) := by
    intro i hi j hj e
    have e' : a+h*i ≡ a+h*j [MOD m] := e
    have hh := Nat.ModEq.cancel_left_of_coprime hc.symm (e'.add_left_cancel' a)
    exact hh.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have eq : (range m).image g = range m := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hm)
    · rw [card_image_of_injOn inj]
  exact (sum_image (f := f) inj).symm.trans (by rw [eq])

namespace Table

variable {T : Table}

noncomputable def tilt (T : Table) : ℝ := T.Z / (T.S : ℝ)
noncomputable def rate (T : Table) : ℝ := T.R / (T.S : ℝ)

def N (T : Table) : ℕ := capacity * (T.q*T.M)

def Feasible (T : Table) (n w x : ℕ) : Prop :=
  ∃ d : ℕ, BoxRep T.p T.q w n d ∧ T.p^w * x ≡ d [MOD T.q^n]

noncomputable def term (T : Table) (n x w : ℕ) : ℝ :=
  if T.Feasible n w x then T.tilt ^ w else 0

noncomputable def weight (T : Table) (n x : ℕ) : ℝ :=
  ∑ w ∈ range (255*n+1), T.term n x w

noncomputable def credit (T : Table) (e y : ℕ) : ℝ :=
  (T.pay e (y % (T.q*T.M)) : ℝ) / T.S

lemma tilt_nonneg (T : Table) : 0 ≤ T.tilt := by unfold tilt; positivity
lemma rate_nonneg (T : Table) : 0 ≤ T.rate := by unfold rate; positivity

lemma digit_le (g : ℕ) : digit g ≤ 1 := by unfold digit; split <;> omega

lemma tilt_le (ht : T.Valid) : T.tilt ≤ 1 :=
  (div_le_one (by exact_mod_cast ht.hS : 0 < (T.S:ℝ))).mpr (by exact_mod_cast ht.hZS)

lemma term_nonneg (T : Table) (n x w : ℕ) : 0 ≤ T.term n x w := by
  unfold term
  split
  · exact pow_nonneg T.tilt_nonneg _
  · exact le_rfl

lemma weight_nonneg (T : Table) (n x : ℕ) : 0 ≤ T.weight n x :=
  sum_nonneg fun _ _ => T.term_nonneg _ _ _

lemma weight_zero (T : Table) (x : ℕ) : T.weight 0 x = 1 := by
  have hf : T.Feasible 0 0 x := ⟨0, BoxRep.zero _ _ _ _, by simp [Nat.modEq_one]⟩
  simp [weight, term, hf]

lemma weight_periodic {n x y : ℕ} (h : x ≡ y [MOD T.q^n]) :
    T.weight n x = T.weight n y := by
  unfold weight
  refine sum_congr rfl fun w _ => ?_
  have e : T.Feasible n w x ↔ T.Feasible n w y := by
    constructor
    · rintro ⟨d, hd, he⟩
      exact ⟨d, hd, (h.symm.mul_left _).trans he⟩
    · rintro ⟨d, hd, he⟩
      exact ⟨d, hd, (h.mul_left _).trans he⟩
  simp only [term, e]

lemma feasible_step (ht : T.Valid) {n w x g : ℕ}
    (leg : T.p^g*x % T.q = digit g)
    (h : T.Feasible n w (T.p^g*x/T.q)) :
    T.Feasible (n+1) (g+w) x := by
  obtain ⟨d, hd, he⟩ := h
  have f : BoxRep T.p T.q g 1 (digit g) := by
    by_cases hg : g = 0
    · subst g; exact BoxRep.zero _ _ _ _
    · have e : digit g = 1 := by simp [digit, hg]
      rw [e]
      exact (BoxRep.one _ _).mono (by omega) le_rfl
  refine ⟨T.p^w * digit g + T.q*d, ?_, ?_⟩
  · simpa only [pow_one, Nat.add_comm 1 n] using f.join hd ht.hp ht.hq ht.cop
  · have e := Nat.mod_add_div (T.p^g*x) T.q
    rw [leg] at e
    rw [pow_succ', pow_add, mul_comm (T.p^g), mul_assoc, ← e, mul_add,
      mul_left_comm (T.p^w) T.q]
    exact (he.mul_left' T.q).add_left _

lemma weight_step (ht : T.Valid) {n x g : ℕ} (hg : g ≤ 255)
    (leg : T.p^g*x % T.q = digit g) :
    T.tilt ^ g * T.weight n (T.p^g*x/T.q) ≤ T.weight (n+1) x := by
  unfold weight
  rw [mul_sum]
  calc
    _ ≤ ∑ w ∈ range (255*n+1), T.term (n+1) x (g+w) := by
      refine sum_le_sum fun w _ => ?_
      by_cases h : T.Feasible n w (T.p^g*x/T.q)
      · rw [term, ite_eq_left h, term, ite_eq_left (feasible_step ht leg h), pow_add]
      · rw [term, ite_eq_right h, mul_zero]
        exact T.term_nonneg _ _ _
    _ ≤ ∑ w ∈ range (g+(255*n+1)), T.term (n+1) x w := by
      rw [sum_range_add _ g (255*n+1)]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => T.term_nonneg _ _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => T.term_nonneg _ _ _)

lemma total_sum (T : Table) (e x n : ℕ) :
    T.total e x n = ∑ j ∈ range n, T.pay e (x+j*T.M) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]; rfl

lemma sum_credit (ht : T.Valid) (g x h : ℕ) (hc : h.Coprime T.q) :
    T.rate * T.v (digit g) (x%T.M) ≤ ∑ i ∈ range T.q, T.credit (digit g) (x+T.M*h*i) := by
  have hq : 0 < T.q := Nat.zero_lt_of_lt ht.hq
  have e (i : ℕ) : (x+T.M*h*i)%(T.q*T.M) = x%T.M + ((x/T.M+h*i)%T.q)*T.M := by
    refine Nat.ModEq.eq_of_lt_of_lt ?_ (Nat.mod_lt _ (Nat.mul_pos hq ht.hM)) ?_
    · apply (Nat.mod_modEq _ _).trans
      have a := (Nat.mod_modEq (x/T.M+h*i) T.q).symm.mul_right' T.M
      have b : x+T.M*h*i = x%T.M + (x/T.M+h*i)*T.M := by
        calc
          _ = (x%T.M + T.M*(x/T.M)) + T.M*h*i := by rw [Nat.mod_add_div]
          _ = _ := by ring
      rw [b]
      exact a.add_left _
    · calc
        _ < T.M + ((x/T.M+h*i)%T.q)*T.M :=
          Nat.add_lt_add_right (Nat.mod_lt _ ht.hM) _
        _ = ((x/T.M+h*i)%T.q+1)*T.M := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt _ hq)
  unfold credit rate
  simp_rw [e]
  rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg T.S))
  rw [projection_affine hq hc (x/T.M) (fun j => (T.pay (digit g) (x%T.M+j*T.M) : ℝ))]
  have hb := ht.rows (x%T.M) (Nat.zero_le _) (by simpa using Nat.mod_lt x ht.hM) _ (digit_le g)
  rw [total_sum] at hb
  exact_mod_cast hb

lemma div_congr {p m x y : ℕ} (h : x ≡ y [MOD p*m]) : x/p ≡ y/p [MOD m] := by
  unfold Nat.ModEq
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self _ p m]
  exact congrArg (· / p) h

lemma credit_choice (ht : T.Valid) (g y : ℕ) :
    T.credit (digit g) y = 0 ∨ ∃ a ≤ 31, ∃ k ≤ 7,
      let t := T.p^a * (digit g + T.q*y)
      let u := T.p^k * (t/T.q)
      t % T.q = digit (g+a) ∧ u % T.q = digit k ∧
      T.credit (digit g) y ≤ T.tilt ^ (a+k) * T.v (digit k) ((u/T.q)%T.M) := by
  let w := y % (T.q*T.M)
  let a := T.extra (digit g) w
  let t := T.p^a * (digit g + T.q*y)
  let t₀ := T.p^a * (digit g + T.q*w)
  let k := T.first (t₀/T.q)
  let u := T.p^k * (t/T.q)
  let u₀ := T.p^k * (t₀/T.q)
  have ht₀ : t₀ ≡ t [MOD T.q*(T.q*T.M)] :=
    (((Nat.mod_modEq _ _).mul_left' T.q).add_left _).mul_left _
  have hu₀ : u₀ ≡ u [MOD T.q*T.M] := (div_congr ht₀).mul_left _
  have hpay : T.pay (digit g) w =
      if Nat.beq (t₀%T.q) (digit g) && Nat.beq (u₀%T.q) (digit k) then
        (T.S*T.Z^(a+k)/T.S^(a+k)) * T.v (digit k) ((u₀/T.q)%T.M)
      else 0 := rfl
  by_cases leg : (Nat.beq (t₀%T.q) (digit g) && Nat.beq (u₀%T.q) (digit k)) = true
  · right
    have ha : a ≤ 31 := by
      unfold a extra
      split
      · exact Nat.zero_le _
      · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 32))
    have hd : digit (g+a) = digit g := by
      by_cases h : g = 0
      · subst g; rfl
      · simp [digit, h]
    have he := Bool.and_eq_true _ _ |>.mp leg
    refine ⟨a, ha, k, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 8)), ?_, ?_, ?_⟩
    · rw [hd]
      exact (show t%T.q = t₀%T.q from ht₀.symm.of_mul_right _).trans
        (Nat.eq_of_beq_eq_true he.1)
    · exact (show u%T.q = u₀%T.q from hu₀.symm.of_mul_right _).trans
        (Nat.eq_of_beq_eq_true he.2)
    have hs : 0 < (T.S : ℝ) := by exact_mod_cast ht.hS
    have hf : ((T.S*T.Z^(a+k)/T.S^(a+k) : ℕ) : ℝ) ≤
        (T.S:ℝ)*T.Z^(a+k)/T.S^(a+k) := by
      rw [le_div_iff₀ (pow_pos hs _)]
      exact_mod_cast Nat.div_mul_le_self (T.S*T.Z^(a+k)) (T.S^(a+k))
    change (T.pay (digit g) w : ℝ) / T.S ≤ _
    rw [hpay, ite_eq_left leg, Nat.cast_mul, show (u₀/T.q)%T.M = (u/T.q)%T.M from div_congr hu₀]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
      hs.le).trans ?_
    unfold tilt
    rw [div_pow]
    apply le_of_eq
    field_simp
    rfl
  · left
    unfold credit
    rw [hpay, ite_eq_right leg, Nat.cast_zero, zero_div]

/-- Charge the initial gap g on entry. Each step pays a further gap a
and the next entry gap k. Only g+a belongs to the current rectangle. -/
lemma progression (ht : T.Valid) (n x h g : ℕ) (hc : h.Coprime T.q) (hg : g ≤ 7)
    (leg : T.p^g*x % T.q = digit g) :
    T.rate^n * (T.tilt^g * T.v (digit g) ((T.p^g*x/T.q)%T.M)) ≤
      capacity * ∑ i ∈ range (T.q^n), T.weight n (x+(T.q*T.M)*h*i) := by
  have hq := Nat.zero_lt_of_lt ht.hq
  have hm : 0 ≤ (capacity:ℝ) := Nat.cast_nonneg _
  induction n generalizing x h g with
  | zero =>
    simp only [pow_zero, range_one, sum_singleton, weight_zero, one_mul, mul_one]
    refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ T.tilt_nonneg
      (tilt_le ht))).trans ?_
    exact_mod_cast (show T.v (digit g) ((T.p^g*x/T.q)%T.M) ≤ capacity from
      (Nat.mod_lt _ (by decide : 0 < capacity)).le)
  | succ n ih =>
    let Y := T.p^g*x/T.q
    have moving (g : ℕ) := ((show T.p.Coprime T.q from ht.cop).pow_left g).mul_left hc
    rw [pow_succ T.q n, projection_blocks, sum_comm, mul_sum]
    have splitL : T.rate^(n+1) * (T.tilt^g * T.v (digit g) (Y%T.M)) =
        (T.rate^n * T.tilt^g) * (T.rate * T.v (digit g) (Y%T.M)) := by rw [pow_succ]; ring
    rw [splitL]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_credit ht g Y (T.p^g*h) (moving g))
      (mul_nonneg (pow_nonneg T.rate_nonneg _) (pow_nonneg T.tilt_nonneg _)))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    let X := x+(T.q*T.M)*h*i
    let y := Y+T.M*(T.p^g*h)*i
    rcases credit_choice ht g y with he | ⟨a, ha, k, hk, hc₁, hc₂, hc₃⟩
    · rw [show T.credit (digit g) (Y+T.M*(T.p^g*h)*i) = 0 from he, mul_zero]
      exact mul_nonneg hm (sum_nonneg fun _ _ => T.weight_nonneg _ _)
    have he : T.p^a*(digit g + T.q*y) = T.p^(g+a)*X := by
      have hl : digit g + T.q*Y = T.p^g*x := by
        rw [← leg]; exact Nat.mod_add_div _ _
      unfold X y
      rw [mul_add T.q Y, ← add_assoc, hl, pow_add]
      ring
    rw [he] at hc₁ hc₂ hc₃
    let z := T.p^(g+a)*X/T.q
    calc
      _ ≤ T.rate^n * T.tilt^g * (T.tilt^(a+k) * T.v (digit k) ((T.p^k*z/T.q)%T.M)) :=
        mul_le_mul_of_nonneg_left hc₃
          (mul_nonneg (pow_nonneg T.rate_nonneg _) (pow_nonneg T.tilt_nonneg _))
      _ = T.tilt^(g+a) * (T.rate^n * (T.tilt^k * T.v (digit k) ((T.p^k*z/T.q)%T.M))) := by
        rw [pow_add, pow_add]; ring
      _ ≤ T.tilt^(g+a) * (capacity * ∑ j ∈ range (T.q^n),
          T.weight n (z+(T.q*T.M)*(T.p^(g+a)*h)*j)) :=
        mul_le_mul_of_nonneg_left (ih z _ k (moving _) hk hc₂)
          (pow_nonneg T.tilt_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm, mul_sum]
        apply mul_le_mul_of_nonneg_left _ hm
        refine sum_le_sum fun j _ => ?_
        have eq : T.p^(g+a) * (x+(T.q*T.M)*h*(i+j*T.q)) =
            T.p^(g+a)*X + T.q*((T.q*T.M)*(T.p^(g+a)*h)*j) := by
          unfold X
          ring
        have hl : T.p^(g+a) * (x+(T.q*T.M)*h*(i+j*T.q)) % T.q = digit (g+a) := by
          rw [eq, Nat.add_mul_mod_self_left, hc₁]
        have step := weight_step (n := n) ht (by omega : g+a ≤ 255) hl
        rw [eq, Nat.add_mul_div_left _ _ hq] at step
        exact step

/-- The single aligned start x=0 suffices. Its progression lies in a
fixed number of complete periods. -/
theorem pressure (ht : T.Valid) (n : ℕ) :
    T.rate^n ≤ (T.N : ℝ) * ∑ j ∈ range (T.q^n), T.weight n j := by
  have h := progression ht n 0 1 0 (Nat.coprime_one_left _) (by decide) (by simp [digit])
  simp only [pow_zero, mul_zero, Nat.zero_div, Nat.zero_mod, digit, one_mul, mul_one,
    zero_add] at h
  have hi : 1 ≤ (T.v 0 0 : ℝ) := by exact_mod_cast ht.hv
  have hp : 0 < T.q*T.M := Nat.mul_pos (Nat.zero_lt_of_lt ht.hq) ht.hM
  calc
    _ ≤ T.rate^n * T.v 0 0 :=
      le_mul_of_one_le_right (pow_nonneg T.rate_nonneg _) hi
    _ ≤ capacity * ∑ i ∈ range (T.q^n), T.weight n ((T.q*T.M)*i) := h
    _ ≤ capacity * ∑ j ∈ range (T.q^n*(T.q*T.M)), T.weight n j := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [projection_blocks]
      apply sum_le_sum
      intro i hi
      rw [mul_comm (T.q*T.M) i]
      simpa only [zero_add] using single_le_sum (f := fun j => T.weight n (j+i*(T.q*T.M)))
        (fun _ _ => T.weight_nonneg _ _) (mem_range.mpr hp)
    _ = capacity * ∑ _i ∈ range (T.q*T.M), ∑ j ∈ range (T.q^n), T.weight n j := by
      rw [mul_comm (T.q^n), projection_blocks]
      apply congrArg ((capacity:ℝ) * ·)
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => weight_periodic ?_
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_right]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, N, Nat.cast_mul capacity, mul_assoc]

end Table
end Erdos1110.Price

end PriceProjection

section PriceMenu

/-!
# From pressure to a finite physical menu

A fixed height slice with only L original labels contributes L z^w.
For every height, even above the critical slope, a failure to obtain
the menu bounds this by the same exponential. There are only 255n+1
slices. Bernoulli's inequality squared suffices for the contradiction.
-/

open Finset Real
open scoped Classical

namespace Erdos1110.Price

private lemma beats_linear (N : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ n : ℕ, (N : ℝ) * (255 * (n : ℝ) + 1) < r^n := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((N:ℝ)*511 / (r-1)^2 + 1)
  have hr' : 0 < r - 1 := by linarith
  have hl : (1:ℝ) ≤ m := by
    have hn : 0 ≤ (N:ℝ)*511 / (r-1)^2 := by positivity
    linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hb : (N:ℝ)*511 < m * (r-1)^2 :=
    (div_lt_iff₀ (by positivity : 0 < (r-1)^2)).mp (by linarith)
  have hc : (m:ℝ)*(r-1) ≤ r^m := by
    linarith [one_add_mul_sub_le_pow (by linarith : -1 ≤ r) m]
  refine ⟨m*2, ?_⟩
  rw [pow_mul, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (N:ℝ) * 511 * m := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith
    _ < ((m:ℝ)*(r-1))^2 := by
      convert mul_lt_mul_of_pos_right hb hm0 using 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2

namespace Table

variable {T : Table}

noncomputable def price (T : Table) : ℝ := T.b / (T.d : ℝ)
noncomputable def base (T : Table) : ℝ := exp (T.price * log T.q)

noncomputable def labels (T : Table) (n w : ℕ) : Finset ℕ :=
  (range (T.q^n)).filter (T.Feasible n w)

lemma price_pos (ht : T.Valid) : 0 < T.price := by
  unfold price
  exact div_pos (by exact_mod_cast ht.hb) (by exact_mod_cast (ht.hb.trans ht.hbd))

lemma price_lt_one (ht : T.Valid) : T.price < 1 :=
  (div_lt_one (by exact_mod_cast (ht.hb.trans ht.hbd) : 0 < (T.d:ℝ))).mpr
    (by exact_mod_cast ht.hbd)

lemma tilt_pos (ht : T.Valid) : 0 < T.tilt :=
  div_pos (by exact_mod_cast ht.hZ) (by exact_mod_cast ht.hS)

lemma base_pos (T : Table) : 0 < T.base := exp_pos _

lemma log_tilt (ht : T.Valid) : log T.tilt ≤ (T.price-1)*log T.p := by
  have hs : 0 < (T.S : ℝ) := by exact_mod_cast ht.hS
  have hp : 0 < (T.p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ht.hp
  have hz := tilt_pos ht
  have hd : 0 < (T.d:ℝ) := by exact_mod_cast ht.hb.trans ht.hbd
  have e : T.tilt^T.d * (T.p : ℝ)^(T.d-T.b) ≤ 1 := by
    unfold tilt
    rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact_mod_cast ht.tilt
  have h := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_one, Nat.cast_sub ht.hbd.le] at h
  unfold price
  rw [div_sub_one hd.ne', div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

lemma base_lt_rate (ht : T.Valid) : T.base < T.rate := by
  have hs : 0 < (T.S : ℝ) := by exact_mod_cast ht.hS
  have hq : 0 < (T.q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ht.hq
  have hd : 0 < (T.d : ℝ) := by exact_mod_cast ht.hb.trans ht.hbd
  have hr : 0 < T.rate := div_pos (by exact_mod_cast ht.hR) hs
  have e : (T.q:ℝ)^T.b < T.rate^T.d := by
    unfold rate
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast ht.growth
  have h := Real.log_lt_log (by positivity) e
  rw [Real.log_pow, Real.log_pow] at h
  rw [← Real.log_lt_log_iff T.base_pos hr]
  unfold base price
  rw [Real.log_exp, div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith

/-- The common rotation by p^w preserves distinctness of labels. -/
lemma labels_to_menu (ht : T.Valid) (n w : ℕ) :
    ∃ D : Finset ℕ, D.card = (T.labels n w).card ∧
      (∀ d ∈ D, BoxRep T.q T.p n w d) ∧ Set.InjOn (fun d => d % T.q^n) (D : Set ℕ) := by
  let L := T.labels n w
  have hex (x : ℕ) : ∃ d, x ∈ L → BoxRep T.p T.q w n d ∧ T.p^w*x ≡ d [MOD T.q^n] := by
    by_cases h : x ∈ L
    · obtain ⟨d, hd⟩ := (mem_filter.mp h).2
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun hx => False.elim (h hx)⟩
  choose f hf using hex
  have inj (x : ℕ) (hx : x ∈ L) (y : ℕ) (hy : y ∈ L)
      (e : f x ≡ f y [MOD T.q^n]) : x = y := by
    have ec := (hf x hx).2.trans (e.trans (hf y hy).2.symm)
    have cop := ((show T.p.Coprime T.q from ht.cop).pow w n).symm
    exact (Nat.ModEq.cancel_left_of_coprime cop ec).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  refine ⟨L.image f, card_image_of_injOn ?_, ?_, ?_⟩
  · intro x hx y hy e
    exact inj x hx y hy (by rw [e])
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    exact (hf x hx).1.swap
  · intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact congrArg f (inj x hx y hy e)

lemma slice_log (ht : T.Valid) (hnm : ¬ StrictMenu T.q T.p T.price)
    (n w : ℕ) (hL : 0 < ((T.labels n w).card : ℝ)) :
    log ((T.labels n w).card : ℝ) ≤
      T.price * log ((T.q^n : ℕ) : ℝ) + (1-T.price) * log ((T.p^w : ℕ) : ℝ) := by
  have hp : 0 < ((T.p^w : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt ht.hp)
  have hq : 0 < ((T.q^n : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt ht.hq)
  have hcard : (T.labels n w).card ≤ T.q^n := by
    unfold labels
    exact (card_filter_le _ _).trans_eq (card_range _)
  have hlq := Real.log_le_log hL (by exact_mod_cast hcard : ((T.labels n w).card : ℝ) ≤
    ((T.q^n : ℕ) : ℝ))
  by_contra! e
  have hqp : log ((T.p^w : ℕ) : ℝ) < log ((T.q^n : ℕ) : ℝ) := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (price_lt_one ht).le)]
  have hpl : log ((T.p^w : ℕ) : ℝ) < log ((T.labels n w).card : ℝ) := by
    linarith [mul_lt_mul_of_pos_left hqp (price_pos ht)]
  have hpow : T.p^w < T.q^n := by exact_mod_cast (Real.log_lt_log_iff hp hq).mp hqp
  obtain ⟨D, hD, hbox, hinj⟩ := labels_to_menu ht n w
  have hsize : T.p^w < D.card := by
    rw [hD]
    exact_mod_cast (Real.log_lt_log_iff hp hL).mp hpl
  apply hnm
  refine ⟨n,w,D,?_,?_,hpow,hbox,hinj,hsize,?_⟩
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hpow
    exact (not_le.mpr hpow) (Nat.pow_pos (Nat.zero_lt_of_lt ht.hp))
  · by_contra! hw
    have hw0 := Nat.eq_zero_of_le_zero hw
    subst w
    rw [pow_zero] at hsize
    have hs : D ⊆ {0} := by
      intro d hd
      obtain ⟨s, hsub, _, rfl⟩ := hbox d hd
      have he : s = ∅ := eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨_,_,_,hj,_⟩ := hsub hx
        omega
      simp [he]
    exact (not_le.mpr hsize) ((card_le_card hs).trans_eq (card_singleton 0))
  · rw [hD]
    linarith

lemma slice_bound (ht : T.Valid) (hnm : ¬ StrictMenu T.q T.p T.price) (n w : ℕ) :
    ((T.labels n w).card : ℝ) * T.tilt^w ≤ T.base^n := by
  have hz := tilt_pos ht
  have hb := T.base_pos
  by_cases h : (T.labels n w).card = 0
  · rw [h, Nat.cast_zero, zero_mul]
    exact pow_nonneg hb.le _
  have hl : 0 < ((T.labels n w).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have e := slice_log ht hnm n w hl
  simp only [Nat.cast_pow, Real.log_pow] at e
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hl.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  unfold base
  rw [Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left (log_tilt ht) (Nat.cast_nonneg w)]

/-- A verified subeigenvector constructs a strict priced menu in the
transposed physical orientation. -/
theorem strict_menu (ht : T.Valid) : StrictMenu T.q T.p T.price := by
  by_contra hnm
  obtain ⟨n, hn⟩ := beats_linear T.N ((one_lt_div T.base_pos).mpr (base_lt_rate ht))
  rw [div_pow, lt_div_iff₀ (pow_pos T.base_pos _)] at hn
  apply (not_le.mpr hn)
  refine (pressure ht n).trans ?_
  unfold weight
  rw [sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T.N)
  calc
    _ ≤ ∑ _w ∈ range (255*n+1), T.base^n := by
      refine sum_le_sum fun w _ => ?_
      unfold term
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact slice_bound ht hnm n w
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; norm_num

end Table
end Erdos1110.Price

end PriceMenu

section PriceData29

/-!
Integer certificate for StrictMenu 9 2 (51 / 80).
The table stores the cost base 2 first and the source base 9 second.
The kernel checks 1458 state inequalities over 13122 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord29 (x : Nat) : Nat :=
  if Nat.ble x 1023 then
    0x361a133b106ca006b4d1e26107aab94139014a70c3a9012f1881010444f00ad9059d11101a1b83021085097430230b865f613cd70a6271e7810b56404017317033085609721436510b27404eb51401b393681fb6d0124a131a51275205d9122fe401b2a0f8cb0463410dbc514b80add904df3132fd0ac1904dfa312ee0b9e40267f19b3b3f89a029f82a7b91e83d0344914e8603a18690576b2931f01a0110905a701480601e4d165b204ef24638410c2932703052980888d1022a055160386e0f8b5144d820fc407d7d01c37343be04cf0024f60765d08ba8ad97102920157e7032ddb120613518012e631cd411e5e06948276ab0a4f304f9924a4b1c4ef0742d26bc20576603f8b1b831210af0261ca445a05a2802296178d4206c0269090482e3edda0e2db01bff09e4201eed198131803f3c22d23ee0040f2033801bb3f316ba0223c212d91b03c51a8610adc4d9c10477328c6027da601aa4142a606f1d0e7a8124761aab900c1b0e6d613a960b2aa0986013a34732d105d466bcf700f2017e5b19b17033dd0f671163700ff5d25bd8346bb0103536858036ab0292a19b3b01fae1b0860555b0eec803bcb04fba13fdc003b918510129bf51aff08f11047a50e11e36ace0db7e088320c8ce02be404ef20619c28a0d0af198705603284021f71fdc42728f0585f0497f1db5a14ed5043fa1677600703037950ea38244f730e5e0dd0505ae733d681c3ea03c412670a19ce73f83b3c3e4277d203cbd090b10e9dc02a7230f60044fe5a58f5251514b6e01307115051d5ae064430907613fdc0e54c0b9ba0f276044724126f0bd8906b1d0a23c09c30228f21f99f69058044401e5e5055ee05fb710a50037a83a76e0103828520017ab374672edba014060b7600bed245ae50e75311ffb114cb10e5c0c3b101ee63167307e300217f51aff17d66064122d7970558d0089b24d16088d83632e0a7420d4f006c1d062263f89a00c53121871e3b72c0730a391099b605d502a14e085a603f690674c12a91fffff1df8626880000003189b3275e0000006179037123f8f840dfe3cb15000000774f07d5100000046ce2ec4851b78181785367f000004e07a123600000002c5009964000000a11e0bcaa000002ec0a05b08000003c20800d25690f305a331ef94000006b3b320ca500000143b608a55636241769c06aa6000003b637038f9000000c53503b5f0000045ae60cf24000000f28f02c07000001de63326d6210b20750851aff000000b7a94d4d700000010e707d520576436d71073f70000027d2419ba9000000d6981702986f902a28204bd0000001b8301a02e000000b1d904eb57fc5f78ea81e19e000000891c16002000000322f20ca5436510493f3fc870000021acb0fd8b0000004c55026e0000000ba275995f0000010a4f018a3000001de8f03449132fc0389b0a237000001dc162670a0000040d500c1822a7b80529d0967700000690570c6da0000017d8d0ec210000063625207fb0000046384015bb000000a11e175890705c08ba74681500000095181fb6e00000033a40c183316b92114101a8d0000009a2c113e5000001d95410e86ad8730578a3632f00000061780258400000131e602296235ee217102a77e000000345c0e4a600000065302670aa445a197599b74c0000026b3124b80000000e9350b048000001c48f3f8f8000003e61904085000002a28201aa356a5706f1d05e2c000005200b02dde00000492760d4f728c60145f701784000001680e0622300000031fb0784e000002a7b90ef5300000732d10101000000034f6016b21566201fad688460000008d1626743000000433901bbf18aaf0d9d5048c7000000d08d3f3b800000083c92641600000316ba210b30000051aff5359f000000f8c9021f7369e3273b506a36000000c17219a810000001efd02dee870560ffa889c59000000ec791ea8b0000012f9406cdb0000019b387fc5f0000029c840382400000058c802a725a47401bf0158c30000040d890cf24000001e03c057990907514be90b38c000005aa530488c0000013fc10bfb00000028c612a685000000a15604264000000f8cb127623f899033392a86f000000222304bec00000018e10b9ba03af7162b5034df000001a694260890000015bcc1de63df18e18aaf0708b0000045ae6400720000016d530089b07d500303c32ad2000000797c189470000002c770cf242d7971f5ca2afe700000369980b3ed000000705d0435200000125f7235ee000002a7b40821800000316ba007a1d332503b6120bb500000c7dcc174fb00000273fb04bd1317032f35305ccc0000050d2d12bd3000000e2a30227800000092bf245d60000051b780462900000198130fbc94d4d6052f32e3170000002e2d3632f000000223f1741919b3a3f89a08edb00000079132aa7d00000140320a6ea68fbd03af81566300000639375e0ce00000111cc02709346bb319c81a3150000001e3c090ca000000132a1743b0eec707e2c1724f000002249e040420000009aac128c70000019473369e300000133b106ca00000018aaf0282a94139014a7077eb0000088101044160000001d2e0edef1b83021085028ba00000865f613cd7000001c8f80b56400000317033085600000436510566d00000023ad38e671fb6d0124a1180e0000005d91210b30000000c7e0293110a4f514b806dbd00000132fd0a96f00000312ee066810000019b3b3f89a000002a7b91e83d0000013f4b0181a690576b2930b7ef00000054aa13fda0000002bab0450e4638410c2932703000000888d1022a000000386e0f8b50000020fc407d7d00000343be027d70000003b0d0135aad97102920148b000000b1206132fe0000031cd411c2706178276ab05e7e0000024a4b1864c0000008bf305766000001b831210af00000a445a02e2f000001221c1e874267420482e3edda0000001acf07224000000369213d683c20723ee0023eb000001bb3f316ba00000212d90f90d51a8610a504d73a0000028c602696a000000709f00ee80b9b8120081aab9000000e6d613a96000000547d132fe732d105d4669d4f0000017e5b19b17000000f671163700000025bd8346bb000003685800e3a0000019b3b009b80cf220555b0eec80000004fba13fdc0000017bc20f85a51aff08f11041db0000036ace0d094000000c8ce02be4000000619c28a0d000008705601ffd000000eec826bc904bd00497f1c80700000043fa1566300000023ec0e1a71de8e30e5e014da0000033d681bf26000002670a19ce73f83b3c3e41fb6e00000090b10e009000000f4b1041b75995f525151296700000114761d5ae0000000b1113fdc0a11c0b9ba03e03000004126f06f47000000a23c09c30000001f99f69058000001e5e50392b0000010a5001bf13a76e010382852000000374672edba000000ae420be5345ae50e7530d7090000010e5c09076000000568e07e300000051aff179f0000002d79700c9d00000247260878a3632e0a7420d24a00000062263f89a00000009d01c5952a2810a39104c57000002a14e07f3900000062f504cf8ff996
  else
    0x1df8626980083333189b3275e0094320ca5047c1404a440dfe3cb15014d20774f0992503fc804c912ee5251b78181785baf3046d44e07a142a901bc002c50099641e8220a11e0bcaa046292ec0a05e0905b6f3e760052f4690f305a331ef94021c16b3b320ca500cdd1825908aa364b1e1769c077830705d3b637038f902e381a01a03b5f0248645ae60d04b01d980f28f0e5b4027091f456326d6210b20750851aff08d330b7a94e1f50125e0eec807d521724f36d710a3640280427d2419ba9041ee0ed60196f986f902a28212ea306ca01b8301a02e0282b2871105037803c578ea81f55a0087f0891c160020433b0b84e20ca5436510493f481330a60521acb1124a036e504c55026e009dd00ba275995f0644c10a4f026600421d1eba80360217d600389b0b02e00f891dc162670a0189b40d5014a332a7b80529d0967708a99690570f454052a617d8d0ec2100fdd63625207fb05b284638410e080181a0a20b1c4c70bff608ba746815033c9095181fb6e00bf5246070f7e73223b21141047c9048a309a2c1277c02a411d9542010fad873058453632f02afe0617803cec0135a13a2a030fd23ae12171030f0100e7a041c30e89203dc3073072670aa445a197599c1050742d26b312507c0143a0e9350b04805aaf1c48f3f8f80309b3e6190416305a1e2a28204acf56af106f1d05f81027845200b0401000f474ba5d1222f28c60145f71216c014f11680e07f6b0117b124b30784e03fc52a7b90ef7e0416e732d106ae300ee80bdbf1200815cfd020ea688460b2c808d16271e3010911e5c205b571920f0d9d50c25c045a90d08d3f3b801eb3083c92641602b0a316ba3690e0115d51aff5359f009b813ef10555b369e3273b507a3b00ca80c17219a810cab5025a608b8b870560ffa889c59088320ec791ea8b0292012f9406cdb0b2b419b387fc5f02b5529c84039280719c06a0004bc45a47401bf0158c3013f640d890cf2400fe31e03c160210907514be911ef70c0085aa530493304594187b30bfb001a7728c612a6850e0090a15609870041b81b03c12f9b3fa5d033392d15505c280222305e94010c70a6030b9ba0522e162b50c12c068011a694260890491e15bcc1e492df18e18aaf1e2140392b45ae64007201bf117ffd010d00d4a503bd535a3301d180797c1a564072df122860d0b72ebf51f5ca2c8ac00e2f369980c229054a60705d0435217dfa125f7235ee00c9d2a7b4083660878a32af20a742d332503b6120bb500b2fc7dcc174fb011c327a9309a9b317032f3531648507bfb50d2d13435046d43cb2f029d602151092bf245d6086c151b78046290371319813116e84ddae052f32e31700d7d02e2d3632f0250903cc717e461b8943f89a0ae77021e9079132aa7d04042140320a6ea68fbd042002caf305b08639375e81100d25111cc05a6c358de319c81d3f30180d01e3c0b4b408abf0f6e21753e0f13707e2c1998702dde2249e04e6900f8509aac128c7035b019473369e3

def policyWord29 (_ : Nat) : Nat :=
  0x10940460010410491020800414811400424450601414030900410410810421011410491010501811012441420010820851021801c944317504240504214110505404104204408110504204140129114200504484150104104110105414114104004210508084110115014208105418190705204540129c1421830441c14010810c950608014148115004240608004950305004104328408200514204144128514100725014144508204a0020400424811500414052440814010801410410440421050420454010911411050500414010410420050840410411410424012840498410500460810440810050410455310951410860440415010410821020841414410500424050801411010400810410440421011510410010901810210460455051820815070800414811540425010820c15031500410810540820850510454012900421010540c140104204a1030841410411400420451401414010501810412840820011921450010500411010540420012410411020911410811400424460801414010500410410410421010410451010501410022401624010420821020441454411540425050411415020440410420540821050420455050801410050508424022420411020441c14410400c24050401411010521410410441864070820454010941420830401c14010410891020810414810400424450800415830500410412840821010420454070a11410050540c140504104200108004248114004240504204140109004904105408200105104500109108110505414200524104a4010800450410440c14850440c9002850042081144182405191045501095141086044042101041042102044041481155042405080141541054041041054081505051041103091042005244145405082042003090141081150042401086041505844041042254182005051045001e940810032560c10010810491420440410811400425050800414010910450810440820011910890010501419010540464050410411020901414411400c24420801414830900410420811421020410450410501411012440654010820421021441c14831540421050420415010740410410940821050510410012921410050510c10020410411020441c14410400c20450400411010900450810540814050520458050951420410440c54010820415020841454430440424050840415230500410412450420010420415010901410050400414052410411020901424811401425050a40424410801410410440820010920c500109114280104014140108204a1410800410811410415052448491418401420810440851050911455010540410420540411010410815010400410811400428450441415411511810410440411050550410430900820210441414450820811030941810810500424050860411070540410810540860070520414412940421210450c140604204a1420400410810510c20450400c140309014904228408210119204900109108114105404610104104110109014148114004a4460801415030501420422800420010410450430550810032440824010810411410641c2481154c465050421415050800410411900821010410454412511420050450414020810495020441410410440c240108014900105014608104408240505204540109414a1420541615010810495020801450811400424050840c15030540420412450820010420450012a01410012501f14452410411020801464811440424050440424011800410410440420010511450030910418050500c140108104a0010840450811450415050440418059500420810400850051820455010941420820441411010410825010441490811401424450801411410500450410440820050550410030800820050440414050820811060601c14811540495450860c15050540410422540820010520454010941421070560c140104104a1420901450811510428050800410030911490410440820051920490010901411050540c200124104110204014208114004244504014140705014a0422400421210820454410541410010441414050820411021441c94810540425010420411010540410410840421050910451012921420050459414012410411020441414410440c24020409411011501460810541814050520454050941411830441c24010810c91020820c54811400465010800415030500410812840821010420454410a014100105514244524104a0020801c1481140042405040

def data29 : Table := ⟨2, 9, 729, 536870912, 417586548, 2178710238, 51, 80, 6, 0x340c170,
  potentialWord29, policyWord29⟩

private theorem part29_0 : data29.Block 0 256 := Table.block_of_compute (by decide +kernel)
private theorem part29_256 : data29.Block 256 256 := Table.block_of_compute (by decide +kernel)
private theorem part29_512 : data29.Block 512 217 := Table.block_of_compute (by decide +kernel)

theorem data29_valid : data29.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append part29_0 (Table.Block.append part29_256 part29_512))

end Erdos1110.Price

end PriceData29

section PriceData92

/-!
Integer certificate for StrictMenu 2 9 (33 / 91).
The table stores the cost base 9 first and the source base 2 second.
The kernel checks 2048 state inequalities over 4096 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord92 (x : Nat) : Nat :=
  if Nat.ble x 1023 then
    0x24a006b601d9a006bf004e904eb5043e201354001720094b001ac0fefb0026b045300122803fcb0018b001e9006c801b3e00454002a2007ae0ff8b0021f00595005f007818011a7014260133c049930020f0021d03d57002be01ccc01179012b901b64003b900508004f2005f8003e2013ee014ca10374004be0062800fc30118e00297006a70163a13f55001900130b004490479d00fb401ded0f932052c4004f700545019bf00361011ed03d6b053820035c0006b047f10041f01ac60043f01f7a013e404e7a0020b005dd00f75008390074b0072b0097d014fb001100065300287025ba01110040ec005711282b0047e006960059c006800f8dd011fd01c9701ae3001a000581004af0135b004c504d810113d40a7b004b20027f03ed903fae006e00088d03ff405469001cd012d900443048ff03d570fefd01a3905a9e00718011a6014270061b004d401b40049ad007c60008601ccb004f703fef0045e052f3012170043e003bc001090046c0479d0066c004c701bee01c04003de00506006d8051c4011c00472900f85102e6006c9004c70071e006310050700ffe048bc01707003c1012bb012d70134c0013e013970121f01f5b00f7d001a0002480072b008ff0036c0482206e90003e0012720054004edf001ec0119003eda12ae6011a50073703fcf00a70005bd008461229000954000550f8dc004590124d005ec01f560142701ee400146001bf0026c00af40121600732007000242200134010a9004a9074d40114b01160007cf40801004590070801426005680110d03efc012220407c001ed0132200658014bd0023204be6009ba10368004a5004cb00fc2012a50118a0076a008b6053240047803d56002b30fe5f00f86044260147e1476c001c8011be04798011cc011610479d0496701428001800073a0046f01b580065f051c503fb800bd2001a500125010bb048010048f008ac0136304e09001ba00f2600f231227403d6c015020134100c2b001c1004310091b001a10122800677015be0483f0017e0085c011bb00922002160468201d06027b300441003fb002690079f004c700ad501d981228d0015e012040058f0f8db001e901a0e01524129ca004f20123c002f4007250135a0128b123e0008a70005600752004ca01281001af074d5047290506d0042100431004d201d6a013160147400fb90408300088001d80064601d5400f27014960052b04bf70015c00fb1011fe0024801472006e703fd0009d1003d10137000fba00907004750fe6000fe506e9f00f1e0066b006bd01bc5010bb011ce00afb072cb0047e004c3007400146f005090464001c4b14bc0004af03d6b01413007b5002870480310282014af000a40130200f740165d00461120b40115100bc900430000a10052e0f93000fc30051f03eb8015d500203006ae0071805171001f30479d00f7602f82004b500157010f20045c012170056804e0d01f4a0013401b8703d5701364004860090e043d30266b0021e001e8002be01368010b7007570491b12426004c80133d0136601c96002a9012820165d418c1011a700f2200947012670080e01e3c3f1a0011720007801d9900f1e03ff2001a3014650149504ea80018f0024e004c501d2504395006b600475040e5002140064c001c404d200020a00a84008e812715004b70049703eb300785014270133b0056f014b80017503d56001c30152c0066b0137d00fba05a2e0019800f3b0058303d6a011a7007b6012b211ca900651011a30072f04c01006c6016390462a4934800658001f70479e0121d0070b0f9310151703eb400104019be001b8049a2004c305540007c201ed20012d0019e00fb1007fc002250050c011f404e1c005cc010ff0029e1228e006d8047f101340020dd004b80023c011a50019403fb8010f6015c204987003d20058b00446015030044001c9603eb30796a003bb0023500760011060047e0123e04d713f2f8001a703ed9006b7024f00088903ff304eb6021c3011bb002960094c0069f0131a014cd0172a00219000eb01426002060094200237049ac0479e0fe750041b0021a0051c01564010cc011a600fb40135800108002e5001e006873006a9024820112405835004ca006d7005090057f047290058c00bb600cd70009f008960049301b1d010a8048bc0051b124a30045900476012260133f011bb0121f021a70f92f0045e0052200547021eb0118a0482103d6b14a7000fba0053e047f1013d100478007ea01f7b0076e000f403fce006300246b00f1e1228f008ee00b69001a900110003e50154c00454006f803ebd0170a00141004c700717123e00056c0f8dc011fd07c0b010aa0046a010bb004f000463007ce04d8205067001a4013190077703faa00121012210085b04256004b100150006990057501000008310fefd01fb20046201144011a7044c000434008b701b7c07fb703d57002b301ccc0102a012b50147d050b5005d40007b047970023e009c7002ab04966047f101e3400074003dd0048801d4901150011be004a600d47001400084c004c8102de007730136200fff13ca800f1e010a3012bb01108015030134000819024ab0010b012580024a03eb7005e80174a003cc0780f00143004e1008fa0080103d57013d10105a020d300f1e011a40073806fb20072901d970081749acc000c00058e0f8dc03ed700fba017140243b0137b000950030b0020f0491a00f7d123e001ccc01e720013b000e3005150168d002920125a0116004e1a0011d006bf008533f19e0136601a8003efd01f400019300453011a700112007c200571049000fefa0013601326004f700fc0001a303fd0011ed049bb0048c00317004ba008e5006440180a03ff1055c50045f006bc011bf04796004b1011910479e07f22001cd007400073a0026903eb301c4b051c60060600108014120042d00b2000477102810f8dd04f170018d0022900538049fb0057a03d6b00798014cd001290052d0044300b6f0070d043d30060a058450021d005190085c005370479e005ad01e9301d07001280123a007180080d0063704e8500909128980064700f7d0120401363006dd03ed9012f90279b001c9005880123c015c8011a704963009c34a02100276013650099b0115900164015ff074d50127800081009ff0082604e120044d3f19f010c301c6700160000c0001d204eb5008dd00f2201358048fd001f7004c4017d201cdd006b70147100722073fc0049e001c30137100363007b9008e70fe610466b001940439b011a50075c00223005a70136604b1700471004ce0048f011ed006ba0030401bdf0594100f23005b203d6c016590047500981048031d9fd0074b0072e013020055a004cd0462a120b5013150007f0479d0045901deb0047f010b8005b50467f000b60020e006ae03d6a0135c002c1002d001fad0041b010c20021d025a6005490123a0035113a71004850024c01b8801106047f10133f01011045f100130011a4001c80139000f2301cee007b713a300015d006aa0133e01c880050901174012820775d002420130e00f4304d7f011bb04d7001d6cfffff
  else
    0x24a011f101d9a019f4004e904eb5043e201354001720094b001ac0fefb0026b045300122803fcb001950118a011ed01b3e0045400475007ae0ff8b0044300fc0005f007818011a7014260133c0694e004ae0116103d570496701ccc01179012b901b64003b9006bf00731005f8003e2013ee014ca1037400684006280f8dd019930029b006a70163a13f55001f503d6c005e90479d00fb401ded0f932052c40052501228019bf015be011ed03d6b0538200789003ba047f10046f01bf80043f01f7a013e404e7a004440060400f7501d980074b011bb0097d014fb004c8006530046b025d601110040ec005711282b011a70135a0059c123e00f8dd011fd01c9701b3b001a000581011c00135b004c504d810113d40a7b004b20131603ed903fae006e00088d03ff405469003df017f700524048ff03d570fefd01a3905a9e00718014720142703fd0004d401b40049ad0133d0017501ccb004f703fef0045e052f3019f5007d5003bc0052d0067e0479d0066c00fb401bee02244005dd00506006d8051c4011c00472900f85102e6006c9004c701205102820050700ffe048bc0203f0041d012bb019ce019c40013e013970121f01f5b00f7d00fc3005b503eb8008ff00f740482206e90004520127200f9a04edf0041d0119003eda12ae6011a50121703fcf04e0d005bd0084612290010d3003d10f8dc00f8603ed9005ec01f560142701ee4001d5010b7007890491b0121603d57007000242200202010a900698074d40114b011c2007cf40801011bb0073c014263f1a00110d03efc012220407c001ed0132203d6c014bd0023204be6009ba10368004a503eda019c3012a50118a0076a008b6053240047803d56005200fe5f00f86044260147e1476c0044801a590479801b83011610479d0496701428001800073a0046f01b580065f051c503fb800bd2003e2011a70133d048010048f008ac013630617b001ba00f2600f231227403d6c01502013410479e00fb40070b01316009630122800677015be0483f0041b00865017f800fc3002160468201d06027b3005dd0042a013e400978004c700ad501d981228d001cf01204007190f8db001e901a0e01d66129ca00f7403fb8002f4015c20135a0128b123e0008a70010f00752004ca03d57001af074d5047290506d004c500665004d204d71013160147400fb904083004590044e006b604eb600f27014960052b04bf703d570131a011fe0165601472006e703fd003fb8003d101370017ca00945004750fe6000fe506e9f00f24010cc0121701bc5010bb011ce00afb072cb0047e006790118a0146f00f1e0464001c4b14bc0004af0472901a1d01200002870480310282016f6000a40130200f740165d00461120b401310014fb00430011bb0055d0f93000fc30051f03eb801a0100203006ae0071805171004580479d00f7604909004b50047803eda01f7b012170056804e0d04e770017901b8703d5701364004860090e043d30266b0021e0045401428013f3010b7007570491b12426004cc0133d0136601c96002a9013060165d418c1011a700f220094704d820080e01e3c3f1a0011720009801d9900f1e03ff2001ed019db0149504ea80022601000007360fefd04395008e000475040e5004600078e0049d04f0a0045903d57008e8127150069b012b503eb3050b5014270133b006d5014b80017503d560073f0152c0066b0137d00fba05a2e0041f017cd03fb803d6a011a7007b60178811ca900651011a30072f04c01006c601bb10462a4934800658015030479e03d7f0070b0f9310151703eb400104019be00439049a2004c305540011bb01ed20013103d5701a9d0105a003e30050c011f404e1c005cc010ff0029e1228e006d8047f101b030f8dc004b800fba011b7021fd03fb8010f6015c204987003d200f7d00446015030044001c9603eb30796a003c0002920472a0192f0047e0123e04d713f2f80045f03ed9006b7041360088903ff30676502617011bb007c20094c049000131a014cd0172a00fba00113014260041f00942003d1049ac0479e0fe75006980048f0067c03ff1010cc011a600fb40187900f23002e50072706991006a9024820112405835005ab03eb300509051c604729006af00bb600cd70011d008960058301b1d010a8048bc00f74124a30065f006d3012260133f011bb0121f021a70f92f0045e00707011a7021eb0118a0482103d6b14a7000fba0479e047f101e9300478007ea01f7b03eb30011003fce006300246b00f1e1228f03d5701488001a900688011fe01d98004540076203ebd0170a001bd004c700717123e00056c0f8dc011fd07c0b010aa0046a010bb074d500463007ce04d8207179003bb01319007b003faa0012101221010fa04256004b100760014950135801000008310fefd022da00f1e01144011a7044c000434008b701b7c07fb703d57007b901ccc0fe61012b50147d050b5007700019204797004be01223002ab04966047f101e34004b40051300fba0235d01150019f50063103d6c001400084c010b7102de007730136200fff13ca800f3d010a3012bb120b5015030134000819024ab0016d012580197c03eb7005e80174a003cc0780f0045f011c7009980080103d57013d10105a020d300f1e011a4011bb06fb20072901d970081749acc003e0047f10f8dc03ed700fba017140243b0137b0011900f230020f0491a00f7d123e001ccc01e720022f0050903eb30168d0049a0125a0116004e1a003ba00717008533f19e0136601a8003efd0266d00719004e9011b701466007c200571049000fefa0013601326006dd00fc0001a303fd0011ed049bb004a4004d00479f00a58006440180a03ff1055c5005fb01302011bf04796004b1011910479e089e4004c501ccc0073a012b903eb301c4b051c60060600123014120061a0135700477102810f8dd04f17010a800f1e00538049fb0057a03d6b00798014cd001b0006b900f740f9320070d043d30060a058450118a011ed00999051730479e005ad01e9301df2001280123a008a60080d0063704e85009091289800f1e00f7d0134801363006dd03ed9012f90279b001c90073103d57015c8011a704963009c34a021002760f8dd0099b01c9700164015ff074d501a910011b009ff0082604e120044d3f19f010c303ed900160004f70049d068ac008dd00f3401358048fd0043400684017d201cdd006b70147100722073fc0049e004d401a2c049ad007b9008e70fe610f8dd001940439b011a500904002230065d0136604b17004710066c047f20144e006ba0054d01bdf0594100f23011c003d6c016590047500a3e048031d9fd0074b0072e01302048bc004cd0462a120b5013150012c0479d0071201deb0047f01844005b50467f00424008ff006ae048220135c011a7002d001fad0041b010c20042f025a600f1e019f50048113a710052e005bd01b8812290047f10133f01011045f1001300124a011a70139000f2301cee007b713a30001b1012b701ccc01c880050901174012820775d00242019ce00f4304d7f011bb04d7001d6cfffff

def policyWord92 (_ : Nat) : Nat :=
  0x1100000054205000110000000500480051024700512045005102040010004400110240041420400005020100152040401100450055200010410004001000040050000000540000015600400004000400510043005100510051020200540014801100000414000001150200001500000001004000550050505104040054040000100004045500000912001000540040011102444001014500512044046000140011024004150040000102440015004000110145005501040041004400540004005000500054008001510004005400100151000500600045005500040044001400110040011500500011020000142010000100401051200448510004004400100002000000542040015100140044801000110245004120440051000400100050001102400110220000050044001520480011014500152044005100040014000000420000005402000155005700550044085100430061005500510204001400048016020001140200401500400014004010010040a01120455011000c0044000010120004041180000115001000050041081102404065004400110044041000040011020005142040000100400415014000110044005425040001000c005000040050005000544090005500000005004000510043006000550051020000400004001102400114204000150201101500101001004400512008505100140054000000

def data92 : Table := ⟨9, 2, 1024, 536870912, 132333973, 690294794, 33, 91, 1, 0x8,
  potentialWord92, policyWord92⟩

private theorem part92_0 : data92.Block 0 256 := Table.block_of_compute (by decide +kernel)
private theorem part92_256 : data92.Block 256 256 := Table.block_of_compute (by decide +kernel)
private theorem part92_512 : data92.Block 512 256 := Table.block_of_compute (by decide +kernel)
private theorem part92_768 : data92.Block 768 256 := Table.block_of_compute (by decide +kernel)

theorem data92_valid : data92.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append (Table.Block.append part92_0 part92_256) (Table.Block.append part92_512 part92_768))

end Erdos1110.Price

end PriceData92

section PriceData35

/-!
Integer certificate for StrictMenu 5 3 (86 / 157).
The table stores the cost base 3 first and the source base 5 second.
The kernel checks 6250 state inequalities over 31250 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord35 (x : Nat) : Nat :=
  if Nat.ble x 3071 then
    if Nat.ble x 1023 then
      0x3c010dbf901cef168650323900ce10a75c01c7d050c009b2f03a470f5a4007520e4d3033e70512f041550036200c49031350147c00a5800cb70ee400123e0512f054e2012c505719061f60380b196d701d030357607f22085fa0d0550112c0dcfd02f63014071698705e6d16866038570082302ce5007be2504e00b1301fdb018b40125c041570d0ec0086405b5a021f923172053c8035ab084b7012e50ff5a009e6007370157a0cfdc0237a0559e010491559900898089bb02565054be053e107ec30dbf7026ae015ee16866014a7029231559e0512f06b5f004613a5290381700d6f0173401e5703169013cb006eb032790042f18a34031b60263700ee3025fb05348012d70183118796081fb085eb1576700e8b04061013a90b867005850040908b8200d450220300daf005fb07f1e02ed2032f807fe700a94034230049a089330173d0149829ca40116f02777232be00c6f058560052e0d1140186c00df5067290142000853022270079000c680073e46c3e037f9037140173e032900595a084410867716b33004ee0200302ff1037d62522c0075303a010213f010372505207ec4085d701a3701e0e00d37002fe05351005d20512f032bc01494058e70298902f19013fd008f505fe7052fe0516f01df6012b63cd7700c7f026a8027c3025fb036380dbf9031650601800ab602a0e04e9f0196a0365d09b3006a0801ed105144088ea012be018cd05e740132239abe02eee08d4b00f64051700566b012370203e051d00109f0cfdc003aa1a9310111c008970203707f22016e8032cb020b41a32d030f60157901ed80076601c7301d1b09d7f00dea00bed03a4f00aed01f8501d82004e90254e020be0409502f8e01ecd2316a037c305525019d10517c0e25f0093300ba50db4501f040a74d0143904eb001b1e00715089dc016b2059c80591d01bf800d450131616982012f2064d8032801559f037180b06003aa225051037c3051f4014aa01997058c4004c72317205872016e303e2702eee0398405959007b601510002fa0ae7700546016090838d00b630384707f22007160328f008ae080720e0130dbf90222c00b715f00600e90007b10533407fe70170906a0a00e4f08389006fe02195024c700e520531300e885ec6d05880035ab03df4016ee058350969e051d0065d500e880d92e01f2f00e6702846037fa017d4034fe0085d02628001ab0e5740db4a0156300f6002f8e0360b1559f0686a09c1d0175101b98053ce013810dc1a0089d234610300a006fc03134004fa025b3032ad00d150276b00cfe06697014b201efb05e6c00e8c196d7018d9013b11152000bfe0353f0d055051840e5490028401f77010c20133a0386f00f0902258036180127b00b1a01190250460212f07e770d0eb05e74064c10856d00dd4053c800eb70ab9b01f06058cc0ff0d0053c060ba012c500bad06542013ff15668033cf0087e0190a005a30e076036a1051f403f49016671783103b8e025c11559d00c2009be806a2906a0a040de0155e39cdd01cc300f920268902fd203b6239aaf035bf045ae007730842300e80013cb013220db49061e2018d90517015766015fc090f803f34012df0a89e01e0e17460006a30318d0317400f2800cde03d4e00f1207fe7002e023a390d14a00ba9014fa014ab0f284060ce014d6232bc020a60200405067031c70d3e200b530f0b502b0300cde0272e00529033080938f00b2c04b8b00496085f70244900be607ec701e2d16b330162a008ce254eb00fbf023d82522d0360703510001f5053110338f031c801a4c015e500864052ff00df80124d00bc73d08200f9503c22029890969f014240db49020b8052fc01f0e028f0007d6033b03cd7b02f100a46d025b100991110640db4a015d21686701fd00106d011bf096d101ca70135d0098700e0f08867014c9014550637302ed20146f39abf39ab005cc700f1f060e10048e01f6d062bd014db0183005e8907e77010bc014c4091ef04a54033a6032cb0d0571a32d025bb0dbfa0207300f60168650103d032b009e5f00655088d900bde0cfd901ee8020fe014650cfdc007cc02f8d0056463fe8020c700ee90159501f060279e0969f054e363fe903166023cf0531907e79035fd0055e0dd6100733007c405bb1036a10867601ec0006c6012d400df4037d2012560248e09b300060325052012dc013fd04520006fb03e0d04084052f423451004940a79c010f307e79076b300e8002f17025de00de2012ca008670ae4300ce81559909fb203e6d042680d057053e20e012005ec0222802de916867028ed023f909c8801eae00e6e073d00d0570514308a1f003c704ecb00b3e5ec8500c5f037bd03dd303165064fb05af100ee40969d024830db48065d405e6c08b3b031660916a0064b00b19035d3022190208707ec301cd50e063004f31686400f0807f1e1559e020a709b5e00d1103418053f903390085d60db490cfdc237ca0082c0f15701eb601e3f0373e00eb80517c0272c0035c014d4003a42b12201fb900e2401a590079007f3603ec5014c72b0ec021830365d0dcfd01d2c0234b009de066490080a0038b0365f01ca803a5a0123b0079a0258101e0e0199402113012c00137000ba4055f803495031c7102b60053a00def0ff0d012c40602c0074102bfd016b301cef03b860319400716065cc0108003790011041d6bd01eba06b5103d2200f921559d025d10365d06a2700d680223d01ec30885739cdf004ae018b0050080166039aaf020a8035ab03df6012f9023060051708b9b0095b0cfdc0154c00bde1576601df001ed503e6c012da0f78b0a89e07ec30132500bb3168c3006c101431051c60086a0686909b3000b6c0d0570052a08892026820243d05edd04085232bd017722316a0506600c0b03b8f0d0f1026740e29301e2615af504dd207f580938f00cad0137a080ec01a2b01f0d006cc25d3e04d2400d7c01667020e00328a01000032802522a0249600c410327e004c4069b6005d205c46009fe0116f0533400c5f00c6e03873002c50126604cf3058cb01ee8016f50db4901ed705343012ce07e793cd7a009120181b3cd7b03290086b3004b905a4300b7400b281686700c29025c01575d00a5001d090087206a050612b07ec4014c80db4a05f3e046770540a39abe021ea03d7005ba403df505cac006c10db5d08888009250602801fb20516f1597a012af031ec0020b1a34e0100802631026fb011c003e3c0211500b170184000b690344e09d6a09b3001ae00119b11e6c021ce012b20cfdc02114014d4232bf030b2026a600b8b054f100cf5012370969f04d210db82031c205e6c053190160c15667030eb07f220d44b04d7c17043012e402eef023d001eba00774040520061500a34001b005abb0856d00b7100f1401ec4036eb0db4a0d0ec0408204d21039f223173037c20857900590107a301e60009c1026b0006bf01fd30105a014920171e01da1033ad05ba501e460d05604d5b0e012015ca0272303734006f60216a027401559e0a069005ef0245100e11037c30968f017d0014540619a0088f0129500535fffff
    else
      if Nat.ble x 2047 then
        0x17000397802838025b305bff0ee42009b90272b0669800cfa0571900a581986500dc0005b00357700c2c03e6c0355c002be038730134d0dcfb00c2c00d951686700c9d032b202326013bb250500118c0123a2505004e280415700881058d402fb200bb223173023160338b0ab9b02ed2012c901ca20ff0701d2702653025c7032fe02d5b15f18030ec089bc00cb6065cb0200e080730dbf80095b169bc064ac00e2802b2a00938020c109be900f0504ef4007e339f8e00b7b013120324600576050df03b630082e0274900b2103df608425058350534900481187960158000dfc090d2039b801def090f90155b039af01e140a89d0351b00bda02203013de16863032ec02741032f90094909b2f03a46017e9089340143f29ca40514001b9f028d600ca500be00205d005d3010610043b1c7740512e013b600ae600979057830330808b461566503611080ec085f90162b0595a00517178d4009e80042302003008ec00ff3023d900b1c01b8b01b890327c01f9a0128b085d70140005be101fbe018b605353008c903873035aa0856d058e80035a024f601e600159a0600e00668011b9028f101cdd01029008e13cd710581d037f40368a08677022c50cfd901ed302a0e01abd1575c0512e09b3d06a0900dc50a59707e770085b0db4a014e004084016bb00733028b600ad3089b20207c0182f02dec02f1111a090191603122032fd00e521597a091f1090f9016e902f5a1a32c007c40089a01c92009b4020e9168660239301eda005b209d690133001596020080512e08cb7080b0020dd0409702f11232be00c6e016f0055260512f0e28e00df5022f501f7f014070254c023cf0094503a5500aa6170e8036b00124f059c801dc4034c2086b1013a5169850512f03cdf037d6024d1037a201b8426a4600e77007fd061e100b620db4903e0d006f40202600b5c231710530e013ed04a9d0512f1003c02f1800d110ae7901377010480ae470274d038470037606a9c026a70231f080cd02fbb012b502229006cf02f460043d5f0020199802399019c803a47020170583004e98021960512f0619a01321014705ec6e017c50567b0585501e230f0030512f04d200db4900c3e00fbd008d90d92d00dff016f0017d5007e50f87e0208802078086750084401ed816866168660360c0071e0a0e100b6e011bc028d601dc403def085d703d410145d009232345f01e9702422025b3035ab0ee420581e05836067df007360db4701f0402375196d7010ce1151f009f7031650353f054be04e710365e0060700ae9006c2252c00517001350022c20512f0167c03a72018e92504d0220b015270199703165064c10051505c3f018c5013c40accb01de50d23400df0004b90146d015a505fc50137d04e4d157f800df4089d80132a015ca0e07700b230201a0dbf8021f917831004dc18e920138f0328909f19007f3009e80223e0178501e2d0042539cda00fb0035a804c3e00c6f0349e092090856d0842500df509732051d00db49061e300aca15c3b00c640129d094c6035ac0856b0f78b00610046b1003aa169e001526023900169c01e0e03821069230087b03be102fa4053df08894085d70f28301ebf232ce0125c0098b020250512f05bfe03b8f0078a055ae003b00dc2e00dc203ff903ba205170156710138f0243d085f8026ec0d05c051840319916b33004f1254ea0121c008200246d016bf013ba00e790052d01dc4004cd3d50900d5b019e100b2e0132203ae900d51025623d086051700206c058cc00f33017ca00b6d056790088100338028f0007b2030eb0181b007e5054bd00fb208071051d00221e015f30074f02b1602a89023fc096d200c7100dcb06a0901f72088680050b060d3016f600bd9015e401e110082d03d710135c01e0201337644e9013cb085d80199c01f040354b062d4027c0091f0006f904444018fc0f78c1a32e014b90211c04a60012c8168660517002740035c604cf400dfb00526088630054a0330a02bcd007a6043480151600ca600ce1020c305067054f2039cc0279f007a963fe900cfa04d58032180132e08b4515668019cc03df2002750d31a00fba00e81086760dbfa16986038131686703800007b2023dd0360700c032505200c22046d10344a03974045e800e050189503b2301d2b0512f002540f7df034730147302f18051d1016ab01fd40239b0ae4500e0000923033af0171c042c100e410e02f008170084b02229014e601ed20216a00ac0025bc0328c09b3a0137a04cf4051440121c02197017bc0316a5ec870081100d715ec6e025b3064fb00c130987b01fd1018da0db49007d6031220957601f940077d00c76090f3033a603b9b0208705185086750dbfa022471686401362027c103795032fa09b5f00463057970cfd9016c10a26d00d570190704155022210225f004360efd90090f00b7707a29008d907033054e200853029100066f0537b196d71566807f370087e2b0ec0078c0220f03e04051d101379169870143b07a3c01249032b101edf0194603a5a0318c2505001832085d801ab000f77040840534e03978058610318d1030c07e7900a6904de8013e600d0f0114f0087701382002fd0e02b1559900fb5008b2012df02fe1053e2036390dbf603d5c021851686600c931559e00ded06e9600cd100335022a80045004e27014cb008dc04df8008b40146e0328c035d9035df031c708425018810203e08b9c00d03020e205efd032fe15766004400411e017fc00c970f78b00bfb0206508b8200a320155300b3ea457207f1e0512f0686a0360803ada03d9d01f8608893031dd0e4e50cfdb04098232be00979058bc02a65008d2097220318d05835066980040a00bd60092b15af400cc303ae6019d801e4909276017d7059c8051830073d0dcfd16b33169880328a01e4a2522a00b230097b05c28013e8018e825053016ef0856d0135b05bc2005cc00ca501e232316b03af203c1403985058cb01f6d0ff0d013be009e10534407e773cd7a01cef013f201f00033a6015c9020da00461055f00041f0719c05e6d00b7a025c103279065fb048390170a06a070cfd9028670885601bef06132008c839f7302ff100786044a70090f0856c054b7003d401bdc0118b0db460cfdc007f30563407e79092d80219d017d51a34f0089a04d661a32e0867603e3c0022702543016d2014200344f01e4a0087a03a8400dcf01e2a00a0a11e69025320170201536052f500f042316a025b3054f207e790d0f1025fb066990db8200c4906d2407ec40176e15667155990243c089dc02f5a00d4c00fec1704200da1009bc01691002e603824032a00225904b7400df8032a92505225053036eb006ca042ff011ab03b1f096d3033220256103863053130326d00b5e0ff20017b8014210200205e6d0ae4607e7915668033af00b150858f0328f01dc40e30001c8f03734006350512f0270207f1f02342051360127b0137300c849bc6707ec400d42014540cfdc0161905b9c03b639bc3f0246705ec703df50512f09bc5003da0a5f601d3d013d80957600be2027bf01879003da0344b0093d0f789028d7
      else
        0x856c0d0540629f07ec70dcfd00938169870247402f8d033c10124e2504f012ce00e880528b04d5b013fc0152b00c9502113006cb1130d0274202ed20359a05ba5084b60d2350298a0ff0b0856e0100705fc700ede02d5c01da2193b6017e700c08065cc00e9c053e10201a005110554d003c5168650856d01329026e9012ea06b5f00a110058f39f8f0213d0143239cdf05e74050df003650421b021aa00eb703df600a3700ee309732014e600a68011a818793025dd00ffb01dfc030ec040600856c032cb0a89e012e408b810155401ed9168630209f08f25018f5011000a1000856d0341805c1b01598016990055b29ca30095902faf0111b00715057de05bff014020d0f10209f066980dc310db48057b300737156640048201c3a0a21505ba5014c60d05d01fb804de1006b416b31020ea00f2801401027412522c0165309b3003be9007ce2505204e27014bb05c980136b0535200d5f01e16039c503755031c70206d00cb901ee8002cb3cd76017e201cd7012330856d01df50345b07f223cd77016cf020d90807301e2d022ca0022506b64014af00dfa1575c01f5d0365c00dcb00b2b04e6302eee088540133a037d704085012b839abe04cf4039ab089b301298054b7058340969f11a09004190da1f04cf401f0e1597a0075401ed40444502f10010450090a1a32a00bdb0db4a02fe901eb901a5803efd1559f09d69012ce03a4e01870053ce08cb70070304a8c01ac4030b424106027422316a0506700e2002749011c90e25d013c7014e403d7600b7c0a74d08b4601803034af00933089dc0d31c0d056034c200d6f169850085300f6003f920856e0327f0240a006320a574004652505001744021f20db4a017e20439d01f7d00f2623172021ab035d50856c01f171003d00bbe0b078018af007320108c025b007e780092300cf705c30002805f47101615036a1012de012b10213201f58031de5f00601a160513609b3c008fa02088004cc084ea00b5f005950619a0060d052f400d72006e1037550132103df30182f0124b051b300d7e065d503ece010cb0d92e003ba01878090f803e6d0f87e00376088e1022590076801ef700c0100b17027c201d050235601c7d28391016fc0d5a003e3b04e280dc1a01a4405edd2346100b9a03134017e7050670ee4300882069ce02319020500db48017e205e6b0537b03170009130038b1151f006a101f0d0574800d7d0e5480137a015cf0230e00b48037e7032b3020a70167d00d252504c009d50359d053b0012c10d0eb0408404cf30290500461053c701bf100f430d235058360ff0c011620db4905fc700d220559d0274c0079009760015450e17f0237e021460263200bf402509021d9008cd0858a0043b44ae902d6601ca800f5d017e9040dd04e5f014c939cdd015a9013860146f00ba403530012560906a009930088409732013c1012c4020e2006f4028230254515765016f00359d0856c015930a89e0206602114169e200bc000dae1686400f920382100c0608fd400c6d00bdb053df00d42013880e4e600be70076900e4f232b902e64058db05bff0856d0d3e205a860969f0dc30015a3022260246f0531a15671005ce092da034220085f0d95c0160d07ec60dcfe00b050104800326254ea006cd0081a03618009400349d018e900eab04ecb014c201a3705bc40408403aea007363d0850124200c0b024b201830029890ff0e02d41036a502ed2052fb01aa600cd4033f00232a3cd7a01e7b0d05708072008d30dbf802213020df02b17022f5097010316501fea0342c015aa0058e0289e004ec015fb0068a088f10317200e7100992016f005cc60856d05af10583202444051d00db49021d20354b00dd80921e014ea005830444400511032cb04d6700497031eb00c4f01ed70238100eb802741022f809d9d02f6700a88088650098e01d21085d60db4a04349001f40313d02f7101ec10560c0139e014010d0f200e98014890063463fe203f880257d090d00274d035fd05bf503e6d0d31b023d60591c031980dcfe16986005c5039250512f00387155990230009b30032aa0119a021fe002aa0451e016f902bf208137010ff23450029c60338c0856b004d6059580ff220ff0e016ac00c3f0ae440125a016a2032a7016f007f210859004d210cfd901ccf0e01000dbb01ecd01f9916867028c305bc50224f09b3c00c3f06a0a01f7201ec30255b031655ec8600bd504d2107e7902422039ab05ec7011ca0194c002580e24f085d801e8f035640237508b3b027c001df0090f703165034fe0f78b04d5b0867600c2f1cf8601b51006bd0293b0051b1559e050c00060607e79009e9053cc0330a0178901c1f03165237ca00e1e00c0b0efdb01740032ac0ee430d0f20703300274025a704d5804dd30537b00c8801803035bf00edc00cc40049a2b0e900e24050780137d021f90234b1686700ff3032b1031650361700c290327f250500178502b4d03a7802fd6067850317200f16231740095d016de00a1d102b50139a01ee801f8a0048005fd40237a011f40282a012be033cf089bd0856b030800044f0e7440081200b870d380023ad031dd03603035d102bfe004b106a270500b04d5b04e27085d839cdf032a0040850146f008b739aaf025b205ba508425008c308bf2017370856e02a6e03f88010ca085ec01d3b016f0007f51740a0397400f1e02081031990132502256020ea1685f04cf303d4d032fa012e003adb0071a112f600f3c0213d0e4e5016f905edc027780118002c92020b40506400ba400f1e059e100b7b0e29301e170254d15af5007180938f15667030ec09275007d4056b602df7016140dd5e0055b015cf0204901f5f00daf0088025228019460856d01f2401f730640b0a5bd0db4a05bc400bc8052ff03c832317403b3c0131f05a8c00a2e02d3a121e0085d80db480605c00739017c7004be3cd7900d2105ba50263d04cf4086b2037ca012b6021f70163e1686602a0f02741065fb04cf406f2000b6e007da033c00330a014c8018e6012ab0915d0024c39abc0259e0375508880039730587a020c004d210db4804d5905e89033180856d092d8012671a52100cac0134d04d6700ca40211301579004e402891004a011ebf00bd301ffe008ac00b6b01ac30243703df011e6d0414c0cfdc04097012b700f0500d9d05c7e0154f005b10d0f2012c20969e00ba60041c03f87006f305318039b800e440244b017660d31b059c804e71170440083401ec01698601eb90382500a9b0368f00b32012ce0338304cf400eaa051f5006f8017ef006469c22600ca502ae002a10025b30857903a820d2350ff210173d025dd00ec105fc80ae4700b60034be01784007e2090f0039740d0550812c00b7e012b1003b3037330092c0856d03c71021ed0a0690178a009f301f710126b0885602197017e201619021ee9bc3e00b4e027110917300ba805af00583501f700912d006f6065d303188025b0027c015668090f701e110856c0f78a0220f07ec2086760162e16865008d70a75d01420017e30673901946009c001b9900e8b0334000315164f0017ad00620
  else
    if Nat.ble x 5119 then
      if Nat.ble x 4095 then
        0x41570d0ec008b705b5a0234e23172053c8035ab084b704f170ff5a022f500d2f0157a0cfdc0237a0559e0104915599008dd089bb02565054be053e107ec30dbf7026ae01a421686604d42029231559e0512f06b5f005de3a52903817013ff0173401e5703169013cb00bbb0327901c8e18a34031b60263700ee30565c05348012d70242c18796081fb085eb1576700e8b04061013a90b8670231f005b108b82011b302adc00daf0062f07f1e02ed2032f807fe700a9403423007ac089330173d0149829ca404dd302777232be00c6f0585600df30d1140186c0177f0672901420008920222700c7400c68007aa46c3e03855037140173e032900595a088380867716b33009260200316867037d62522c00a5a03a010213f020e42505207ec4085d70380201e0e00d3700d0005351024220512f032bc0856d058e70298902f19013fd00b1f05fe7052fe0516f022940199d3cd7703165026a8027c3025fb036380dbf90348c0601800ab602a0e04e9f0196a0365d0ad2706a0801ed105144088ea0856e0197c0625e0132239abe0339c08d4b0177b051700566b012be0203e051d00109f0cfdc0044a1a93101438008970203707f22016e8032cb020b41a32d035d0015790298200c0001c7301d1b09d7f0316502ed203a4f00b8501f8501f7b0075e027c6022a40409503fe6030962316a037c305525019e40517c0e25f0155700ba50db4501f040a74d021a704eb001ee90154c089dc016b2059c80591d01bf800d450136316982024f6064d8032801559f037180b06003aa225051037c3051f4085d802039058c4008282317205872016e303e2702eee0398405959007e3015100071e0ae7703f88016090838d027420384707f2200c790328f009eb080720e0130dbf90222c016705f00600f6400cc20533407fe70170906a0a00e4f08389006fe021950265300e52058980856e5ec6d058800365e03df401bce058350969e051d0065d500e910d92e01f2f00ebe02846037fa01b13034fe0085d0262802f250e5740db4a0156300f600336b0360b1559f0686a09c1d0175101b98053ce013b80dc1a0089d234610300a01f41031340055e029a60360e00d150276b00e8906697085d802c5105e6c00ef4196d7018d9013b1115200142f0353f0e35a051840e5490059c01f7701860031660386f00f6002258052a30127b00b1a01ad925046033a308a540d0eb05e74064c10856d00dd4053c800f3f0ab9b03973058cc0ff0d00c1e060ba04d590218906542013ff15668033cf00f160190a006350e076036a1051f403f4901ed91783103b8e025c11559d021ab09be806a2906a0a040de017d039cdd03c6300f920268902fd2041f239aaf035bf045ae00773084230174e013cb013220db49061e2018d9051701576601f59090f8042a80216d0a89e01e0e174600090d0318d0317400f2800cde03d4e00f1207fe70079c23a390e35b00bc1014fa015880f284060ce014d6232bc020a60200405132031c70d3e200b530f0b502ffe00cde0272e01155033080938f00b2c04b8b00541085f70397400bef07ec701e2d16b330162a00a1b254eb0104803a262522d0360703510007fe0531103513031c801a4c015e500864052ff00df80124d010893d0820108a03c22029890969f014240db49020b8052fc01f0e028f015668033b03cd7b02fad0a46d02c7601eee110640db4a015d21686701fd00106d011bf096d102638022a400ebd017cd08867014c9014550637302f700146f39abf39ab005cc701892060e1009e004de8062bd014db0183005e8907e77010bc014c4091ef04a54033a6032cb0d0571a32d029d40dbfa03a6c01818168650123c0596f09e5f006e2088d900bde0cfd901ee802326014650cfdc0086d02f8d01e0e63fe8028ad00ee9015950236b0279e0969f054e363fe903166023cf0594607e79035fd00e260dd6100c97007c405bb1036a10867601ec0006c6012d40123e03b8e014ae0248e09b300060325052012dc013fd04520015b5042a704084052f4234510054d0a79c010f307e79076b300e8002f17025de00f83012ca0092b0ae43039b81559909fb203e6d042680d057053e20e012005ec0222802de91686703d9d023f909c8801eb504d21073d00d0570514308a1f0064a04ecb02ed45ec8500f1b05af403dd30370a064fb05af100ee40969d024830db48065d405e6c08b3b0370a0916a013e201c97035d3022190208707ec301f290e063007ba1686400f0807f1e1559e024ae09b5e0135003418053f9038dd085d60db490cfdc237ca00b3b0f15701eb6054650373e00eb80517c0272c0050c014d40056b2b12201fb900e2401a59022f807f3603ec5014c72b0ec021830365d102e301d2c0234b00ce606649014200075a0365f020ed03a5a014e000a6e0258101e0e01994025ec014e20137000ba4055f803495031c7102b60231f00def0ff0d012c4063280080202bfd019e50201303b860319400803072ed0108003790011041d6bd01eba06b5103d220139c1559d025d10365d06a2700d68022ea0512e0885739cdf01045018b005dfe0856e39aaf020a8035ab05535012f90230601ccf08b9b014070cfdc016ae031651576601df001ed503e6c015c40f78b0a89e07ec30132503165168c30512f022ea051c6009580686909b3000c730d0570052a08892026820243d05edd0419a232bd019862316a050660316503b8f0e406026740e29301e2615af504dd207f580938f00cad031c8080ec01a2b01f0d00bdb25d3e05bc300d7c01667033630328a01000032802522a027b900c41045950116c069b60089905c460512f023010533400c5f00fb8038730041c0126604cf3058cb0512f0274a0db49021eb05343012ce07e793cd7a031650181b3cd7b03290086b3017af05a4300c4f00c381686700c29025c01575d00abd01d090087206a050612b07ec4014c80db4a05f3e046770540a39abe0236403d700670603df505cac0077b0db5d08888013190602801fb20516f1597a012af031ec004f71a34e054be02a34026fb085d803e3c0211502ed40196300c630344e0a3ca09b3001ae00132f11e6c021ce033410cfdc02d3d014d4232bf030b2026a600d11054f101df6012370969f05d060db82034a405e6c05319017f915667030eb07f220d44b04d7c17043012e40335f023d00208201c8e04052006d800aa401e2605abb0856d00b7100f1401f18036eb0db4a0d0ec0408204d21039f223173037c2085790087f107a301e600126e026b0008d1033ea0105a014920171e01da1033ad0670601e460d05604fda0e012015ca027de0373400c990216a032d01559e0a0690131f0245100e42037c30968f017d001454064c70088f0129500657fffff0403603bd4069870d0f209bc50625501329065d404dd2095750856d15767090f800e0410002033ac006550a19c04d240dbf901f7d00b710300e007a80a75b0209d07fe7051670090c0f5a403df0013880db4900ba80415423462232bf02839008f40ee41006550170a0316a01ee8054e10db4800f30054ec00d24196d500a68037fa04320
      else
        0x15f18030ec089bc01099065cb0d057080730dbf80095b169bc064ac0114f02b2a00938020c109be900f0504ef400d8539f8e0230601495048c205e6d050df03b63012fb0274900e9603df608425058350534901dca1879601580016ba090d2039b801def090f90155b039af01e140a89d0414300bda0243e0cfdc16863032ec032c403d6401cec09b2f03a4601f17089340145929ca40514001b9f028d600ca5014600205d005d301061008d71c7740512e013b600ae601cef057830330808b461566503611080ec085f90162b0595a007e3178d400a3a007b20200300dbc04cf3023d900b1c01b8b01b890327c0d0570128b085d70149505be101fbe018b60535301d9c038730443c0856d058e800d60024f602c51024af0600e00668011b9041ab01cdd0102900bee3cd710581d03a1a0368a08677022c50cfd901ed302a0e01abd1575c0512e09b3d06a09016350a59708ad2051700db4a015ba04084016bb0138e028b600dd5089b20207c0182f02dec07ec411a09019160339e032fd016ce1597a091f1090f9016e9033c41a32c020a80101e01c92009b4022d6168660239301eda005ce09d6901e1f01706020080512e08cb7080b0020dd0409707ec4232be00ec601955055260512f0e28e00df5022f501f7f014070254c023cf0094503a5500acf170e80445301264059c801dc4034c2086b1013a5169850512f03cdf037d6024d1037a201b8426a4600eec0157a061e100e8b0db4903e0d006f40202600b5c231710530e01a2104a9d0512f1003c02f18014b00ae7901377010700ae470274d038470077306a9c026a70231f080cd02fbb012b502229007b702f46004a85f0020199802399019c803a47020170583004e98021960512f0619a04085014705ec6e01bf90567b0585501e230f0030512f04d200db4900efd00fbd00cb10d92d00ffd017d5017d502eee0f87e020880207808675012b201ed816866168660360c02eee0a0e101e2603166028d60203403def085d703d410145d009232345f0202802422027d708ae20ee420782505836067df02eef0db47025ed03328196d7010ce1151f00a48032620353f054be04e710365e0060700ec800cee252c0051700141b022c205ee90167c03a72018e92504d0220b015270db4a03165064c10143905c3f02364013c40accb01de50d23400e2f011660146d019df05fc50202b04e4d157f800df4089d80132a015ca0e077037c30201a0dbf8021f9178310058118e920138f034ff09f19007f301432023710178501e2d0042539cda021b7035a804c3e00fd40349e092090856d0842500df5097320759c0db49061e300daf15c3b015a10318d094c60361d0856b0f78b00c1b046b10082c169e002136033600169c01e8403821069230099b03be103352053df08894085d70f28301f36232ce04d5900e1e020250512f05bfe03b8f00965055ae0040a0dc2e00e4603ff903ba205ecd156710214702f5a085f8026f70d05c0753b0319916b33006de254ea0121c031c80246d016bf0164800e790059e01dc400cf13d509017f0019e1014d00143603ae900d51025623d086051700206c0e45a00f33017ca00c4f0567904dd200878028f000a4903bea01aa6007e5054bd00fb2080710759d0221e015f3007a102b1602a89023fc096d200f46012d206a0901f72088680065d060d3017020237c015e401e11008ca03d710135c01e020138c644e902482087e00199c0223a0354b062d4027c0091f000cd8044440856c0f78c1a32e01cac0211c04a600cfd91686605170027400360904cf400dfb0088d0886304d5b08a5f02bcd0db4a043480151600fb900d850214905067070a6039cc0279f01e0e63fe90856e04d58032180132e08b4515668019cc03df2002840d31a0130500e81086760dbfa1698603813168670380001e16023dd0360701523250520107b046d103bbc08e42045e800e050189503b2301d2b0512f005550f7df034730147302f18051d1016ab020ed0239b0ae450123800d82040190171c042c100e410e02f0139d0101b02385014e601efc02d6b00c93025bc0328c09b3a0856d04cf40514402f8102197017bc0316a5ec8701f0e00d715ec6e025b3064fb02f110987b02cb9019b80db49007d6031220957601f940077d00ddf090f30637f03b9b0208705185086750dbfa022471686402f81027c103a69032fa09b5f00e23057970cfd90204f0a26d00d5701907042d2022210225f014a50efd90375501c9c07a290d05707033054e2008530291000f610537b196d71566807f37009342b0ec0136c0226f03e04051d101379169870143b07a3c01249032b102d330194603a5a035df25050031ee085d8020e800f77040840534e03978058610318d1030c07e7901d1104de80180300d600114f008770138200c510e02b1559901137008b2012df02fe1053e2036390dbf603d5c021851686600c931559e00ded06e96013b900d7b022a8006c504e27014cb008dc04df800af40146e0392f0363c035df031c70842501bc30203e08b9c00d03020e205efd032fe1576601ca30411e017fc013d10f78b00bfb0206508b8200a320155301364a45720856e0512f0686a0447103ada03d9d01f8608893031dd0e4e50cfdb04098232be03166058bc035e707ec4097220318d05835066980075300bd60099415af4025b003ae6019d80288709276017d7059c805183033900dcfd16b33169880328a021a32522a01a5b0138905c28013e8031c425053016ef0856d0135b05bc20067f0145801e232316b03af203c1403985058cb0298b0ff0d015fe00c9a0534407e773cd7a01cef013f201f00033a601c1c020da00461055f0004e80719c05e6d00b7a025c103279065fb048390170a06a070cfd90286709de301bef061320090839f7302ff1008cc044a700cee0856c054b70074701c99012290db460cfdc009df0563407e79092d80219d017d51a34f00bab04d661a32e0867604112004de02543016d2017160344f01e4a00cdf03a8400dcf01e2a00c2011e69026680171d01536052f500f042316a025b3054f207e790d0f105836066990db820108a06d2407ec40304115667155990243c089dc02f5a00d4c00ff417042011b102fb10169101e2603824032a00245d04b7401091032a92505225053036eb02555042ff019eb03b1f096d3033220305f03863053130326d00b5e0ff2001d06014210200205e6d0ae4607e7915668033af01e260858f0328f01dc40e30001c8f037340066105ee90270207f1f02342051360127b0137304cf39bc6707ec4015a6014540cfdc0161905b9c03b639bc3f0246705ec7095570512f09bc5005960a5f601e89013d80957600c93027bf01879005590344b00af00f7890297d03c010dbf901cef168650323900ce10a75c027eb0513909b2f03a470f5a40075d0e4d3033e70512f04155007c200cfb031350147c00a5800cb70ee4001efe0512f054e20166205719065d90380b196d701d030357607f22085fa0d055015b00dcfd02f63018891698705e6d1686603e410136902ce500da02504e015f501fdb01af604d21
    else
      if Nat.ble x 6143 then
        0x94f39f8f026a80231e39cdf05e74050df00b6d0421b0256200ec603df600a3700ee309732014e600a68017c0187930266f00ffb01dfc0378b040600856c032cb0a89e016fe08b810dbfa01ed91686302db108f25018f50191b0a1000856d0341805c1b016a2016990081229ca300e08035140143d0097a057de05bff014020d0f102d9f066980dc310db48057b300e301566400c20027020a21505ba5018bf0d05d01fb804de1006b416b31024c000f2801401039e52522c0316609b3003be900c2a2505204e270222205c980136b0535200df002386039c503755031c7021d300cb901ee8012493cd76017e201cd7013f30856d01df50345b07f223cd77016cf020d909905020a6022ca0099406b640199200dfa1575c01f5d0365c00e0700c6804e630339c08854014d0037d7040850142139abe04cf4039ab089b3014f3054b7058340969f11a09009740da1f04cf402fff1597a007540235e0444502f1001045009851a32a051d10db4a02fe901eb901a5803fd21559f09d690144503a4e032b705a0108cb70070304a8c01ac4036bb24106027422316a0572500e20027490206f0e25d01ab2024c303d76014cb0a74d08b4601803034af00bc6089dc0d31c0d056034c201625169850318d00f6003f920856e033120240a007c10a5740054a2505001744021f20db4a017e20439d01f7d0133723172021ab035d50856c01f171003d010730b078019a6022f801253025b007e780097700cf705c30012585f471016ca036a1013370198d0213201f58031de5f00601a160513609b3c00971020880062f084ea031c8005950619a00792052f400e06007ea037550132103df3032b80124b051b301014065d503ece010cb0d92e01420019d2090f803e6d0f87e00d6a088e10225901f4c01ef700c0100b170310801d050235601c7d2839101ad80d5a003e3b05c930dc1a0208805edd2346100f62031342316b050670ee4302f5a069ce02ede039780db48017e205e6b092aa0317000913005c91151f033a6031f2057480512f0e5480137a015cf0230e02f5e037e703d16020a7016b20512f2504c0cfd90359d053b0012c10d0eb0408404cf30290500461053c701bf100f430d235059680ff0c015290db4905fc70512f0559d081c2008ab0976001ac60e17f0237e033430263200bf4025b5021d9012150858a00bd044ae9034b501ca800f5d05287040dd04e5f014c939cdd01a1401386052f500ba403ebe013cb0906a07e79012e009732013c1012c4022d90076502823025451576515599038120856c015930a89e021f902114169e20512f00dae1686401061038210147c08fd40110d00bdb053df00d42013880e4e600be70076900e4f232b903b35058db05bff0856d0d3e205a860969f0dc30015a302226060330531a15671007da092da0342200afb0d95c0160d07ec60dcfe00d310104800812254ea07f1f00a2b03618035ac0349d019bc0210304ecb014c201a370df980408403aea00dc13d085020eb01e99024b201c63029890ff0e02d41036a502ed2052fb01aa600cd4033f0058ba3cd7a01e7b0d0570807200e680dbf80288502c9f02b170242e097010316501fea0342c023de006dd0289e004ec015fb01545088f10317200e71009920171305cc60856d05af10583202444051d00db49021d2039fd00ddc0921e021c6012b704444005d0032cb04d6700639031eb00c5701ed7060340139202741022f809d9d02f6700a88088650105b01d21085d60db4a04eec007730313d02fe204e3a0560c0139e014010d0f200e98014890094063fe20d6d605162090d0032dc035fd05bf503e6d0d31b023d60591c08a5f0dcfe1698601e0e039250512f03974155990230009b30032aa014d7021fe0033c0451e0258602bf2081370517023450029c60338c0856b026a8059580ff220ff0e016ac02ed20ae4407ec4016a2032a7016f007f210859004d210cfd901ccf0e01000eeb01ecd01f9916867028c305bc50224f09b3c0517006a0a01f72023850255b031cc5ec860154004de707e7902422039ab05ec7011ca0194c00b320e24f085d801e8f035640237508b3b027c001df0090f703165034fe0f78b04d5b0867600c2f1cf8601b5100b8502b14005971559e050c00073207e79009ef053cc08a5f0192601c1f03165237ca00e1e00f780efdb01740032ac0ee430d0f207033014b9025a704d5804e9a0537b00c880187b0365c00fd900cc4007132b0e9026d8051a10138f021f90234b1686700ff3032b1031650386409b300327f25050017b402b4d03a7802fd6067850317200f162317400b14016de00a1d102b501b7801ee801f8a00c1605fd40237a011f40282a013be033cf0c2660856b03080020e50e74402eef0127d0d380023ad031dd03603035d102bfe004b106a270500b04d5b04e2709d1939cdf032a00408504e6a00e4139aaf03dcf05ba50842500bf108bf2017370856e02a6e03f88010ca085ec01d3b016f0031661740a03974010d4020810326a0132502256021631685f04cf303d4d1559f0228d03adb00cef112f6037c30213d0e4e5016f905edc027780131b02c92021980506402eee01047059e100bcb0e29301e170254d15af50121c0938f15667030ec0927500866056b602df7025c20dd5e005c5017800213201f5f00daf008842522807fe70856d01f2401f730640b0a5bd0db4a05bc400be9052ff03c832317405c3a0150505a8c0191b02d3a121e0085d80db480605c0090c017c7012b53cd79037fa05ba50263d05d12086b2037ca012b6021f701863168660392702741065fb05d1206f2000e8801279033c00330a01a96018e6012ab0915d0038139abc0259e0375508880039ec0587a020c005bc30db4805d1205e89033180856d092d8018351a52100e030198d04d6700ca4021130157900905028910076211ebf0117a01ffe00d28031c801ac30243703df011e6d0414c0cfdc05f2e012c500f0500e2605c7e0183600aba0d0f2012c20969e00ba60059003f870076605318039b8011c70244b017660d31b059c804e7117044031c801ec01698601eb90382500dc10368f00eff0337d0338304cf400eaa051f500853017ef008cb9c2260306703ed602a10030e00857903a820d2350ff21017f2025dd0db4905fc80ae4702045034be01cf60512f090f0039740d0550812c00b7e012b10126e0373300fdd09c6e03c71155990a0690178a009f301f710243b088560224a017e20203907e779bc3e01e16028d80917300f2505af00583502c270912d006f6065d303188025b0027c015668090f701e110856c0f78a0cfd907ec2086760183a1686500b680a75d016b8052870673901946012a801b9900e8b0334001160164f001cfd0062a0170008e4202838025b305bff0ee4200b060272b098b500cfa057190130419865020880085e0357700ce303e6c0440b00311038730151c0dcfb0db4a015ba1686700fd8032b202326013bb2505007e790123a2505004e280415700e1d058d403f6800d7123173023160338b0ab9b02ed2012c901ca20ff0701fb802653025c7032fe02d5b
      else
        0x593e03bd4069870e3f409bc50625501329065d404fdb0957509c8715767090f804cf41000203a6c017e30a19c04d240dbf901f7d01c7d0300e008350a75b021cd07fe705167039740f5a403df0023b50db4904d590415423462232bf02c6b016260ee4105170018310316a01ee8054e10db4801759054ec00d24196d500a68037fa043200856c0d0540629f07ec70dcfd03974169870247402f8d033c1019d92504f012e60112d0528b04d5b013fc0152b00c9502113006cb1130d032d102ed20359a05bb5084b60d2350298a0ff0b0856e010070608100f0d02d5c01da2193b6017e700d3c065cc00e9c053e10225800aaa0554d004891686509c8701329026e9015dc06b5f00a11

def policyWord35 (x : Nat) : Nat :=
  if Nat.ble x 8191 then
    0x10000010040000411400400044104042000000041000001004001400010001000000000000000000000402040000004000004000001004010046000000104100400104000104401844000400081000000000450044500000014020100600041008445000401840010000004200004000040040011441100440000000040104001000415002004041004010800010000104100044100401100001044400010004100000014000000000041000441000010400110401000104004000410000000000000011080000040108200000001000000051000011000010001000100041000001100010000100401800410000000051014100046000400000010401100000000414000000401041010000110010004410040110020000010004100400000101404000000000600000000051000011040100420000010040100001000000401040440004010400010000100500440100401100001000004040004400000010401100200044000000000400400005400004600000000010004011000000440005000040100001100000101000440000011800000001004100440100000140501000100440000000014104001104010045008000004000000100401140504404000401000100000100010004510400008400104020001084400000010000000401004000004000041040110041100460000000040000000100000000008440085010000000001104100004500401100000044100010004000005100020104000040000040000500004114001004400800008000140411040000440000010050108000104411040010451000011000000001140000044100441140001400100400000000004104001144100002100001004100060100400000010804000401040011000010410004410040110000100010044000400000000400004000004000044000040000100040010460000010044000001000001004000041004000800010000010400044000041100000000100400044050004114010040010005000041000401400110400004400000000410042010040010010000510040010000000011001000045000010000010411004008040100001001001000110440104000000104011004100006000050004500000110000000110001000001000000000010000044010040118000004010004001000000411002000001004000004100040140110401000050080001044104211100000005000001004000400000001104100044100041100010000104010004000000014040104010044000040004010400114401000400004010000040010000000011004400000104001104000045004040004001010004000140000000000040004050400100c008041000041040010440100400400400040010001000001000008400004000040010000000000004100001140000002100000004010000010000004010040000000004400400110401014400800100401000010000014050040000040104000100001040000441000010800000410000200040000000080001440100450104000004114010004010004000040000000000100400000010004008501000010000010050000550040100000000001400004401000011000100001404000004000004040111440000060080010000104011004001005100000004010820000400104101044100401100200040100000800400005014000140010040000000000000400110412004200040000000046010000000420000000044110000100000041004001004011002000001004400000000000040201002040400000410004000001114000044000041104100000101000004400000000001082011000110010104010000010001000000045400404000101044010001004101000010041140411440110440000000045004211100001005014040104010000000000004200044114041184000000000400004000000414000140010044000051000410401000401004400004000410140010000000010000400800104000100001000004001000411800000005000000041100051100001400100021100400000510001104000006000001000001000110400040100800000401100101400210410004110040114400000010441000411004001401014001004400000000040000001140000420000010041000201004000041140041004410400100000004500440104000141000400100000000500000004400040200040008400000410000104401004610004110440000010040010400080400040000000100001045004440004000400000020104100044000041180001000140420000410004104001104000044000040004111000100040400680004100400100001000100400104510040000000000400001100400000000800104000004000044100001040111040100050000500041000201000000001000010004010400110000100100005104401000000000100010004100004100000000004000000040100000400110401004600000008401040110042000060480010040104010000011040010441000001000000001400010000000040144510400100420004400004100011104100040000041000000020100400000100004000001140011400010440040000040000000000010404000410000000040110000404000040000040040000140000020000001141000011104000044000440004010001010000000100844000001180000040000410004010000010440000010000000000000411400110400004500000010400002010000004450000510040100000000000041000c41040400840010000000008140100001081000002000400004
  else
    0x10041004041004011002000001004000004000010040210002040440000000004100021100000044000000104101800100000044001004000000080001000110000100500000110121000200041000400000011000010001004200004000441140011440110440000000045104011004001105000040004111000010000100000404100041180000040104001004000000014020040010141000050000410401110401004400004000400100010000000018000400000100221140001000000041004411800000004100000041000041100201000100400400400040010011100000046040400000000402101400100100040000400040110440010010004510040510420000010045080441000411404014401004000000000440000011441100400000010140000201004000005140040000010400000000000100400100401180001000110000000400000004000040200040004000000410001110401004610000100450000050000010440080400040100100104000045104440000011400000040004100040400040181001000140410400100044104001144000044000000004110000100001100405404000401000010000110410004510040118000100040001080410000001440100040004000004000001140101040100450000100001000200000000040008400004030020100000104100005100001001000000100000004100004110420100010040100000000010401010400004600000008401040110040000051400010040104011100411041010441000001000000001000400000000050140141400100440000400004100001104100002000045004000000100400000110044000401044410000110450004000040010000000011000000000000400040110001404000000000041100000400000040000000140000001100000044000040004010000110000010100445100000080010004100400040010004110000040010144000001000410404110400004500000000400002010040014450440410040100000000001040000441040000040110442000018540000000085000000100400104000000114010104110144008000004000000000400000001840108001000010000010000004410040118100004410000010404000011000100001004000004000040000011440000440000000000004001000000004104041004010800000000104101005100405100000004100410044410004410000100010040000040000400001114410000400000000010002010000000450000500000104000100000041000001004011000000001040000040000000000001400000410104000004000000104000044000000014410000100020144400044000400081011000001000044410004018101000010045000445000401002004001004500045000041040010040010440000000040114201100001044114051004000400010000100100084104001080001041504000004010000004100100010044010810000000441100401000600040000400000010000000051000000800100020000001040000041004011840011041140000000100041100001000100000500400004004011144000006008401080400400111400000615000000000140011040110010100510a44110000100010001000400000001604010401004400000000401000011440100040000001000000401000000005000040000010400110000004100404000401141001000114000004000000000420000010140040040000410400000401004400000000400000010400000400004000000000400004000040004401000011800000001004000440108000140000000100400040000044000041104020104000000004401000110001040500404010401180001000014400004410440110000004010001000400000000404014001104100004000041140100000100000400000001010001000000000100450005010000110000100100004400001180000000500400004000004110001000014000000040000041401000000000400040010000040010040000050040100040008040000001041000445000011040000001100008040100450100101400100450000000000004001104050002000040000000020100000000114004000441000000040010450040010840110000000010001000000000400002100000400100040000040040010400000460400411041004001000001044008001004010020010040000100041100400100010000000410004410000110000100010041010040000411000010401004400000110440000110040010050100401040110000000001040000451040410840000401100010040000004040211000100400004110000104001004010044000000004000000100000000110840008001000111100050400000010000118000004051040000400000501000010001004011004000004100111000100060404000800010011104001001004000004000400110400104500044100405100200000100040804600044110001100010040000440004400400104411004200000900

def data35 : Table := ⟨3, 5, 3125, 536870912, 326664291, 1296418332, 86, 157, 4, 0x2660,
  potentialWord35, policyWord35⟩

private theorem part35_0 : data35.Block 0 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_256 : data35.Block 256 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_512 : data35.Block 512 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_768 : data35.Block 768 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_1024 : data35.Block 1024 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_1280 : data35.Block 1280 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_1536 : data35.Block 1536 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_1792 : data35.Block 1792 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_2048 : data35.Block 2048 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_2304 : data35.Block 2304 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_2560 : data35.Block 2560 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_2816 : data35.Block 2816 256 := Table.block_of_compute (by decide +kernel)
private theorem part35_3072 : data35.Block 3072 53 := Table.block_of_compute (by decide +kernel)

theorem data35_valid : data35.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append (Table.Block.append (Table.Block.append part35_0 (Table.Block.append part35_256 part35_512)) (Table.Block.append part35_768 (Table.Block.append part35_1024 part35_1280))) (Table.Block.append (Table.Block.append part35_1536 (Table.Block.append part35_1792 part35_2048)) (Table.Block.append (Table.Block.append part35_2304 part35_2560) (Table.Block.append part35_2816 part35_3072))))

end Erdos1110.Price

end PriceData35

section PriceData53

/-!
Integer certificate for StrictMenu 3 5 (19 / 42).
The table stores the cost base 5 first and the source base 3 second.
The kernel checks 13122 state inequalities over 39366 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord53 (x : Nat) : Nat :=
  if Nat.ble x 6143 then
    if Nat.ble x 3071 then
      if Nat.ble x 1023 then
        0x1864002f50017e0091f00e56001c7005cf01513001b9026f4009500020e0803d0097807bc00119d0106d0096a043d9017280025900bb00024e004d912892008a1001ce009a8017a7002b9006c6026ff001ee021f7003ff0020800636012ef00ba3037d3086c8004ac006c708486006470193d00a1d004cf00b8400278014b5144a400931001d100e3001a39009c600591019090048a004d60057b0007e013f0003ea0341400f580295400480005d70165b0049101fe2004a9004790150b00807000be12b2a004100056c0372800a8f009b50013801d5400129088a50153b008cb00787017640022b00d6701ac50023c007db00806009b503a9b00437006e2005a60051c0022a0236a008ba0047c01c5d078b2003050048903f80002010949300612000c80166e00ac507bbc0032403f500042f036fd0057a004d002577016f70168f009f100936004203045e001ff014b5016d80257b031f2005c00170a0012b079fd0044f0024b017eb031f600b8300add3046401592015f1015f90096500818018eb015f800300009cc0023602f6b00493000ed00d720103e0048a014b0009630091907dba004350018b00a290065a0046601601024d6036e412abf01890001dc0174d001ea009461234900b82000e90274e0011b001f90267e03526000a5018e307ea1003c405cce006b00020000a160197d084850082100f9c001ee00c2200ff100a8e006020057200a3300ac50040d0094804ca4002d10040f0051f00b0c001c60037d032cf0040907db1006ea003b7010e800451032bf0154101904002b403d99005bc0015e2bf0b015cb0050f0162a017580045e021cd0044f0013300f850099b000fe009c3014b1001fa027af002ab008930852b004240159200fea0164c00905038dd0389a0020305cef0051400b43015630033f0023b01dfe014b1003b6036e0004bd00919016ab0803d015920167b00656001120088c01711036e3019a001d7e004850198b006ea009b500b3b00fc500919009b800950016bc149cf0098e009e90058b07ad9003d6006d3037d40044e00e4300e3e000b9011240028700d35078de0205d0050f00bb7006d500498040a5003170094b016c7078b4001b201e130038d0153700c8400a390046700112010de000aa02704008fd0027600b03005470022201fc100f550159200abc006aa0042c089c80018b037290178d008d40015901186002d10012a078b0088a7001f4005c800fb0003e303b7500454000a500c0b004dc039120074601805003e7009fe00d1e0041a0358c00b860094e0023b00fb4004a913994009ee016bc0069000fd001592009ff00322002ba03d6f00269001c6016b10083e01bff0154112362009450056300e6c00464041a8031f6016d9005ce001d00013708ac3001d00045b033520171f004510051301031009770088a00207000ef010d3005270050f0058b01808009f005856016d30159207aaa003cf009be01613009e6003400262a001f9000e00361807dbc001ec078a6019ee004f212b9100a760089300bcc00f570175000f1e00693002a900baa01758003d30081500e6500af700488009230048a098d5004750020100458033b6001590096e00cbe001be010f100949001ac0397f0031300529004cc035cb00b43010a3001750012304397009a7004da0058b0079e0015a2cc07008f9008ef00f9d007b4002bd0020201579008ab0373e0045d001430166001512009442bec700b480093b00dd800acc001f6019ac003ed00407017a900ca3001a003858002c4003fc00c8601a200097701c5c0348a00a6209507009c1001d70372a017a300af70341a05a7e008cb00deb0797f0047500a4a01712036e10097b009480022b17beb031f9001f5002b00161100633009f501a78002c501c48002d30008912384009fa00684018dd031af036e4006f50159500b8a01cfb001b6004b9004b0012c6000ce03b6b003c5016bc010260042f001c8008b90789f0008a01ebf009930089f00ef00156b00b4303d8a01a380093d005e8012c7004bb141a10096800a07032d0004460015d0137a000d9001c703eb8026710093f006a701fc100ad401ba0002a4000be0129000583009160106f028a10096f00c6c0023001592010ac0055a009c0002700171f0018e0d6e7001c100124007e60107f00a3f00315007420046200ba0002cf000cd0183200b3503377016c70d549009c70098700a97003d70355f0032f0068d0039c00abd002f81282900602001dc015860096a002c5001490153a014b600f8200a1d002620178600315036e40178a0257a00bb00351a00ae70093b0152000275032e3037b5031f50017b0854c003ee001520149d0063c00083015ff00ab2036e405852014cc00892004b301a5707aae0063f012000046103f220029a002d400d2d0028103414004e9007610036e12f860092300279002de00b8200abd003fb00f56004151237000f8f000ac02750004950054c00557035230040000ed100e1200290058f000993001110177002235005962d13c0069a002a30791600b0e00462014c80038c0021101dff003a9014b307ada0097a009aa0412e00a300372f024dc0249800a510384800382005250062500451009f50247f004aa0016701e3600f4e014b6019a22bf39009f101b2e004d200894019770259000af60351d019a90048100fe400f8400680008b50027300d34006950029c002cd05edc0029f0024c00848005a4036e4003a803467006810192e00926000aa01a790026a00a4d004c308050009f400af1016df002280145a00a30002700031201711001d4127c3006470058003a0b015040046f0026401c9c003be0275a031f6002880047b01022003ec01c1907ad8009cc00e100171f036e408679005e000a5f00841002b3001ee07be700405008cb00652018460021d00bbf03d8a0047613fec009b9000d303287009e813ff000359013a4006ba034120091d00a2c07a7300ff2034730042d0050600241091dc00186002dd01b3212337009ab0066d01070001b701ab4009fb0089200cd30038a00c37004a70889d032e3005e603211002d400fc600a34006fc0048f00a59000a30827000274001cb005080162e00681002b7019720036a03978009a4000c0003f0006f8009f4032ce00fcf0341507c1400b4a009ab03f4d0020100547017d0007e1003ff1289400154001ce1231900aa20053c0052f03dbb009ca09d5c0177e014b300c9f078c00149400c010189d001bb00cbb01a35007c701718019fb00d27007b00067e00237058fc0044f0012a00a6f0161b00472008e900a570014703dbb0223d001a00263e0041e007740057407dba004c4078b600317005d412abf0322800178032e2019d00017402bfd00d62001ff016f8003ff001150036d00ab00010007ad100186002990104c0020b032e2037b20335200a0e0848308486003c603c6a00b43006cf0054f015130043a03603002d4003fe03a2f01a3800343078930412e03204024f2005ce001c901a1400fd70341407bbe01238001a7032dd0223c036e4016830181a01aff00acc01511009fbfffff
      else
        if Nat.ble x 2047 then
          0x2a200fc50178a005fa149e700ad10017a005e50078201c1a07ad900d6f003e8037d2007160025400bdf003c1006ff00286006730043102057009f10019d0037d019bf004000030401a39001c10800f002c30007013fef00a71003580093501300004b4010dc0097000222027d4004530032d00507018be0015808c1a0054f005d80077300e08001b30015800b3800101011870022c0010f0109f00a95002b2088a60058f037b500da500ba8003d2039eb0044b00496004db004a50034801801001f0001db03438016d20033500b85078b10028c0391f03204003e601b1002498032cf00fd007c40003c4003210104801600036fe006fd0179a0083d0044200449202ea00a35005a500b5f0179d0042d031f6025ea004d50170400767001c4015a4002e200c010171e0850b017720102f00947002d0006d10091100626005260534300099080d9008f500435006c7008d30019c003cf00fd200129027890034e001c7008b801a270031607dbb00a1000264019ed0334e0048012ab60072c032e300f56006bf003c00068f000fa002a501aad0279e001fd00e64035250040f099860047f0027003369005d4037b3033b5084c70066d0096200758016bc0062a00a1d00551002a9006b0014b52cb04008ce004310031c07ada0026a009a600a4d00327033400042600081036760320007bbf006462bf820037e01578015020022a0373f004b400a97015110069b0038101cfa005c1000a30096a01854004cd003ed00ad4008f7038cb0059e003e9007720057c017710197d08484006a600fe800d270025e038d50023a00b17017a300e70008ba05a7b003c30053a078b301c380011a01711009560177a080360094b0011c006c7009f2010ac01611037930029301a76016490062d0198b004d300b91009fa00acb0153b031a800a2a00312005ef009450020c0018807ad900428039b5007d7000bf0867d005730053e002920111b002ad0789d007fe001c601e4900393003d50156b01a4d001e1141d4009b800484012f2031f1002a70094000ac0003de013d000332008d60107c002ab0031202670006760177001fbf01aff002cf00f0d0049f00589005820013c003d00289d002440015b0351d00c42008f700558088a70031c019d3002e70041e0350a08486007df0107f03a08005d0007410389a004d400a2b015a1031fe00b35001d8002e50d53e014b10031100b82002ef0227d002cd0106000ad500b0e015b50006703f970154b036ff0028d1282c032e30153903341008b300f16003e60047c0031500696000ec02b750098e003d900fa100a940047800274017e7002420986f008df004060094c007aa002ad0063c010d20051400ab0006d50177205853004c4006c801a56015c00019d011fd00200003ac004ee02496009020020a07dbc0027912f8c004dc001bf00bdd005f912ac100b820184e00aa200f55015b50048f011670084a00bbd002f4015b4004ae2dcd2004380047400fc901b480153b0099303353001c801b16005f90038c00e2401590005cc0069c2d14000b170038b009300066f01bc800337002e80097a019ec0008303aaf00ac2001b20099e019ac00ad5002c40094e0047702508004e80020401752009dc032e200f4d00c3400a5d2bf3800b01002e800dcc000ab002690259000aca00106019a6001a100286014020385d002400027201c56031ff05ee903342008cb0072301022038d9005a300ccb0040003465016d30098300ce600b4c004790026a0055e00a8208049003f5003f600332009aa0025f00a2f01611003c9023c800ac1000bf01cd3001cc0198d015031235d004b001c9a0063000348041de00a1a005f00102203342009970d6b8002e8001a70171e00a9200105005df002930019f07bea00918001af038990044d00b160184500eab031fe03d89033400024513fed00d7e0098b009e700d3500a52013a100892001be07c55009a7004c400ff10267100a8f0200c0065e0012a0340f0070000a5c1233600e00003fa0106d00ac10177200ff8016bb0351e0038900a94006886cd39002e3005e60322d01ac6031ff0052e010290022f00892019000012a018a6004fd009f30162e081e40068c0197100f89005f90397a01542006b5006f7024970019404316031f900455007c400359003c8001cc007040014612897002d2003b7016e100945004ac00aa10175600ad203dba015950325309d5e0013c00af6078bf016bc000b501899003c2003f70199608539001c5019fa00c5d002480590200418000ba004ff00a06058590161a07aad003e60066a018e80048403dfa0088a0046e001f101a2600109087e1004b500671006ae024d700e2b0322700c6c003ec01678002fb001ee00eda00ac800aa10039a0274b0025600a6c004440097907a820180b00bd9001da006b20026f05825004dd0040701590032b80021500b4300b0f00177036110036400104017cd001a10068c01a3807ad9004670412d0099800adb024f3004520044800fd603200014c6012350016b000a103de301906008bb01819019010068f6a1b600c300027f00cd10180100dd0017bc01b410061703582007040027700f83009ec00ba40029f005b60098f02152014b7000dc0019e0164d0023e0026b005d10047f03d7a014b50019005ab0003180095200eb401a7700989017ce0036e001110803c002790019700f6c00f17002a303df40091c00483003ab00ae0003ec00165017f2001f70266100619001da00c5e009a40025502577002680351e01c1800fb1004570881300204002cf00c8100570008f10111f008ba003b3005ea00ff00017c0171401fe100257044690040d0013200fe5078b4004660163b13fef005f50044a02498031ff03412006c307bbf005230062a00a4f0e5230153b003f70051300f57006460030e123370092e0113d0058b000d9026f2003ce00c6d013550893d00a9d005b00050f003cf00d9f002cc004da00adc084850007501ee4002a200683008d5009a80047f00293022dd0012407e820027b0025301b3100fb4009880371b0049e0024c032ce016f80065e0da790090b004d50161401513003e80167e0019c0023201b4712368014b2004cc00ace009cd03fe90044d000f4005d40046d0351c01703018e000a7200c400052c00af500b810195e0044f0063900821002c1135c600288003f501613018090098e002bb016690017f01a6f0099100117017ac009e603738006f71359a002ef003b7005350015e0175400d430062301542005ba008a502b3e00606000d001898003b60092e00500005e3002ba035460071d0038c0076a00924009c4078af00f8800ba4037b1008b70024c084810046a01592010a10158f002a9038ed001ce0044201a79035cd001a500f2801a38009dd0433c00d47001df00417004c6024df032cf03db00024207bbd009f60091d032bd009b7036e4004be00ab4031f22bf69005e50015d005c900b5100e3600269017bd0049704511016bb000a6015f70090900ef1001320385a0024c01777007ed003ed01de700201003ee0789f01022003ba05a8c0061c00164
        else
          0xee6000aa0271700476003a400b27016db01614004f713fde0080e00abe006ca0041f0138d015eb004d30023d03473001220107700241001dc015e503406002cb0049e00ed900415028a0002c7000f800c710045400f2f0071e00c36078b1088a5032e3002ef00d650017100adc08484006fc001ca03a05000d3000e6038af017fd001ec015a0017a900f280d54800a280043a0175b008f70371c002d20355f003a70105e03414015400068d00b0c016030154b003e3004301282500404001b800934016e2002bc003e601786002450263200a9c0018f0354c002ce0170500a93016e1003d7017e60022b0034f085df007d900474006d301019001ea05c2b0044b00134007460044a000c3004c300612008d2015090021e003f503f230040a006f7024960077300f2707dbb07bbf008fe12f8c006c601542005db004a4001550184b0047c0020812348005c6004780084902750006ae03e9b001e3001a300f9900bf0078b001b48058f0004610335200ade0153a0090f0338000fec0158f006ce0096a2d128014b500a5b00f18017ce00f280033707ada003d601c7c032040018e0250900212032d0019ab0384900f420094d00466001c4024820090d00495009db01aff001ca00fdf00aa20050c0186d0066d0025d000aa019770014801c2e00663003c600fe40051f000ff0385c007f90069a01c550093d00f2805ee9002c9078a001021004ce0012800cc8001fc00107022c105a7f008ba00b4c01a79001d50804e003260010c00af2009ce0803e009a9011e9001890160f031fd0039c0186500af700adc001b1033410040617108005e20096a009b700c63006ae00a1a00268003db07ad7004d70039300e1200296037d400a740867900adc001ff016360094207cd7016d900c260031d00341001be1408d0023000283016c600f85003d00097603288014b2016ab00919001e5034490043500f42009a601048016040266f036e40069a01fbe002ac0150c00700019830090600dfd0040b0011b0186a0267e00158016ba00cd60098e0898e00587003f5006700071900d6701ac600c750043c0102600d27002c200b97031fd0067f004fc00462004c5081de0098f000ff0091e01b32000c00154100541002220282c00a1e000d10935d00646002b90035803f4e0156b00703002bf0009a128970076d008e500944005d6001a00a32f00c730040a0174f00443003d80011c00bb600422018d9002b90018f00d640079c00adc085390081100fec00b6f006f2000e805904003450030100a05005af0015107aa9001380043001850009b8014b10088902c2000ae90837b01592003c8078b70104801602024d712abf0049400c6b01b2e00f2800f2600c831234a00a8b0069e001036a265016bc003ca004da0086e0098e0180a0104d006af033d80058f001aa08484014ee00822032b803c6b078a000b0e00539014bd036060023700a8a001a003b82000d4085600030c009bb00757009d5002b00045101992001b4035b4015130058b032de006c001542019060165f00adc00f4d03b8300e2e6a0a3008750162b0180100f160010001b3e0009e001450180e0164a00a0f009eb0385c0052e021700018b001200231200a6400fea0164c0395100802005a9004bd0069f03abd009850150b0030200b980026503df9002e40012c0097b024a900b2c0026f009ba008ce0190a005ba001a303922015a501795009db035070150c015260173a001f302414003ec009b8009a200452005680881000972000ff00aad01530006ae001df00653004c5011fc009a0003df00d3d006730789f00ff003898005b2017c100a9a00add03d880027a016c7078b3016db0026213feb001bb000be0447a0100f000c8006c301916078a80266b00634003eb002c40191301fc200f56035d8008ce12334005b80064a0112c0048f0178e003ce00aae009640893600473005530022100abf00525002cc01ac60096f0852e033a20007c03911004fd007430028001a7900303022dc00b4d003ca07dcb015130023c00fb300c77002290da77009b90055b017320153b008d0004ba00562001e00219d00ca0003e601bfe004560150b12367016e11231b00a9f00ac3014b203fe900905005c40046d002a800420018db001ad00253037b300716004c50195d0847e0150c009660093a0056d016e7038ae0058c01808058830099501668033400098f00a3a0053d015ff009e6009140091d1358c002ae00484005bd00a19078a8008fc0253d009b600cd5004bb000b7018030093600f1f003b10284101600005d3036e4003720354600463004890092300ef8000fe0862b001ae001fe0180a006380096f0046903442001bf03fe70179300446005b4006b100301035cd017cd0150c01a3600ee907894042920047300546004c50034c003b103dad0014b0040500a9201046001e90052c01bec002952bfc600a97001ae018180160a2bec800b5000fbd00a9f017bb004b900f5f03c090334101766009080051e008c3077f2001030091d00854084850188a002010167e00453010cf0076a003eb00bb800e8e0341b0015105d5c016c800e5401bdd0064a0160c00a320097d00948004f200238045f900480001f9003b50077e009b5008ed00b670017412895014b60007600b5400a0b016000175700c350178c0261000afb0150c01c17001f3002d1012ee004e900101086c6001cd0039d084840111e001320091b01e0201600144b0036e40040c00cae01a4d03d8b01a3800ca90044e01908009c4009b600636005ea032d0003ea0044d004aa0294d004ae0027a015120067700198004a900f920011a1233400b2e0019800a880014e0107000a8e0267c0045b01bce00448008ce088a60174c001d00171f036e4001ae04318014d1004c00070b00b3f002ce003e700942002af023f90029e0012c033b50019c016c7078b101b310165a03f7e036e1002cc094930048a0039c00ac5006580043103f4c008ca00215018320164f003ac016f612367016bc00e4700ae8001ea0372f006970178a0257b0354d0026b0170800b6b0789400bff008bf037b5031f60066700426304370099d0062501657013730180c018eb01836002da019f4006db000b007aad00956004f80103e026c40053200961009f40096f07dba0034c004a500659012fb000c802f0f015550091d034ec0159d0013f001e900ba700233027cf0044b003f500568015b4003e90352500769016bc07e9f009dd0160005ccf002bd017720197d016530024e00f9900114003cd01011038960020b00572035cc003e404caa0047e0019e00a2801a260412f00a310250900461032ce006c80150c07bbd00cd30050300451006bf001e302455001cc0041600b2900b1f016bc015ca00d5e00264023d90044d001cd00d4e009dc0351e00972015f1002c200208032e3009d5027b000935006b4001cb00afb003be0621700258000af00b5c016c70032d004fe003e6002c001dff00346001fc00a7300514004c7002a6024a8032d10803c03414016bc01132003e10031201711015a4002b201d7b002050024d00ceb12360
    else
      if Nat.ble x 4095 then
        0x1d520092e001c9010ab037290093c0267e00c6c001f60094e0197c002dd0889d0047b0172000719004ee0014700c71001d2003b900d2603912003a8031fd018a000203081e2003f50041d01a0100966078b201b320397a0099400388002f8009740127e0166800abd004e2004d5005f60b919003e8003d80072401bff0032800677016fe008ba0183d009cd0012503f21016d90257b0044209d5e0092400bb500a85008f00189c00a45031f60062f00448003e505969004c2001180086d00a94009930034500501004a407aab002e00027d0066c009be00f86008bf037360029502494032d00011307db90015f0065a0104700623003f712abc008f90018401ef601808001c900c8200c1900f8f02863005cb0011600a6e00af7035260086d07a82008b40104a00ba30099403352004900197d014ed015910069a03c650049e0042200298006880044900214017ce002e3094b9009dd0008d0412e009b900a3200990024dc00928019910034d0014701adb009830046d006bf036e3004aa6a148031f1002670349c01722008ba0077000c370011602046004970040503584005c700923015f600ef000f850385b037b5008cb0215900a8b001c700a63001a00014a0394d0045a000a0017b301702004a40098505a7e0092501ea5002e6001c4017cf036e1002a3024a90803d00354009b807bbf0093d016d000b0201712015a40026700647034fa0060f0045901792006a900f860025400c5e031f7004ee004dc0017e01e79004c607ada0053e088130172000652017bc00470011ce002310027e00672004800008605fd0014b5004750163c00e900048a00212010300046b1417f0048a0096a0045800a07009270100e034130091d01914004e000f860266c0090a0050701913005d800172035d5003b30015c0079b015c7004150048e026f3008dc0894c001a80019e005de00de8088a8005e300da00321101ac4004dc002e3036ff00ec200473004fc007ab002650e05d002a50065e00c0f0337700ac20151201b320027d0096a00347000dd033a5006a500fd00044f0da7a006430056000516009940190700562006e4004420168e0010404871004cb003a1006d503d9b031f6005fa004a2003fd018df008f6000f500c42032e30171f0071500b880197e0847c016370091e00666001a800525038ad015f8001610587f0020d00120036bb07aae003b00053c0096701713135990197a005ea004640341407dbc00a18016de002be0253b036e4031f700c4600aa500f450093500d6800a9e0283a002960022b0095f00581008b7004630076b00169014a2004f400190037b2001ca0335400615084820021403440002ad009eb03de00068300272006b00197d0040504735009810020700f0a00aea002ec00472004840032f03daf0058f003c607bbe006830064301046032bd0193101bea01770008b72bf6f014c301512016090065b0047a00fb90059b004600261300af60040803341015f6004ca038d40038a001140177800e6e0197d0848401d7d002390167c0054600f8600849036e4017a300e7e00b43009b631c77003920096a0198300a4d017130091b026f5002cf00a79017ed000630122100269016110069b043d90030e00b65032e3002fd12895005aa009fb00a0a00944001ee0206f016bc006470107c0097000153001f3005ef00275086c7004e1001e0006d000a66001620111d00d33004c801e000059f01713144b1002b60156b01a4c00d16001c700ca5001bf001fd0091113ff00028b005e9010e4001d50296300261001880061b03473026710067601fe20037100f91017e70091e123ce00a200058a000dc037280014e04e22003de009b9003e600c370062e0174b005f00013201c4c003e7000dc016a8006fc00ffc007760390d00527004ba00b17031f70236c008bf00b3600198009aa003c109c1100490002380074801bd5002ce0048a0166f002ad03f4e004da0027f036fe0043d002c80164701bfe00f451236600ed7005ab00c55004190032000696016d9003fa0354b00110001b607958014940045e007e9008bc001ce3046103339005c10193500d270063b010d3008120020901834009ef009190163f0169001a570092800aa2014b5026be004ee001300029800b5b001d50034600b0800400028b90064a0010212cf20019c00b820159c0174d0150500ba600526002850276d003d700372015b30343d003c905d2b005f20096a00534032e200167002bd007ab003d901a980026a0044500c24006e7005250389500527017a3035ca033330013a04cab0033f0098601a25005d500441025040040b0013100f5d034130028a00cd2010ba0048a019f000e1c001e903d9a01aff00f4400b1f2bf0c0099500d5d00a120171301886009d10257c009dc0041a0048f14ca30066e002030034000760001dd009350852b0042701b1600aa600188038df0026e005a4016c705cef01551003e40068c0021b01e0900342001eb00514037dc000af02a550028e00a8d00ffc014f60058d003e00088c000bd02822002d0003f00198c03341015041235f006830048a01788037df0022f149e900b850102300781004b80025800d6b000ee0020500df70867e0056b003c101124015ba020f70024b0019a00fa600962017a100eab040a500b8701a370093a0062501636032430039e00a7000a060095808bd40018f0029b00a5f01055015a30022700b12002dc01d1500b78001ac00bbc019841233700a28089c90030e00b360096f002b601192007ee0038a00a94009bf004c5039fd00275000f300c9e0096d004270044b00c0c00a91018240047a0010400a340043a01551016d20337601a3a078b0009e7004d7037190020e006f802498007c00013f07c3d00296001eb01bd203f51001dd006d90167801948123610159a00499005640062800aa201757041a9002f2025e900bb100430017be00b41078c0002e1032e2016bc085060096a001d9004f800819015b900911010d4001cb04157036e40005705858009cb0161b002b607aab0097a00fd100988000e60262d003030028301a2603414002ce12bf7003b7000c80182500917002d10063f00be6000db00790004a20046700bac006950034d027500054b0257c035240351e014b4098db00588000ff005d30047f00976084c400448003c40108c00d2600a9100a1c038fa002f10363f00311003f5013e703d0a01a3907ada04398001c400a490372f002e00335200a5801247032000055e0052e2bf7500b1a0024d015e501661018a60030a0163e002cb00d0600da10004100edd00e86017bd01854019ab00f2f00a5e00a9b0099e0385c0046c0029e0057b00a150010609e84002cd002920789f0071d0046c000e10372a0021105b88006800040700e0500bab0097a01a7800a4b002ef003e300a1d0153a08038002f100f6d009f100955001d10379000443009c30192f03cba0015d0046112384009210344100a860006b006f600501026ac0092101cfc0031a07ad700d720048c037d2036e400c6e0054000a6c0027314132001ee004a100c410389a016bc002eb
      else
        if Nat.ble x 5119 then
          0x3b6022fe031fe016d20337707dcc008ce01b30015ff006d00032f0177102498006960039b031fa0da6300677014b20160703700007b50056201bfe0024c0229d016bc000de00b440044b0175803d9b03fea01595004a000f2f00298018df0048e002e2032e2037b50039d00dc70042a0098e015fc0053a008c40019c016e80010205e0c0034d001fa01668006c80013a07aad004f7009c00096600556006981359a0055d01a2703414005e3001a6016dc000ef002c40371012ac10047600aa40174f0028c02a8a004c500085005d300ca90275000580035470028c00769016bc00b3b00ff501600005d40013901771004dd0a3cd002e2031fa0158f00761009c100682005ac001e301b87003e4000eb01c3a0038207ada00aea0412a00516003670073800a0203ddd00bb40320100682005110016b2cc030011d008ff00a27032e20022f014c201818004790106e0045b003a10183f002e20159500af50351c006e8015f6078b1009c003859004aa0057c00e6d006940042101d7a003be0008b0105b038d8000f6036e300b05014b505be500f28002ad00e56004aa01a7900a4c005b70022a026f3032d000235016c8016ce009a800269003320091d043d3004e80019c004b6019a00021900434006ce0013100e530064a0018c02db6005f00025e0096f01c1800a9d005ed003e80019e086c80026d0052c00a6500f28001e11456400488002c40059c00b4900449002b600c7d002c701060008ba001ba0191b009a80050813fef0035602498010e300f2700128029530048a0023d03473002e30010701fdf0014600892015fc00b8b0046300a2000b9c0053a04871006ae0040901bcf0351e006ed00c37088a6002e9005ee037b50069801b3f031ff08486006fb00a5a002a230fdf009c6002c50068d00a06014b5007d4033b60020001e2700463000c203f7f006b4002d3019e209494016f80166d00f4200a6d03f4f0044b015130043c017990019001e910042b031fa00d7300a6600175004180372f000ce03c72004cd0045a0171200af600a950149300c26005f0008b901771014b53046300335006d400d2600625001f30080f00132000ee00e4805858004de0169007aad00958028c7001d90006e009750046e024960077407dbb0031d00a11002cc009c00250c00b42005c00019c032e200480063c7003b3002b700af600ade00a5d003d600568004aa00e1e005fc001cc07ea000bd900f89032e205cd0005780064c00b070021a00f9b0027b01590006e6003da001db04cfa014d6001a300b420085000200002f400acd0097702598014b1001f8032cf002a9016de0341207bbe009f4010b801603004d201bde001cb009dc01aff00a97003f02bf08003da001e70187200dd0000ac009d100d60016bb0161b00d18002820021600c9f0385d0075f027b000608085290078f002050197d00326010220026d0176f0061d05ce8009bd0015b002f400a8500958002d300a4d01514043240177a000d90803d002cf0097900514010ba002470088a015420011b01d7e0063a001de0334100eec00899149e70153b001770383f00708004aa00a9000460000ff00e56005d20096a037d3002e4005770867d0053d084860112200fec009e60205c0040e0027500961002e80039f040a20021500202078b300567009760324213fef00572012fd00b780020b010de07ca8009a701054026970151300b020177001535012060065d006ed01983006c700411089bb003d0004690096e00c71017230069e0109f0153b00b6e006b20006200da70067b01ac700932039eb006c300c0b078a0003e80181c0053a004fd00439031fd000da05586002d6008f2012e800a12015130020e01b100040e07cd700ad40018a003db004d50023103f50036fe0057201676032e3016db123620091200936006270074b001d4041a5001d4002b100af6035f7003dd00a6e015a5002120994d0055b000cc01030004d70847e00819006d20158c010d1006c00151403e7d0177b009cd009ac006c700493166b3001e30046500af703774006ab00302008b6001ac0362a00928001db01a0000676024d7003bf12ab7009dc00bca0192c001d20079800a1e00a8c0069500c1d00127098da006080014e00a5f00a1b0153b00406032e200112084c600508000e800a3b015a8006be00d25006b700ff2038f800b9e00572035ca003c60022d03d0a008df0031304395001970012103772024df0025a00a1203676006be2bf81078a80096a01802036e401906016600373f004120163c00db0018a600f60009f70175800e8600385003f1019a5004a00025f009e400ef2001ca0046b0078c002ac0853b031ff000b700fea001f30164d0071c038d6004730372800306004ae05a7d0099b0023a00b9807894003bc080af00a81003d200de3005d8003c30025f005fc003d10379f00422000b201a77002d3009db01b920198c006bd123821231a001f4031ae004f300951004da00a8c0043901cf70058a008940131900e5600208036e30867e00ae5015160150c001f00789f0045d00ff00389901bca004a800ee5031fe016bb01a3a00a05078b4016db0098a0039f748b100de4002d7007bf03414007dc015ea0107d008fd034fd00ed60007201fc00043500f570334100f0c0049b00ed7016af01514028a1004b40019d0045303a0f0019b0137d006880047b03c28004eb002ab001710350b0045303a730023e0023300741006e20024d017fd009f100974017a8015f7006be0d5480055700fb4008f600bc2003c10355c001aa0015e0367907bbb002cb00b0c03f970026a1282b0023d003a50161d0168f12368016e100c0100a140178400ed50057202737031ff003de002ce00af6001ff05d980010a0033f031f500c8b00ae4007d8008350011b016a9002df000f000ab2015f80180900435058540013700493016c80153b01200006a0009e6003d90046d001f912f89003bb00203007e800786008fd0068900b38008ee01852003ec0047500f56009a90050e005b700aa0017580274e0178b0097403522001e30092400bf000bd90042f058ee0026e003c401b2e08485005780338000de2002e62d13e0160000132003e400a35035cd017cd01bca0016307ad80047d008f00342f00adf0051f00211003020038903842015aa0013c0049f032be002c5008ee01665000ad01c220068f000962bf390055000b4a0066c00e990093c01975006170016b01a3c00232009eb0051e01905000d505ef00098f001ad00945021220028d00219008520019300d0f004c4001170346600b43001e905a7e00971078b401a770189c00224080500092500948009cd001900057e011e500458002f203c16036e3008ee00af601bd9001fa131b5016bc0027101c9b009190175700c620258100139002660351e006cd07ad700400010270029200363004300e010004d6002450069e00d3400353016d80389a009b000f370037a0039d03d8a0094a01a3900f8513fee00f8603286005140091a013a300592003e30043407bbf000cb025b000a4f002c5005fd004a9001ad0021e03410001ca
        else
          0xaac016e20065e00a9f006300372e0093f00140035ac005c00027a00af6078bf0020d30461016bc008b70181000e63003f300334015f3001be00a5f001ca002b401835003010041e058580161a0334007aab078b400625026c4014b1003660046d001e5002be07db700483001a00105401602004e800b4112ac00043a03c9100229008f900c6b1234a0060c00ade0275300db9005660257c00a3100874018e300b8900bd8000fe001a805cc40097600170015d2008ee033420027a00c25016d9006ab00993000c103c8900ac5017ce007a804cab00b9800a0900f860045b025090037d00212002a800f2600091081fd0052e002660076301542008ef0011203d9a004072bf0b00348014b000d5f0162a0063000dd0017bc0098700cb000f2f0334201850009c30051f00c9e009dc000e8027ad0020c001e100b03010c70026c00326038df005c305e08002b500118009310156405a7f00a5e01e010198500a4b009930093302eaf016ab003e5001d000f6b0046814b52003e80020d015b9019a100a8f006390198d002b200dbf00cdc0025202194009b800c370036d149e90044400455009340151400e39006f300275002d100c6d0011f020e400279000fc006c2078df016d90019d00bb8002e4040a4004a4001e301a38016c700b980051a016130088613fed006f80041d010250011b0049107ca70092500197026940012d00100023a101fc20026a0065c00abe00b2f089c800fba002a900c0b0178e0267f00c7001189008ae0109e078b1017240060b005c9007190067a00adb014d1039e4008f6004c00063900747004090053a00a26001c00542c00f6000112078b1002c101b32009d4037190035a01b0e00928003f207c4000a00004ee004d4019fa0024a12fb20059e00145032e20154200239009110056500604041a80026600129025e900602004430351b0170401927015a401074005920850a005370062c0049e005b700914006ce0021600126038990058c002e40177905858003b607aa900ced001a900fe7016130097a037730262d001c7008b500f5f0334200a69078a70104800676015460155520f7100647014b700b6b00f1f00b2e00a1d00bac0021f00cff031f6000d20354e004880076b00a1a098dc00521032e00171f00933084c70096f014ee015a70129c0011b036550096a0024a00d00004cd001d0003c6010a400299043960054d0052800a4a0058c00357024de032cf00406036750117b00b422bf8100274006c0036e3031f6000eb0373c00218008bb00b982bec80063f009f600de00044d019aa008c40013200a5e017aa015f700ef10385c008c600770031f600464094bc01c5d00a64001250789f001e309a4d0024e0156300e700341b0052a0099b00dec001cc00b30002f7000b100ab1009a2024a90043c080380042e0054f00643016bc03793009f5015a50025c00e0a001d803c0d002500046300b01019390021e00372006f60060701d9a0059d001dd07ad9004b10050e00ba2037d3007170867c01a760040b0111b008ba006730045c00b84009a601bc7001c90011503d3e03d8b002a000a0500a68002bb13fdc01713003fb00f08032d00100f034140137e008f40107c016030041600c9e006a70164900434015290054f00f0500d1a001c8003e5010700048c004b400c6c0021a0374d0098e000d6088d60027100590004ea00d6500aaa03509003ee003e803a0700355004a5006e101713001c70d5af004c5014b70069b01723001c3004b500988001310361b002b8003b5010600039c0042b07bbb002f70106903f96017140030a1282c001f5004440168d008e9001f200bfd002a30025300ca50178a005fb031fe0351b0041e016b40069000435017e7037b50071600c8a0854e014b00083200fec00b2f010d2016000389a015f80035b008f52eb7000e48008fe008e400716002ba0067903f240032c008fe00ae8000d407dbb004f700a110073512f8c00b4d00b360034d003ce01861003fc003db009a81234900047037360013a0153b015b3006a0002390015200ed2000be059e7006ae001340335301771006130848400925003ff00d45078a0004742d13f014e0006b100a3500ac7008ce01bc7001bb0012b019b3044cb0096a00a99024de0042603847001f6001f30163e0062601046032be02483015020166300adc003f9008ec019a200a5b0054f0162a0041c0612f001410089300c140351e006400018400fe5003fe00e130053e0039d01e9100695084850159005eea0065a00723008520021800d4b0048800e7100b420150b003bf0809f00892001c800a99006270035e0092400af300419011e8009280027f01611003690066f036e2017940164901bd801b1d004201235c00265009d500918009b8000d40257f003c7008bb0351d01c1a000f4003ff00e11007d708677004d0003ce002f4008420111e00d3407beb0045f038970058d0035200eb200bc001a4d0094a016c70098313fe7014b0001c900aa8005050040f0059103414002a107e2a078a8000750282600438006770027c01fbf004930340e017f200260011d20066e00892037280178d0021a0897600a52002a000fb90064a003db0024b005e80010c00db200a4900178010280048f0065903911007420389b0189f017a30056f081e3009b50014c00965003f9014b20397600238000d702496032cf004190166807c160065a03f4c004e6001d800878017d00164801bff1289700331016e01231a0047801a5a00530015c3016d80070e0098e09d52004850012b00abf00c47007c6006b000cbc008df0083b0150c0005a00b86007b0010d4006e705904006d5004ce0182b0046307aac008ea008cb009bd015ff00104094ed0091c0089d01a26005750030e00130078b8001e512abe009b5002bc00fb8032e3004380174f00f1e0065700b41016000066d0274a0036e015b400af60049d0043807a7f00200014b200c7e03cd10011e0029d084840041a04369015b9000a100b750063e03896006870360700930017cd0150b004ad07ad807894019920053a0054600ac36a2370040e00e2e0322007bbf00ab100982032df000d803a2b0034c0012b0353500acd0078c009536a0a4009d500c1900ac9002cb01b5200ad0009dc004120224f0019a025ff008c300138005d3019a6008df0097702313002a90394f00a9100092006f700b160069e009ee0341a016d305a7d0251d0065301a760013100514036e0009bd0038f0803900192001ba07bbe010ac0018c00acb0387e006e3035060154a0018b015d000b90123600068402414001b200c5c0178b009e4002e4015290074c004c5008e0002ce0880b0029b008ff006c50058b001910023100d3e008b7038a901600001fb022d70024100eac00b4203d890014d00fe30097a003d413fee009f70091700a0603b3f008920473200517000e5004d70055f00069009090097c004760364e00150002251233600a72009d500a120106f006f3026f20257c003f70893d008ff00a9500de800253002e000d9c00976001ec08484006ce003c900ec103912009c2019340035c
  else
    if Nat.ble x 9215 then
      if Nat.ble x 7167 then
        0x58b01808009f005856016d30159207aaa003cf009be01613009e6005a00262a001f9001050361807dbc004a5078a6019ee004f212b9100a760089300bcc011770175000f1e006930033200baa01758005770081500e6500af70048800923016bc098d5004750160000523033b60177200d9100f4a00333010f1009e3003cd0397f0032900529004cc035cb00b43010a3001880025404397009a70412f0058b0079e002dc2cc07008f9014b500f9d00829004a9008fd01579008ab0373e0045d004150166001512016bc2bec700b480093b00dd800acc0025d019ac008be0351e017a900f6c002b30385800448003fc00c8601a200097701c5c0348a00a6209507009c1001d70372a017a300af70341a05a7e00935010980797f0047500cb601712036e10097b00a00032d117beb031f9016bc002b00161100633009f501a780034e01c48002d3001ab12384009fa0068401a4803e2b036e4006f50159500b8a01cfb001b601c1a005d5012c6003e803b6b00647016bc010260042f006ff008b90789f0043101ebf00a0e0089f00ef00156b00b4303d8a01a380093d01525012c7004d5141a10096800a07032d000446003160137a000d9001f003eb8026710093f00a5901fc100ad401ba0002c4003970129000583009160194f028a10096f00c6c0023001592010ac0055a009c0003dc0395a037b50d6e70025c003d2007e60107f00a3f0037b007420046200ba000647001ec0183200b3503377016c70d549009c70098700a970096b0355f0032f032cf003ec00abd0033c1282900602008ef015860096a0179a001490153a014b600f8200a1d0042c0178600470036e40178a0257a00bff0351a00ae70093b01520002df032e3037b5031f5017720854c003ee004780149d0063c00626015ff00ab2036e405852014cc00892004b301a5707aae078b4012000046103f220029a002d400d2d002830341400691007610039912f86009230042a002de00b82032e30043f00f56005941237000f8f0089302750008bc0054c00557035230058d00ed100e1200290058f000993037b30177002235007f22d13c00b9d016bd0791600b0e004a3014c8008b8014b501dff003a9014b307ada0097a009aa0412e00a300372f024dc0249800a51038480038207bbf006250058600a6a0247f004aa001b801e3600f4e014d7019a22bf39009f101b2e004d200894019770259000bfe0351d019a9008f700fe400f840078a00bd80027301b2f006950091c006a605edc002a00028800848005a4036e4003e803467009540192e00d19003b701a790026a00a4d0099408050018e300af1016df002280145a00a30010ac003f601711002f1127c300a9b0074803a0b0150400b91008ba01c9c0153b0275a031f600300005d201022003ec01c1907ad8009cc00e100171f036e408679009e400bb900841002b30032107be700405008cb0065201846002b900bbf03d8a0047613fec009b90027d03287009e813ff0003c1013a4006ba034120091d00cf507a7300ff2034730058b0050601770091dc002000030501b321233700a8b00f8601070003d001ab400a450089200cd30093100f100094e0889d032e3005e603211003ff00fc600a3400734009e9015140043508270002740035d005cb0162e031fe003fa019720037c03978009a4001e00096b006f8018e3032ce00fcf0341507c1400b4a009ab03f4d00259036ff017d0007e1032e312894001ff008b31231900aa2006e30052f03dbb009ca09d5c0177e014b300c9f078c001494013070189d0026b00cbb01a350085401718019fb00d27007b00071600342058fc0044f0177200b740161b006c80091e00a57001f103dbb0223d0040d0263e0041e00774005e608b1d004c4078b600953005d412abf0322812ac1032e2019d000aa202bfd00d6200412016f8003ff00bbd031f700ab0004ae07ad10020e003640104c0020b032e2037b20335200a0e08483084860068403c6a0178f007350054f0151300b1703603002d40056603a2f01a38003c1078930412e03204024f2005ce001c901a1400fd70341407bbe012380045e032dd0223c036e40320a0181a03bc400acc0334200e5afffff00606008cb011f6017bd009ca00ad0035840066301d3a0153b000ce039f4002a0007180195d021590093502311006be00445039500026b0025b00b16017a30013a041cd009b5002cb01a1c00eb5001d70012d017cf002940813300310008a2009d500f6c004c7010ab01610031fd0387d005f4009ca03506003de0334200b9001849000ff02411001f300252017f402578003c20152801c1a004d708811002f2000ca0065600c820867e0053d011220065b00d3c0153a009ab03d3e0171500342002320156a001e105083002b800a79016db0163b03204009f80044b0013e054ac00214001de019160066e0104a003800266d003b3002c100a4f0066e035d70031e01984005890056b0040b08a5f001610011f005d60135600663008ff005b20040600dae001830010601ac500adc00924006af00ffa00d270391000ffc031fe017fa002f600434031fd00b350042407dc9003c7000fe016fc0371b0025e01770032cf009250da78006be00299007440161403f51036ff01681001fd01bfd00f450073e02382005ca005bf0044a0047100bbf03fe4004440013a002da01705005d10048e00c44001f10397c002d4000bd0847d0063a008130053a0065e006cf016e700294001a00588200897003f3006c701afa000cf13597014d8002b7005e20080900163003ae003d70020e0177c0042c000820253d01542003c912ac000b8a01c7e0174e0164e0047f028410065d0069500ca9003bc001e003543003f3003cb01a0f078b000406015ff037b30036b0886300ae40089103442010a100d2600762038f00029b005aa017a3009ca017cc00f270336600381009790022608005003bb008b700361032d00091c00ad407bbf015140331500a7f000d401beb004bf01661032e22bf6f0334201817004b40047700fbc0026900e87002e10257b0007e0571a00478008d1005a000418003ad002cd01778000ef01ddc0059b0021b01746078a0006ce038d8005a3002d100a6f017e20091c05a7500d0f00b98004aa00912001e3005b10039c0015e033150803e00270016ce0119e0053e043d9002690013100b8700bb101afe0199f1289601513006cc00a7a031fe00cab006c600490005ef010220097214882001e80029b00488037d40064700252006c80040000f45015b90008701e3200b850389a00b49144b10042600c7c00ab80065200ca901597016dc0098d003c8001540295d00958000c40054c00f58015130048a00605004e801ff8008ee008a100f920150c0334100b8a12335005b80092701758003210267b00143004440351d0039600294088a2004c900269037ba00dc000134031fe007dd033a20395e00ac3001940054f005a7017fd009fb0236d0042b033b401a390151401b300048a008f7006b400af6009b90948e002e3003cb0050100325005040044b036ff008f80266001948000a812367
      else
        if Nat.ble x 8191 then
          0xaa200f55015b5005c0011670084a00bbd002f4015b40257c2dcd200438014b400fc901b480153b00993033530097601b16031f20038c00e240159000aba0069c2d14000b170038b009300066f01bc80033701a390097a019ec0022e03aaf00ac2004570099e019ac00fe90031a0094e0052e02508004e80020401752009dc038db00f4d00c3400a5d2bf3800b01002e800dcc001cc017bd0259000aca00f2f019a6001a1008ba01a090385d002f30027201c56031ff05ee903342008cb0072301132038d90389b00ccb0040003465016d30098300ce600b4c0097a014b200a2700a8208049003f50153a0098e009aa00f6d00a7f01611003cc023c800ac10097601cd3001cc0198d015031235d009eb01c9a00630003ff041de00a1a02578010220334200a130d6b8002e8003c60171e00a9200c6e009ed002930027b07bea00918004a1038990044d00b160184500ec8031fe03d89033400024513fed00fc90182b009e7014fd00be4013a100892001be07c55009a7004df00ff10267100a8f0200c0065e001450340f0070000a5c1233600e00005990106d00ac10177200ff8016bb0351e0047600e70078b16cd39002e3006eb0322d01ac6031ff0052e010290022f00892019000013a018a6004fd009f30162e081e400f280197100f89005f90397a015420371c00a8202497001c804316031f900657007c40035901603001cc015160043012897002e9003b7016e100945004ac00c410175600ad203dba015950325309d5e0013c01898078bf016bc003c801899003c2003f7019960853900496019fa00c5d003c505902004180017f004ff00a060585901fbb07aad009d00066a018e8005e203dfa0088a006f7001f101a2600f27087e1004b500672006ae024d7015420322700e72003ec01678002fb001ee00eda00ac800aa10039a0274b006ae00a6c00444009fd07a820180b078b00031c007810048305825004dd00407017dc032b800fec00ded00b0f0096a03611003640040a017cd001a100f2801a3807ad90050f0412d0099800adb024f300452032d000fd603200018c401235001d3001a403de3019060090c01819019010068f6a1b600c300029300cd10180100dd0017bc01b41006170358200704003ec0123a009ec00ba4002ee006560098f02152014b700f28031fa0164d078a0009c2005d10047f03d7a014b5001c105ab0008cb00cee0110e01a7700989017ce0036e0016f0803c002790803e031fa00f17002a303df40091c0048c003ab00ae000adc0022f017f2002ca02661006190096a00c5e009a4006ae0295f0046e0351e01c1800fb1005680881300418037d400c81016bc00adc0111f008ba008ba005ea00ff000b850171401fe100284044690040d001e600fe5078b40050f0163b13fef014b20044a02498031ff03412006c307bbf005230062a016040e5230153b0069a0051300f570154c0030e1233700d270113d0060600143026f2003ce00c6d013550893d00e4e005b00050f003cf00d9f002cc00d6700adc08485003d101ee40040e007ae008d5009a8005a8002c302937004c507e820027b0025301b3100fb4009880371b005c90026e032ce016f80065e0da790090b004d501614015130156b0167e001bb0023b01b4712368014b50062100ace009cd03fe900459001200060e0056a0351c01703018e000a7200c400052c00af500b810195e00adc006b60159200fec135c600288003f501613018090098e014b501669001c501a6f009e20039d017ac009e603738006f71359a00ae9003b700535001d50175400d4301602015420069f008ab02b3e006060057101898003b61234a00500005e3002ba035460071d003c9008040092400d75078af00f8800c83037b1008b70024c08481005a001628010a10158f078a0038ed001ce014bd01a79035cd00a8a00f2801a38009dd0433c00d47001df00417004c6024df03c7803db00024207bbd00a7e0093f032bd009b7036e4004be00ab4031f22bf69005e50098e005c900b510184c004d8018cd0049704511016bb00273015f70090900ef10014d0385a005910177700b2f003ed01de70020100fea0789f010220080205a8c0061c0066e01864003d50150b009c200e560020a005cf01513001b9026f40095000ae90803d0097807bc00119d0106d0096a043d9017280179500bb0009f50150c12892008a10025c009a8017a7009b8006c6026ff003d7021f7003ff0020800636012ef00c82037d3086c80062c006c708486007430193d00a1d0789f00b97004d1014b5144a400cd800add00e3001a390185d00958019090048a004d60057b000e6013f0003ea0341400f5802954078a8005d70165b0059f01fe2004a901fc20150b00807008ce12b2a004100064a0372800a8f0178e004aa01d5400964088a50153b009c900a95017640059000d6701ac50096f009fc00806009b503a9b00437008fc005a60051c003240236a008ba0047c01c5d078b20031e0097703f80002a90949300612003a70166e00ac507bbc009a803f500042f036fd006910057e02577016f701f6200ad3009941231b3045e003c2014b5016d80257b031f2016bb0170a00420079fd00548002bd017eb031f600b8800add3046401f63015f1015f90096500831018eb015f8004dd009cc0096f02f6b00493008df00f440103e015ff01ef00096300cf507dba004350048400a290065a078a801601024d6036e412abf01890001dc02108001ea00f1f1234900b82016000274e0038d003510267e0352600489018e307ea1003c405cce006b00025d00a160197d0848508486016890027000c2200ff100a8e015140060700a3300ac5005900150c04ca40030e078940051f00b0c00546005c9032cf0056d07db1006ea00570010e800451032bf01ef203ae0002ea03d99005bc0020c2bf0b015cb2bec80162a0175800b00021cd0044f0096f00f850099b01766015b6014b1008c3027af002ab00cf50852b0042401f6200fea0164c00905038dd0389a0020305cef005140341b015630035e016c801dfe014b1003b6036e0004bd00d55016ab0803d015920167b00656001450088c01711036e3019a001d7e004850198b006ea009b50168900fc501600009b8036e50178c149cf00a290153e0058b07ad900416006d3037d40044e00e4300e3e000e9011240028700d35078de0205d0160000bb7006d500498040a50031703d8b016c7078b4002a301e130038d0153700c8400a39032d000188010de004aa02704008fd002c300b03005470026b01fc100f550159200abc006aa0042c089c80018b037290178d008d40044b01186002d10015f078b0088a70026b005c800fb0003e303b750046a0019900c0b004dc0391200ff20180500499009fe00d1e0041a0358c00b86016c70023b01122015ff13994009ee016bc0069000fd00159200a93003850044803d6f00269001c6016b10083e01bff0154112362016bc0061800e6c00494041a8031f60178a005ce0066e003b508ac30039d0045b033520171f037b50052501031009770088a002070045f010d30052701600
        else
          0x64d014bd0360600237035cd001e103b8200186085600030c00d4400757009d5004bd004510199200389035b4015130058b032de006c001542019060165f00adc00f4d03b83010aa6a0a300875018620180100f160093c01b3e0009e001450180e0164a00a0f009eb0385c0052e02170001e40012a0231200a6400fea0172c0395100802005a9004bd0069f03abd009850150b003d601740078b403df9004d70021800d6c024a900b2c0091c009ba009df0190a005ba0025203922015a501795009db035070150c015260173a014b302414003ec018a500a7e004b50056808810009720040a00aad0153000fc4001df006530062c011fc009a00045b00d3d006730789f00ff00389800994017c100a9a00add03d880027a020b4078b3016db00f8613feb001bb008cb0447a0100f003e3006c301916078a80266b00634003eb002c40191301fc201b00035d8008ce12334005b80064a0112c0048f0178e003ce00b24009640893600473005eb002e600abf017200037b01ac60096f0852e033a20057f03911004fd007430028001a7900303022dc00b4d0043607dcb01513078b200fb300c77009940da77014b50096a017320153b00abd01514006c8005f60219d00ca0003e601bfe004560150b12367016e11231b00a9f00ac3014b203fe9009050257b0046d0042a00a0e018db0022800253037b300716031f60195d0847e0150c009660093a0056d016e7038ae0099301808058830099501668033400098f015140053d016b2009e6009140091d1358c009c100484005bd00a19078a80090e0253d00a4300cd5014b5001cd018030093600f1f0151402841016b3005d3036e4003720354600463035260092300ef8008b40862b0153b009940180a0063801bc300469034420069a03fe70179300447005b4006b100301035cd017cd0150c01a3600ee90789404292005f000a32004c50034c00a2103dad001820040500a920104600452005dd01bec004aa2bfc600d1c001e5018890160a2bec800b5000fbd00a9f017bb004b900f5f03c090334101766009080051e0128a077f2001030091d00854084850188a033420167e00453010cf0153b003eb00bb800e8e0341b003f205d5c016c800e5401bdd0064a0160c00a320097d00948006e20031b045f900480009cc003b50077e0189900cef00b670064712895014b6001e10156500a0b016b20175700c350399f0261000afb0150c03a050089307ada012ee004e901720086c6001cd0057a084840111e0026c0091b01e0201600144b0036e40057f00cae01a4d03d8b0334000f820055a01908009c400d5c0098c006d9032d00040f0044d00ce50294d004ae00f86015120067700507004b500f92001721233400b2e0020300a88001a00107000d9002d6800a3901bce005c3008ce088a60174c088a80171f036e40321104318014d1005540070b00de700489016d9009420033c023f90029e00647033b50019c016c7078b101b310165a03f7e036e1002cc094930059f00fd000ac5006580072103f4c008ca0021e018320164f006e4016f612367016bc00e4700ae8001ea0372f006970399e0257b0354d003f10170800b6b07894016f7008bf037b5031f6017720197e304370099d00a0901657013730180c018eb01836002da019f4006db000e207aad009f30056c01a0c026c40171300961009f40096f07dba0034c07dbc00659012fb0023602f0f017b6031f7034ec0159d00f450028700ba700a9e027cf0044b0041a00568015b4009e503525009b3016bc07e9f009dd0160005ccf00314039b50197d016530025000f9900114006840101103896002cb0058d035cc003e404caa0047e0019e00a2801a260412f00b8402509004ba032ce007a30150c07bbd00cd30075800451007400171202455008bb008b7014da00b1f01f44015ca00d5e004cd023d9009200024a00d4e009dc0351e00972015f10050600208032e3009d5027b0009350197d014b700b63003c3062170025f0048000b5c016c7017a3004fe004c9009b601dff003460096a00a73005140171300406024a8032d10803c03414016bc012c50041c0161101711015a40035c01d7b0039f0025300e1612360009fb00fc50178a005fa149e700ad10017a005e50078201c1a07ad900d6f0043e037d200716002d900bdf008dc006ff008bb00673005e502057009f10171301563019bf0156b0041a01a39002410800f002c3001fd13fef00a7100358009350333f004ec010dc0097000256027d400453026710153b018be0032c08c1a0054f0091d0077300e08005420022f00b380014e011870022c009b90109f00a9500506088a600609037b500da500ba8003d2039eb0044b00ffc004db007620053201801002540028703438016d200b3600b85078b1004520391f03204003e601b1002498032cf018ec07c4000466008940104801600036fe006fd0179a0083d031ff00f45202ea014e8006fe00b5f0179d004a1031f6025ea005f10170400767001c4015a40032f00c010171e0850b017720102f00947004c60078400911007fb005260534300209080d90098f00487006c7008d301a57003cf00fd2014b5027890034e001eb008bf01a270037307dbb00a100040c019ed0334e0048f12ab60072c032e300f56006bf015050068f001270032701aad0279e002f500e64035250055e09986014b20027003369005d4037b3033b5084c7007530096200758016bc0062a00a1d005e00096b00ab501fb62cb04008ce004310039107ada0097a00d0f00a4d003840334000a35000b7036760320007bbf006462bf820057e01578015020037e0373f004b400fb4015110069b0090a01cfa009f40045f0096a018540257c0041400ad4008f7038cb0059e003e9007720057c017710197d08484006a600fe800d270025e038d50024000b2f017a300e700155105a7b003c30053a078b301c38001eb01711009560177a080360094b003c4006c7009f2010ac0170b037930029301a7601649007110198b004d301527009fa00acb01eea031a800a2a00432008ca00945010230042007ad900449039b500b4e001e50867d0057300676002f50111b015ba0789d00873001c601e4900393017a1017a001a4d00ab8141d4009b8006bf012f2031f1004440094000ac0009f1013d000332008d60107c002ab0057d02670006780177001fbf01aff002cf00f0d0049f1233700582003f50049c0289d00897001790351d00c420093b00558088a700479019d3002e70041e0350a08486007df0107f03a0800a91007410389a004d400a2b015a1038d700b350064701a3a0d53e014b1004ff00b82002ef0227d004960106000ad500b0e015b5001b003f970154b036ff002df1282c038db01539033410091100f16003e600b330031500768002f202b75031f20058000fa100a94078c000443017e7016bc0986f00cce004250094c007aa015b9006ea0120e0051400ab0006d50177205853004c40162e01a56015c00097a011fd00200003ac004ee02496009020046007dbc0036912f8c0051a0038f00bdd005f912ac1016490184e
    else
      if Nat.ble x 11263 then
        if Nat.ble x 10239 then
          0x2bf6f014c3016340160900abb009d500fb90059b004600261300af6009dc03341015f6004ca038d40038a0014b0177800e6e0197d0848401d7d002690167c0089800f8600849036e4017a300e7e015650187431c770039200a880198300a4d017130091b026f5002cf00a79017ed001a80122100269016110069b043d9006e300b65032e3002fd128950065e1236000a0a00944001f40206f016bc008d70107c009700074c001f30075a0033d086c7004e1008ff00a9c00a660022b01a3500d33008f601e000059f01713144b1002b60162501a4c00d160021700ca5001bf001fd0091113ff00091700919010e4008920296300261001880061b0347302671036e401fe20052b00f91017e70091e123ce00a20009d5000dc037280069704e22003de009b90095300c3700b3e0174b00715002d401c4c003e700188016a8006fc00ffc007760390d009c2004ba00b17031f70236c008bf01874008ef009aa008ce09c11005b7002c60080001bd502498005b40166f031fa03f4e004da00314036fe0043d006980164701bfe00f451236600ed7005ab00c55004190175800696016d9015950354b001a8003b607958014940046e007e9008bc003bf3046103339008ab0193500d2700a1b010d3008120020901834009ef009190163f0169001a570092800aa2014d5026be004ee00698016bc00b5b01a270159200b0800400028b90064a002c412cf20040500b820159c01ab90150500ba600526002850276d003d7027500200a0343d0044805d2b005f200d6600534032e2005d4004de00848005e301a980029e031fa00c24006e7009c10389500527017a3035ca033330015c04cab004dc07ada01a2500a7a00507025040040b003e800f5d034130320100cd2010ba0048a019f000e1c001e903d9a01aff00f44017de2bf0c0099500d5d00a120171301886009d102960009dc00f28007a114ca300a34009c000368007600057c009350852b005ba01b1600aa600188038df002b7005a4016c705cef01eec003e40068c0023601e090034201a7900514037dc0022a02a55002ed00a8d00ffc014f600a7e004bb00afb0091d028220031d003f00198c03341015041235f006830048a01788037df0025e149e900b850102300781008bb00a9d01924000ee0029b00df70867e0061d0097801124015ba020f7008cb0019a00fa600962017a101214040a500b8701a370093a0062501636032430052500a7000bf60249808bd40018f0029b00a5f01055015a3004c700b12002dc01d1500b780024500bbc019841233700a28089c90053a00b360096f0044701192007ee006f800a94009bf004c5039fd002750096b00c9e0096d084860044b00c0c00a91018240047a0016a00a340043a01eec016d20337601a3a078b0009e7004d70371900251006f802498008b0016f807c3d002960048401bd203f510151300a9c0167801948123610159a00499005640062800aa201757041a9002f2025e900bb10046e017be00b41078c0002e1032e2016bc085060096a014b5004f800819016e900d32010d40025004157036e4003a40585800a990161b0031f07aab00cff00fd100988000e60262d003030249601a2603414003d112bf7003e9009b601825009170057f0063f00be60046300790004a2004dd00bac006950057503f0f0054b0257c035240351e014b4098db0058800f89005d3014b200976084c400448004110108c00d260159000a1c038fa002f10363f00311003f5013e703d0a01a3907ada043980097700a490372f003050335200a58018f4032000098e009d22bf7500b1a004d2015e501661018a600a970163e004fd00d0600da1001e700edd00e86017bd0185401ae1016bb00a5e00a9b0099e0385c0046c0385d0057b00a15004aa09e84008cb002c90789f0071d01022004620372a0061d05b8800680004070184600bab00cff01bf900a4b015140056900a1d0153a080380049000f6d009f100955003aa0379000443009c30192f03cba0018e014b61238400ccc0344100a86000d1006f600501026ac00d2c01cfc0031a07ad700d720096a037d2036e400c6e0054000e400848614132001ee0092e00c410389a016bc036e400ee60033e02717008cb003a400b27016db016140060a13fde0092a00abe006ca008940138d015eb009c10045f03473015130107700241004aa015e503406006ed0060e00ed9005b0028a0002c70044d00c7100454016bb0081500ebe078b1088a5032e3002ef036e40022901ac708484006fc006c303a05001bd003e8038af017fd004fd015a0017a900f280d54800a28008a80175b0094403a3f036e10355f005970105e03414015400068d00b0c016030154b004b00062a128250056a016db00934016e20093600a3401786002450263200a9c002b10354c002ce0170500b2807894003d7017e6003ef0034f085df007d90847e0073e011820153b05c2b008b801514007460045b009cd006ad00612008d201509002b20059103f230040a008700249600bfd00f2707dbb07bbf008fe12f8c0078f024d7006130091d009dc0184b0047c0020812348005c600b690084902750006ae03e9b003ff001c800f9900bf0078b001b48058f0004610335200ade0153a0090f0338000fec0158f0789400ff22d128014b500a5b00f18017ce00f28004c207ada003e401c7c032040019902509003c8032d0019ab0384900f420094d00466001c4024820090d0190600a5201b290043700fdf00aa20153b0186d0066d01758000d301977003f101c2e006630044200fe40051f001d404bfa00c170069a01c550093d00f2805ee9002c9078a001021004ce0027900cc8001fc001cd022c105a7f008ba00b4c01a790027a0804e003400012700af2009ce0803e03415011e9004030160f031fd0039c0186500af700d84003c403341007cb17108005e20096a009b700c6300aa800e1600276003e607ad7004d70039300e1200296037d400a740867900d67001ff016360094207cd7016d900ffb0031d009b6003171408d0027400297016c600f85078b40097603288014b2016ab00919001f6034490043500f42009a601048018290266f036e40069a01fbe002ac01912007000198300a5d0110f0040b001cb0186a0267e0019d016ba00cd60098e0898e005870045800670007ee00d6701ac600c75005940102600d27002e000b97031fd0067f004fc00462009d2081de0098f00ad100d2801b3200fb40320400609003f50282c00a1e001590935d006f0002cc0035803f4e0156b00703002fe00894128970076d1236800d5b0071600a140a32f00c73005ff0174f00443003d80066300bb600422018d9002b90033f00d640079c00d67085390081100fec00b6f006f20011d05904004e70180900a05006fa0016c07aa90015c0043001850009b8014de0088902c2000ae90837b01592003c8078b7010480182803bad12abf009ec00c6b01b2e00f2800f2600c831234a00a8b01601017586a265016bc00974004da0086e0098e0180a0104d006bb033d80058f0041408484014ee00822032b803e40078a000b0e
        else
          0x1022003120176f0061d05ce8009bd0091c0047700a8500e25002fd00a4d01514043240177a001e40803d0035b0097900514010ba0053e0088a01542001eb01d7e0063a01afe0334100eec01513149e70153b031f20383f00708004c900a900046e0097200e56005d20096a037d3002e4005790867d0053d084860112200fec009e60205c0043a0389a00961008d1004ce040a2003cb00202078b3005670183c0324213fef00572012fd00b780020b010de07ca80151d01054026970151300b0201770017de012060065d0334101983006c70062d089bb00568004690096e00c71017230069e0109f0153b00b6e006b2001b900da70067b01ac700a6a039eb033a200c0b078a0004260181c0053a017fd0044c031fd0041205586006b301514012e800a1201655002a401b1000a6d07cd700ad40018a00956004d5004dc03f50036fe0095201676032e3016db1236200912016e2006270074b00630041a50026e002b100af6035f7003dd00da9015a5002120994d006a5000e601030004d70847e00819006d20158c010d1006c00151403e7d0177b009cd00d6c006c703340166b3001e5005cf00af703774006ab01772009cd002ae0362a009440026d01a0000676024d7003bf12ab7009dc00bca0192c0089a00b3e00a1e00ae10069500e06008ef098da00608003f200a5f00a1b01552005a7032e2001a8084c6005080011800a3b015a80334200d2500a9101a2b038f800b9e00572035ca0056d017ce03d0a008df00b9804395001a80048203772024df002f500a1203676006be2bf81078a80096a01802036e4019bf020280373f004120163c00db001f6c00f60009f70175800e8600479006d8019a5004a003342009e400ef20051f0047d0078c002ac0853b031ff001e100fea002600164d0071c038d6007150372800306004ae05a7d0099b05a7f00b980789401985080af00a81008ef00de3006e10047600ad5005fc0058b0379f004220018f01a77002d3009db03bc40198c006bf123821231a002cb031ae0096b00f0e004da00b9a004d301cf70058a008940131900e5600275036e30867e00ae5015160150c001f00789f0045d01a2b0389901bca004c700ee5031fe016bb01a3a00a05078b4016db0111a00886748b100de4004a80083003414008f8015ea0107d008fd034fd00ed6000c101fc00043500f57033410105a00b2f00ed7016af01514028a1004b40267f0053c03a0f002730137d007f8016bc03c28004eb00719001890350b014d103a730023e0048a00741006e200425017fd031f700974017a8015f7006be0d5480055701d99008f600bc2004830355c001b70022a0367907bbb004e300bf103f97002cb1282b00260003a50161d0168f12368016e100c0100ba80178400ed50057202737031ff005320030700e8000b6c05d98003e8004dc031f500c8b00ae4031ff008c800914016a9004580039600ab2015f8018090043505854003b600493016c80153b01200006a000b45004e9031f70027612f89003bb003da007e800786011720079700b380155501852003ec014b700f56009a900b2e0072a00aa0017580274e0178b0097404b27001e3009a200bf000ef10062f058ee0026e0044e01b2e08485014ee0338000de2002e62d13e01600001b4003e400a35035cd0394601bca0020607ad80047d00a1d0342f00adf0052d009d7009280042303842015aa00b2f0068b032be0071100d29016650010401c220068f008bb2bf390096b00b4a007120180100a4701975006170018601a3c00232015f7006de019050022c05ef00098f00449009450212200a64002a300ab90028400d0f004c4015630346600b43003b605a7e00971078b401a770189c002240805000925024a900cec009b6005be01bcb005680042203c16036e3015a500af601bd90021c131b5016bc0028a01c9b009190175700e740258100601004170351e006cd07ad70043e010270029201713007170e01000591004150069e00d3400673016d80389a00d3e00f370037a0039d03d8a0094a01a3900f8513fee00f860328600514009ca013a3005920100f0089507bbf008f4025b0014ed00399005fd004a901649003f2034100054f01d520092e00285010ab0372900a460267e00c6c002b0009690197c002dd0889d0047b0172000719004ee0061300c71001d20056900d2603912004a5031fd018a000281081e2003fd0041d01a0100966078b201b320397a0099400388002f8009fe0127e0166800abd014b00050e010480b919003e8003d80072401bff004e9007b2016fe008ba0183d014b5001d203f21016d90257b0052d09d5e0092400bd800a8500d1a0189c00a45031f600b76004480056405969005f7001f90086d00a940389a004d700501008f507aab002e0003250066c009be00f8600c7e037360037f02494032d00012d07db90039800afa010470062300b4d12abc008f9003ce01ef601808003db00c8200c190127202863005cb0011e00a6e00af7035260351f07a82008b40104a00ba30099403352004900197d014ed015910086c03c650049e004580042100688006b1002cf017ce008ce094b9009dd000f30412e009b900a3200a2f024dc00928019910096b0016701adb0098301046007e7036e3015026a148031f1003b60349c0172200a4d00b4f00c370041c02046004970089303584005c700923015f600ef000f850385b037b5008cb0215900a8b0848500a630028d0065a0394d0056c000c6017b30170200e710098505a7e0092501ea5002e6001c4017cf036e10038d024a90803d00523009b807bbf0093d018a500b3f01712015a4002be016490407d00a6f006db01792006a9012d1009b100c5e031f7004ee0092e008bb01e79004e607ada0091c088130172000652017bc00470011ce002310111e00672004e50045f05fd001f6c004dd0163c00e9001a4d0021201030009831417f006060096a0045800a07009270100e034130091d01914004e000f860266c0090a0067701913005d800438035d5003b3001bf0079b015c7004150048e026f3008dc0894c001d2001ad005de00de8088a800ba400da00321101ac4008dc0030c036ff00ec2006590050a007ab0389b0e05d002a50065e00c0f0337700ac20151201b32014b20096a016bd00111033a50070c00fd0004600da7a00666005600051600994019070056201648004420168e0029904871004cb005850078603d9b031f600676004a20098e018df008f60011500c42032e30171f0071500b880197e0847c016370091e00a7b00247010d4038ad015f8006d50587f0020d003f7036bb07aae009e60056f0096701713135990197a005ea004640341407dbc07bc00183e002cf0253b036e4031f700c4600aa500f4500935017a100b650283a0030500719014b500581015b4004630076b00438014a200898014b2037b2001d90335400783084820041a03440002ad009eb03de00068303896015160197d009d704735009810031900f0a00aea01992006060048400ac303daf0058f0098e07bbe006830066601046032bd0193101bea01770008b7
      else
        if Nat.ble x 12287 then
          0xfd30048503c0d002500046300b0101939009190038500a5b016bc01d9a0059d008ef07ad9004b10052c00ba2037d30071e0867c01a760040b0111b008ba00d350045c00b84009a601bc7003a5001c903d3e03d8b0094b00a0500a68002bb13fdc017130040c00f08032d00100f034140137e008f40107c016030041600c9e006a70164900434015290159200f0500d1a003c40096a0107003729007d000c6c0021a0374d0098e0039e088d6003a200590004ea00d6500bb403509003ee0055c03a07003550391200afc01713003d70d5af0051c014b70069b017230094e005d600988004520361b0043a016bc010600039c0159207bbb009390106903f9601714003611282c0023201bff0168d031fa0094500c40002a3002df00ca50178a016d9031fe0351b0041e016b40069000435017e7037b50071e00d220854e014c30083200fec00b2f010d2016000389a015f80069800d492eb7000e4801592008e400716009be0067903f240043b008fe00ae8000e907dbb004f700a110073512f8c00b4d00b360034d003ce01861003fc01750009a81234900320037360091d0153b015b3006a000af70040b031fa0048a059e7006ae002010335301771006140848400925003ff00d45078a00055d2d13f014e0006b100a3500ac700d7e01bc7001bb0015b019b3044cb00aa2014b2024de004260384700405001f30163e00626010460391b024830178d0166300adc003f9008ec019a200a73009c20162a009e50612f0020a0089300c140351e006400098e00fe5003fe00e1300a1e0054d01e9100695084850159005eea00a6f0072300852003a70155e004880114800b420150b003c00809f00892014b500a9900627036e10092400af30047c011e8009280027f0161100369007ae036e2017940164901bd801b1d004201235c002fe00a2e00918009b8036e40257f003c700e2a0351d01c1a004b9004ff00e11007d708677004d0003ce002f4008420111e0134b07beb0045f038970058d0089f00eb200bc001a4d0094a016c700d0c13fe7014b000a4100aa80050500a0700ae903414002a107e2a078a80012d02826004380095b002c90232500ad40340e017f200260011d20066e00ccd037280178d0096f0897600aad0153b00fb90064a00a49006af005e8001a000db200a49001b2010280048f00a6f08b21007420389b0189f017a30056f081e300a2f03377009650045f014cd03976002380011202496032cf0068d0166807c160065a03f4c004e6001d800878017d00164801bff12897014b6016e01231a0047801a5a0053003a08016d8015b500b0009d52004850093b00b2600c47032e3006d700cbc008df0083b0150c0011600b86007b0010d40086805904036e4004ce0182b008b307aac008ea07aae009bd015ff00461094ed0091c0089d01a260057503414008ce078b80047712abe009b50033000fb8032e300a970207c00f1e0065700b41016000066d0274a0036e015b400af60049d0056107a7f00200014b200c7e03cd10011e00508084840059604369015b9001d900b7f0063e03896007690360700930017cd0150b014b407ad807894019920053a006c10372f6a2370040e00e2e0322007bbf00ab1078a8032df009f503a2b00499001f20353500acd014b6009536a0a400d8c00c1900ac9004dd01b5200ad000b20004be0224f0044a025ff008c3004d4005d3019a600d2b00d2b02313003a70394f00a910022a0075900b16036e4009ee0341a016d305a7d0251d0065307894003ab00a4d036e0009bd009f4080390038f001ee07bbe010ac0027a00acb0387e006e3035060154a003eb015d000b90123601231b02414003be00c5c0178b009e40096f01529007f0004c500cf1009ab0880b00335036e40096d0058b00a5f0150c00d3e008b7038a901600008cb022d70041800eac00da003d890047600fe30097a003d413fee009f713ff000d7003b3f00988047320069f009d3004d7005e80347300d7800a08004b40364e0016f003771233600a7200d8c016000169c006f3026f20257c003f70893d008ff0101000de800421032e300d9c00976001ec08484006ce006fc00ec103912009c201934003dc0040b022fe031fe016d20337707dcc008ce01b30015ff007a3009b6017710249800696016bb034150da63006770178a0160703700007b50056201bfe0047d0229d016bc000de00b440044b0175803d9b03fea0159e004a000f2f00298018df0048e01494032e203a99003a100dc70042a0098e015fc0053a00fde0028d016e80026b05e0c0034d001fa01668006c80047207aad0153b009c00096600556006981359a0055d01a2703414005e4004c4016dc000ef003ca0371012ac10047600aa40174f0028c02a8a0059200089005d300ca9027500178c035470028c00769016bc00b3b00ff501600032e2001550177100a870a3cd00562031fa0158f00761009d001600005ac0029d01b87005660014201c3a0038207ada00aea0412a03204003af0073800a0203ddd00bb403414006820153b002172cc03001b6008ff00a27032e201aff014c201818009fb0106e0045b004250183f002e20159d00af50351c00802015f6078b1009c003859004aa0087600e6d0069400a0e02392003be001500105b038d80025b036e300b05014b505be500f28002b000e560050701a79015ff005b7002a0026f3032d0008b6016c8016ce009a8003cd00383031fd043d3004e8017df005cc019a003342016bc006ce0014000e530064a002cd02db6005f00025e0096f01c1800a9d005ed0056a003e6086c8002a30867e00a6500f280065b14564005780098f0059c00b490049b0030c00c7d002c701060008ba00a790191b009a80320413fef0039402498010e300f2700167029530048a0104a03473003e50035e01fdf001dc00892015fc00b8b0198400a2000b9c0053a04871006ae0040901bcf0351e00801017f8088a60049500749037b50069801b3f031ff08486006fb00be100d2730fdf00a25031fe0068d00a06014b5008c6033b60048001e27004630012203f7f006b40032b019e209494016f80166d00f4200a6d03f4f0044b03f510043c017990025d01e910049b031fa00d7300a66005bc004180372f00bbf03c72004cd0045a0171200af600a950149300c26005f000bfe01771014b530463003380094400d2600625006cf00b3700132001c800e4805858004de0169007aad00958028c700411001b6009750046e02496032d107dbb0035d00d91002cc009c00250c00b42005e0002ac032e201b00063c7003db0047f00bb600ade00b9b0067d00568004aa00e1e005fc003a507ea000bd900f89032e205cd00057e006cb00b07003e600f9b0027b01638006e6008fc003dd04cfa014d6002bc00b4200850033660030d00acd0097702598014b1008b7032cf002a9016de0341207bbe0151d010b801603004d201bde001cb0180501aff00a97033422bf08003da00a190187200dd000e87009d100d60016bb0161b00d18002820021600c9f0385d037b5027b000608085290078f0026b0197d00332
        else
          0xa120093a011f6017bd009ca00d09035840066301d3a0153b000d1039f4008c60071803add02159031ff02311006be00445039500026b038d900b16018bf00178041cd00a2b0098301a1c00eb50046700263017cf00a820813300310008a200a6f00f6c004c7010ab01fa5031fd0387d005f4009ca03506003de03bfa00b9001849004b002411001f3002ce017f402578005f00152801c1a0057c08811002f2000fc0065600c820867e0197e011220065b00d3c0153a009ab03d3e0171500b16002320156a031fe05083002b800a790183b0163b032040189a0044b00a52054ac0021c001de019160066e0104a003800266d00a8f002f200a4f0066e035d70031e0198400999016bc0057b08a5f001e8001ff005d6013560351e008ff006020072a00dae001830048301ac500adc031ff006af00ffa00d270391000ffc031fe02098002f600a62031fd015390068c07dc9003c70042c016fc0371b006b501770032cf009250da78006be003b3007440161403f51036ff01681001fd01bfd00f450073e02382005ca0072e005e6005b600e9803fe400444031ff009b90170500c6e005f100c44001f10397c00310003f70847d0159b008130053a00b2f006cf016e700294001a005882008970585900e4901afa0013e13597014d800443005e2008090046e0046b014b7002300177c0042c006710253d0154200a8e12ac000b8a01c7e0174e0164e0047f028410065d00acc00ca90153b002650354300407003d801a0f078b000bfe015ff037b30036b0886300ae40089103442010a100d2600a1a038f00029b005ab017a3009ca017cc00f27033660038100b2f00467080050096b00e9800361032d00091c00ad407bbf01eed0331500a7f0010201beb004bf01661032e22bf6f03342018170089f0047700fbc00269012ab003e70257b006170571a00552008d1005a00041800ba4002cd017780098f01ddc0059b0023801746078a0006ce038d8005a30047f00a6f017e20091c05a7500d0f00e28009d70091200989006450039c0017d033150803e002a3016ce0119e0053e043d90096b0019800b8700bb101afe01c271289601513006cc00a7a031fe00cab006c600490005ef010220351e14882008940029c00488037d4006470029e006c80045400f45015b90012f01e3200b850389a00b49144b10042600c7c00ab80075200ca901597016dc014b0003da004800295d00958003ed0058800f5807bbf005e80060500a4f01ff8008ee008a100f920150c033410156d12335009850092701758003210267b0014300c6d0351d0041b00a9d088a2004c900269037ba00dc0004da031fe007dd033a20395e00ac3002480054f005a7017fd018ff0236d0042b033b401a390151401b300048a00c8a006b400af600d5c0948e002e3006470050100325005d200628036ff008f802660019480024a1236700aac016e2006f700a9f00ac90372e014b300140035ac005c00351c00af6078bf00a4d30461016bc00cf00181000e630041c004ab015f30033e00a5f001ca004d901835003010041e058580161a0334007aab078b400625026c4014b1037380046d009c00031807db700483001c80105401602007ca00b4112ac0008a203c9100229008f900c6b1234a0098500ade0275300db9005660257c00a31008ec018e300edf00bd8002bb00ba405cc4014b300253015d2008ee03947015ba00c25016d9006b400993003e803c8900ac5017ce007a804cab00ef800a0900f860045b025090037d024df0032a0116f00242081fd00a880091d0076301542036e4002d203d9a031f22bf0b003a9014b000d5f0162a00ab400dd0017bc00ac800cb000f2f0334201c05009c300ef100c9e009dc0022c027ad0020c0022600b03010c70026c00a91038df0071905e08002b5001eb009310156405a7f01a3a01e010198500a4b009930093302eaf016ab0043b001d000f6b07bc014b52003e80096a015b9019a100a8f0154a0198d0047c00dbf00d020025202194009b800c3700409149e90044400455009340151400e39006f300ba30035700c6d004ac020e400279008b8006c2078df016d9001e700bb8014b5040a4004a4001f601a38016c700ee10097a016130088613fed006f80041d015cb0011b0341407ca700925004800269400157002a9023a101fc2004280065c00abe00b2f089c800fba0044c00c0b0178e0267f0257c01189008ae0109e078b1017240060b005c90071900b2e00adb014d1039e4009c000a770067b00747006e20056500a4b002600542c00f600047c078b1002c101b32009d4037190036501b0e009280043207c4000a0007bbc0064a021b60042f12fb20059e00498032e2015420168f0093c0056500604041a800266014b5025e900602004430351b0170401927015a401074005920850a005cf00c880049e0098e01592006ce00216001d0038990058c015f80177905858003b607aa900ced001a900fe7016130097a037730262d009190094e00f5f0334200a69078a701048006760154603a2020f7100647014b700b6b00f1f00e2400a1d016110021f00cff031f6001dd0354e004880076b00a1a098dc0052d032e00171f00933084c70096f08485015a70129c0039d036550096a0046500d00004cd00a33003c6010a400948043960054d0053400a4a0058c00445024de032cf0052f036750117b00b452bf8100274032bf036e3031f6002b40373c00218008bb00b982bec8006c300a9b00de0004b5019aa008c40015d00a5e017aa015f7078b10385c008c600770031f600898094bc01c5d0165a001250789f004ce09a4d0024e0156300e700341b00b4300f2800dec002d600b30002f7000d300ab1009a2024a90043c08038015920054f00643016bc03793009f503a0a0040a

def policyWord53 (x : Nat) : Nat :=
  if Nat.ble x 8191 then
    0x1040048040001041051001000141041000110001501441040042040081041000008100000000040039000000001001000049000000041000002011041041040000040048001041040001042000040000000051400100081402051041501345041040001000041040200000041181240000000044010240000049000441001001041040041000001041000010040001010080004041081000040001241040000040048241401001001041051011040041000401010141e40011040000001041401040001049040040440501041041015001001041041000045001000000011240040000040041001443000000042040040440049000540001001284040041000001001000101040041450244001041085401040049144000000040009040041000001044041000012001040001000000c4101024000207108100130000004204000040001004100200000100600900000004008000000105024100124044005014144040000800004004000100100144800004064244105000014124100001004028105104010404104144000000804104000004040920040100100104505100000000104100001000104000100004001818104104001114104004000004105000910400140104804100004500000002000024400000000407110104000100144004024040000120044100000044145100044004100100001000100105008040404100044100000114104000100000924041100100104505100100004104040101000004101120000005108044001000104104004040001004144100000104104004000024500100000100004004004000004204104000000104001000040104100144000100044004904000004018100000000004145008000005010144904404114004000040000904100000000108405904000200000140801100104801028004244108104004000404105000000100108140201100204201000140004004100000100024105004044104100144005000000001105000000100044904108004104004100054110100101101004105004404005014944101000014004000000040908004000100104005100110000104000001000104401020004004a10104000000105104000444101908144200008104a000041100045001000001000041001041000040101040000000050000240440071040001000481282040040040041081000010048401400040040041080040040001200040000000040000001011041045001011040041000401000000041015200001419041441041001042040000400004041001101001041011040400241001000000000041400000040041141041004000041040000000041100448001000602041041000441001001011000441402044141041081441040001950041000040109001040000001040051040050001041040000000e4004024040201214144100100904104000040000004144100010104005104000004500100000001034101004440004100104000000104200020040004100004a000001041011000000441040000015000201441048440051041441040000240040000040000040001001005001040050040000001440010001040041080040051091441040001046040000000000051401100001402050241001245041000020001245041000001041001440000080251050200000041000402001001002040041000005041400000040001001080040040081041040001200040000042048040401001001044051011050202000441000040041011200402041041441054015045040004440000041401014101445250300100245000000000000240011000000049041041000000041001000440031000100001001240040040040040001000001040042050000002051080401000041000040000000009040001000101041041000000001000009000000648010040002004081041001001041040000400008011002000001046051000000045001000040010008010280440041141040000001044051000000001000408010000041001050040141041001018058041051004040041000441000001000040000040409040001151001041051001100000081000000001045441200040050081241040001040440000040110051401005001442051040000044101040021400245041004000001141041000000041040200040078001408000081086050000000041001001000001082051000040051081000040001105001000040009040001001001044051201100041000440010000041001200000042081440000005041400000400050051401000001042051040000044001000000000242000000040051041240010001040040080401041001100001001440041041000040081000000050501450085000050001401054049141040041040001041041001001044051000040001000000400001e4001114004104008100100000504104000000800004110201100104224100100004500104004000160105004004004104144004100100005104040104110044004101004144104100004124100001801024105100010204104144004000104004000000044914000100100104004104000000104100901000124000100005004a001001040000002040000001001041181000081042050041000041000000000410041000040100041101040000000040010240400039240009000081002040000000101041000010008041041084040040181240000001040040001040049200449010001040051040000041000001010040c4501100440101901104044000104100000004000105140200000104105104000124100000000101120
  else
    if Nat.ble x 16383 then
      0x40000004000100008044004108104001000120004000004004904044100100104505101044020100044100004004001120000205104140104401104104004040000114140100400124504004100006500100900000024001004400004004104005000004000114040007100104000000024804004000004100100110004004145108100605500040104004914000000004000904000000400100104100000000100000000000064901100000205808100000100104104000040000000140200004104605900000004410100004001000400024040004114004000000904005100000000100040801000004105104000054100100101100008104100444404104144100000904004000104040904000101100104505104000024000000001110124504028000005808104105000504a040000100111051041000001442051041100041141000021400240000000001041101040401000040040200000079011041001000086040000000001001001010041000450240444041001040044001144001000040009000401010041044041041000001000002010040041001201000041040040000005041040000400058051001001081002050040100041000001001000c4000004004004104104801000004004208004004100100000108104045104104004028000000004000145000540205000144104000d14104004004000104000100000104404100010000104100010000124001004004104808100140100004104000040000004040200100104227100100004904104000104100901008004104104144140140004001104040000100044900100044145104100044124100001001004505000040204104144100000104000004000004904000100100104005100100000100000001000104000000004204810140104000004004000000000104144100018104205004100024510000000000024100004050007110104800040004001004000000904000800008140204004c040001081000010000041050084000041081240000001200000000040449040001011001400051050000201001001000000040011205401049041401440005041000000040000041441010101041051140002041040000001001201010004440040041440000001040041080400041010448001000242049041000041041001000000001450044100051041201040000145040000800009140040000100044041040040051000009000000048000040002011041040000001140040000000002041002001101042051040000045000040040011248050040000051041440000011040011080400001040440020001042001001400441241001010000004045040042051041401000000141040000050001001201001001081041042040041000081010001080050080040051001441001001005040000000001051001101081444041041000345401000000000201040040000041101241000000040010200000071200400000080002040001000041041400010040002050041140001181440040001240040000040048041001001041040052041400001000401000040240011081002051040041040015049000040440409151401201001042050041400001001008000090240001000000040000000044000140000040400040201449001001204041001040040041001010000541050040006141081401040081144040000400001040040000001040041000000001040001011000041040040002002081401001000041040000400010040402101081042001000000049101000040001040000040040051140400440001044000000000031100541000040241001041040141041000040000041040040000041041401001089040040001000009040001001001041051041100040101440000001045011280040058000441050010140040000041078041441114001441049041000065041001011400241040000000071181440041000040040000001031000408000080401041040402241041081010000040441040005051080041000001145040001000001600409010001244041200000041040001010241040001240840041050041000001041050000400009191045011001041041040000041001001001200240000040040140001041491000040051000400041011140001000440041001000041180041040000001450044100040001441040001101040000400008141040001001044049000002009000408010001240010080041040081000000008041040000000000041442100001006041001400048041000001000241011040140041141440041000080050040401009040448011080441040041000441141001051000245040040104041141400044001140040200000009000000100001c4105100150000004004101100100005000004004904100000000001204000004000009154110008104001004100004110000005100024100104000007100104000008104000020040000105040100008100204000004000104100001000000145004000004118144000000104004000100044010004901000104504104000004000104940000000001020040000808104104101504104000040001204104100410104025004000024104100004000024000004004004104104004400108105000000000115004000100144a041041400440201000000040441450040101051081041044001040041000010009100040100050044041001042001101048000000c000512800420400810000000080400400400000020910010410010410010000000451010000010012410100404000051414480500010400112804
    else
      0x111001201051010100001081000010001040011000050019081001040000141040040000039051401004001440059041000044001000010400245001080000031001040001000051000240000001240401000000641451000440041001001010000001010040044041080000000001200041000000009240401000001145051201040041000402010001041011200000041080441010011041040000400010051001000001141040040000045001000001000000008040000042041040000041040040000401001001440001001640041041000040041001000000041450080002041001449044009141040001040009041040000001044059042000001040408000000c0001020004240008100000000004004000040100104140200100204205104040024400100000100104144004004004100144004000000001004040100900044004000040201005100054110100101101124105004444004008120c014001140040040000409000000000001200052001100001000004010001c48011040050049001041000000041040000441011091400000181046000041001041101000051400249010040000041001040000409041000240430011250401001480242040040000041081000010040001440000042041081140000009004000001001040100001001001041051001040041000408000000c40011040001041040440044005049000000401006041401001001041211040401204001000041000040040040140050041440044001000040100040019140542001000242041041000004041001011000e41440044000051081001040001115042000040009141000000041c45051040000001041048000000c400502800100020814400000000410400404000020114410101010410510400000490c100000100c05a050240400041141040000001041000040408071000048101001040001040000241041000010000002441140040050001041040000140040000008009000001001001081049041400040001440011001040401080040051201440040001040001040000001051401100001441049041000041041000010001201440004040041100248000000250050200000001000400001040002040041000101001

def data53 : Table := ⟨5, 3, 6561, 536870912, 222382488, 882491319, 19, 42, 2, 0x50,
  potentialWord53, policyWord53⟩

private theorem part53_0 : data53.Block 0 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_256 : data53.Block 256 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_512 : data53.Block 512 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_768 : data53.Block 768 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_1024 : data53.Block 1024 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_1280 : data53.Block 1280 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_1536 : data53.Block 1536 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_1792 : data53.Block 1792 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_2048 : data53.Block 2048 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_2304 : data53.Block 2304 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_2560 : data53.Block 2560 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_2816 : data53.Block 2816 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_3072 : data53.Block 3072 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_3328 : data53.Block 3328 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_3584 : data53.Block 3584 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_3840 : data53.Block 3840 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_4096 : data53.Block 4096 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_4352 : data53.Block 4352 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_4608 : data53.Block 4608 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_4864 : data53.Block 4864 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_5120 : data53.Block 5120 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_5376 : data53.Block 5376 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_5632 : data53.Block 5632 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_5888 : data53.Block 5888 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_6144 : data53.Block 6144 256 := Table.block_of_compute (by decide +kernel)
private theorem part53_6400 : data53.Block 6400 161 := Table.block_of_compute (by decide +kernel)

theorem data53_valid : data53.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append (Table.Block.append (Table.Block.append (Table.Block.append part53_0 (Table.Block.append part53_256 part53_512)) (Table.Block.append part53_768 (Table.Block.append part53_1024 part53_1280))) (Table.Block.append (Table.Block.append part53_1536 (Table.Block.append part53_1792 part53_2048)) (Table.Block.append (Table.Block.append part53_2304 part53_2560) (Table.Block.append part53_2816 part53_3072)))) (Table.Block.append (Table.Block.append (Table.Block.append part53_3328 (Table.Block.append part53_3584 part53_3840)) (Table.Block.append part53_4096 (Table.Block.append part53_4352 part53_4608))) (Table.Block.append (Table.Block.append part53_4864 (Table.Block.append part53_5120 part53_5376)) (Table.Block.append (Table.Block.append part53_5632 part53_5888) (Table.Block.append part53_6144 part53_6400)))))

end Erdos1110.Price

end PriceData53

section Price

/-!
# Two pairs of strict finite menus

A table with *cost* base p and *source* base q gives a menu whose
large modulus is q^n, hence the order of the arguments is reversed.
The surplus over 1 is 1/7280 and 1/6594 respectively.
-/

namespace Erdos1110
open Price

theorem strict_menu_29 : StrictMenu 2 9 (33 / 91) :=
  Table.strict_menu data92_valid

theorem strict_menu_92 : StrictMenu 9 2 (51 / 80) :=
  Table.strict_menu data29_valid

theorem strict_menu_35 : StrictMenu 3 5 (19 / 42) :=
  Table.strict_menu data53_valid

theorem strict_menu_53 : StrictMenu 5 3 (86 / 157) :=
  Table.strict_menu data35_valid

theorem paired_prices_29 : paired_prices 2 9 := by
  refine ⟨33 / 91, 51 / 80, ?_, ?_, ?_, ?_, ?_, strict_menu_29, strict_menu_92⟩ <;> norm_num

theorem paired_prices_35 : paired_prices 3 5 := by
  refine ⟨19 / 42, 86 / 157, ?_, ?_, ?_, ?_, ?_, strict_menu_35, strict_menu_53⟩ <;> norm_num

end Erdos1110

end Price

section PriceData52

/-!
Integer certificate for StrictMenu 2 5 (1 / 2).
The table stores the cost base 5 first and the source base 2 second.
The kernel checks 2 state inequalities over 4 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord52 (_ : Nat) : Nat :=
  0xffffffffff

def policyWord52 (_ : Nat) : Nat :=
  0x0

def data52 : Table := ⟨5, 2, 1, 536870912, 240095970, 759250125, 1, 2, 1, 0x8,
  potentialWord52, policyWord52⟩

private theorem part52_0 : data52.Block 0 1 := Table.block_of_compute (by decide +kernel)

theorem data52_valid : data52.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := part52_0

end Erdos1110.Price

end PriceData52

section PriceData25

/-!
Integer certificate for StrictMenu 5 2 (2 / 3).
The table stores the cost base 2 first and the source base 5 second.
The kernel checks 2 state inequalities over 10 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord25 (_ : Nat) : Nat :=
  0xffffffffff

def policyWord25 (_ : Nat) : Nat :=
  0x0

def data25 : Table := ⟨2, 5, 1, 536870912, 426114725, 1569820070, 2, 3, 4, 0x22e0,
  potentialWord25, policyWord25⟩

private theorem part25_0 : data25.Block 0 1 := Table.block_of_compute (by decide +kernel)

theorem data25_valid : data25.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := part25_0

end Erdos1110.Price

end PriceData25

section PriceData72

/-!
Integer certificate for StrictMenu 2 7 (4 / 11).
The table stores the cost base 7 first and the source base 2 second.
The kernel checks 2 state inequalities over 4 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord72 (_ : Nat) : Nat :=
  0xffffffffff

def policyWord72 (_ : Nat) : Nat :=
  0x0

def data72 : Table := ⟨7, 2, 1, 536870912, 155625303, 690772958, 4, 11, 1, 0x8,
  potentialWord72, policyWord72⟩

private theorem part72_0 : data72.Block 0 1 := Table.block_of_compute (by decide +kernel)

theorem data72_valid : data72.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := part72_0

end Erdos1110.Price

end PriceData72

section PriceData27

/-!
Integer certificate for StrictMenu 7 2 (9 / 14).
The table stores the cost base 2 first and the source base 7 second.
The kernel checks 2 state inequalities over 14 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord27 (_ : Nat) : Nat :=
  0xfffffbeaba

def policyWord27 (_ : Nat) : Nat :=
  0x1840

def data27 : Table := ⟨2, 7, 1, 536870912, 419140050, 1875630066, 9, 14, 3, 0x1098,
  potentialWord27, policyWord27⟩

private theorem part27_0 : data27.Block 0 1 := Table.block_of_compute (by decide +kernel)

theorem data27_valid : data27.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := part27_0

end Erdos1110.Price

end PriceData27

section PriceData43

/-!
Integer certificate for StrictMenu 3 4 (7 / 15).
The table stores the cost base 4 first and the source base 3 second.
The kernel checks 6 state inequalities over 18 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord43 (_ : Nat) : Nat :=
  0x7a38396427fffff0000096427dd3fe

def policyWord43 (_ : Nat) : Nat :=
  0x21410

def data43 : Table := ⟨4, 3, 3, 536870912, 256313341, 896450802, 7, 15, 1, 0x8,
  potentialWord43, policyWord43⟩

private theorem part43_0 : data43.Block 0 3 := Table.block_of_compute (by decide +kernel)

theorem data43_valid : data43.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := part43_0

end Erdos1110.Price

end PriceData43

section PriceData34

/-!
Integer certificate for StrictMenu 4 3 (6 / 11).
The table stores the cost base 3 first and the source base 4 second.
The kernel checks 2 state inequalities over 8 lifts.
-/

namespace Erdos1110.Price

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def potentialWord34 (_ : Nat) : Nat :=
  0xfffffda734

def policyWord34 (_ : Nat) : Nat :=
  0x10

def data34 : Table := ⟨3, 4, 1, 536870912, 325834132, 1143579163, 6, 11, 2, 0x210,
  potentialWord34, policyWord34⟩

private theorem part34_0 : data34.Block 0 1 := Table.block_of_compute (by decide +kernel)

theorem data34_valid : data34.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := part34_0

end Erdos1110.Price

end PriceData34

section ExtraPrice

/-!
# Six strict menus from sixteen states

The filename lists the cost base before the source base, reversing
the physical menu orientation. The paired price surpluses are
1/6 for (2,5), 1/154 for (2,7) and 2/165 for (3,4).
-/

namespace Erdos1110
open Price

theorem strict_menu_25 : StrictMenu 2 5 (1 / 2) := by
  simpa [Table.price, data52] using Table.strict_menu data52_valid

theorem strict_menu_52 : StrictMenu 5 2 (2 / 3) :=
  Table.strict_menu data25_valid

theorem strict_menu_27 : StrictMenu 2 7 (4 / 11) :=
  Table.strict_menu data72_valid

theorem strict_menu_72 : StrictMenu 7 2 (9 / 14) :=
  Table.strict_menu data27_valid

theorem strict_menu_34 : StrictMenu 3 4 (7 / 15) :=
  Table.strict_menu data43_valid

theorem strict_menu_43 : StrictMenu 4 3 (6 / 11) :=
  Table.strict_menu data34_valid

theorem paired_prices_25 : paired_prices 2 5 := by
  refine ⟨1 / 2, 2 / 3, ?_, ?_, ?_, ?_, ?_, strict_menu_25, strict_menu_52⟩ <;> norm_num

theorem paired_prices_27 : paired_prices 2 7 := by
  refine ⟨4 / 11, 9 / 14, ?_, ?_, ?_, ?_, ?_, strict_menu_27, strict_menu_72⟩ <;> norm_num

theorem paired_prices_34 : paired_prices 3 4 := by
  refine ⟨7 / 15, 6 / 11, ?_, ?_, ?_, ?_, ?_, strict_menu_34, strict_menu_43⟩ <;> norm_num

end Erdos1110

end ExtraPrice
