module

public import Erdos1110.Scales
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section ExtractionRecord

/-!
Finite records on natural numbers. Each nonzero symbol pays an inverse
square mass. For an arbitrary family the sum of maximal products grows by
at most the reciprocal of the smallest record mass when records are erased.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α Β : Type*} {W V : Finset Ω} {c : Ω → ℕ → Α} {d : Ω → ℕ → Β}
variable {w q : Ω → ℕ → ℝ} {n : ℕ} {A B τ : ℝ}

/-- Fixed history and distinct next symbols permit a subprobability
bound, uniformly at any history. -/
theorem partition_subprob
    (hq : ∀ x ∈ W, ∀ i < n, 0 ≤ q x i)
    (mass : ∀ i < n, ∀ V : Finset Ω, V ⊆ W →
      (∀ x ∈ V, ∀ y ∈ V, Agrees d 0 i x y) → Separated d i (i + 1) V →
      (∑ x ∈ V, q x i) ≤ 1) :
    partition W d q n ≤ 1 := by
  induction n with
  | zero => exact partition_zero_le _ _ _
  | succ n ih =>
    have h := partition_mul_bound (a := n) (b := n + 1) (c := d)
      hq (Nat.le_succ n) zero_le_one (by
        intro V hs same sep
        simpa only [Nat.Ico_succ_singleton, prod_singleton] using
          mass n (Nat.lt_succ_self n) V hs same sep)
    rw [mul_one] at h
    exact h.trans (ih (fun x hx i hi => hq x hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => mass i (Nat.lt_succ_of_lt hi)))

/-- One representative of each record, with the number of representatives
controlling the original sum. -/
private theorem extract_records {f : Ω → ℝ} (W : Finset Ω)
    (bound : ∀ U : Finset Ω, U ⊆ W →
      (∀ x ∈ U, ∀ y ∈ U, Agrees d 0 n x y) → ∑ x ∈ U, f x ≤ A) :
    ∃ U : Finset Ω, U ⊆ W ∧ Separated d 0 n U ∧
      (∑ x ∈ W, f x) ≤ (U.card : ℝ) * A := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with he|⟨x, hx⟩
    · subst W
      exact ⟨∅, Subset.rfl, by simp [Separated], by simp⟩
    let p : Ω → Prop := Agrees d 0 n x
    let T := W.filter (fun y => ¬p y)
    have ht : T ⊆ W := filter_subset _ _
    have xnot : x ∉ T := fun h => (mem_filter.mp h).2 (Agrees.refl d 0 n x)
    obtain ⟨U, hu, hsep, hsum⟩ := ih T ⟨ht, fun k => xnot (k hx)⟩
      (fun S hs => bound S (hs.trans ht))
    have pu : ∀ y ∈ U, ¬Agrees d 0 n x y := fun y hy => (mem_filter.mp (hu hy)).2
    refine ⟨insert x U, insert_subset hx (hu.trans ht), ?_, ?_⟩
    · intro y hy z hz h
      rcases mem_insert.mp hy with hyx|hyU <;> rcases mem_insert.mp hz with hzx|hzU
      · exact hyx.trans hzx.symm
      · subst y
        exact (pu z hzU h).elim
      · subst z
        exact (pu y hyU h.symm).elim
      · exact hsep y hyU z hzU h
    · have hfirst : (∑ y ∈ W.filter p, f y) ≤ A := by
        apply bound _ (filter_subset _ _)
        intro y hy z hz
        have hxy : Agrees d 0 n x y := (mem_filter.mp hy).2
        exact hxy.symm.trans (mem_filter.mp hz).2
      rw [card_insert_of_notMem (fun h => xnot (hu h)), Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm _ A, ← sum_filter_add_sum_filter_not W p]
      exact add_le_add hfirst hsum

theorem record_cover
    (mass : partition W d q n ≤ 1)
    (cost : ∀ x ∈ W, Real.exp (-B) ≤ ∏ i ∈ range n, q x i)
    (piece : ∀ U : Finset Ω, U ⊆ W →
      (∀ x ∈ U, ∀ y ∈ U, Agrees d 0 n x y) →
      partition U c w n ≤ Real.exp A) :
    partition W c w n ≤ Real.exp (B + A) := by
  apply partition_le
  intro V hv sep
  have bound : ∀ U : Finset Ω, U ⊆ V →
      (∀ x ∈ U, ∀ y ∈ U, Agrees d 0 n x y) →
      (∑ x ∈ U, ∏ i ∈ range n, w x i) ≤ Real.exp A :=
    fun U hu he => (le_partition Subset.rfl (sep.subset hu) w).trans
      (piece U (hu.trans hv) he)
  obtain ⟨U, hu, hsep, hsum⟩ := extract_records V bound
  have card : (U.card : ℝ) * Real.exp (-B) ≤ 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx => cost x (hv (hu hx))).trans
      ((le_partition (hu.trans hv) hsep q).trans mass)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos B), one_mul] at card
  rw [Real.exp_add]
  exact hsum.trans (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le)

/-- Zero is the common symbol, and positive symbols use inverse squares. -/
noncomputable def price (τ : ℝ) (d : ℕ) : ℝ :=
  Real.exp (-τ) * (if d = 0 then 1 else τ / (1 + (d : ℝ)) ^ 2)

theorem price_pos (hτ : 0 < τ) (d : ℕ) : 0 < price τ d := by
  unfold price
  split <;> positivity

private theorem inverse_square_le (n : ℕ) :
    (1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 / (1 + (n : ℝ)) - 1 / (1 + ((n + 1 : ℕ) : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

private theorem price_initial (hτ : 0 < τ) (k : ℕ) :
    (∑ d ∈ range (k + 1), price τ d) ≤
      Real.exp (-τ) * (1 + τ * (1 - 1 / (1 + (k : ℝ)))) := by
  induction k with
  | zero => simp [price]
  | succ k ih =>
    rw [sum_range_succ]
    apply (add_le_add ih le_rfl).trans
    have h := mul_le_mul_of_nonneg_left (inverse_square_le k)
      (mul_nonneg (Real.exp_pos (-τ)).le hτ.le)
    rw [price, ite_eq_right (Nat.succ_ne_zero k)]
    simp only [div_eq_mul_inv, one_mul] at h ⊢
    linarith

theorem price_sum (hτ : 0 < τ) (s : Finset ℕ) : ∑ d ∈ s, price τ d ≤ 1 := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he]
  let k := s.max' hs
  have hsub : s ⊆ range (k + 1) := fun d hd =>
    mem_range.mpr (Nat.lt_succ_of_le (s.le_max' d hd))
  calc
    _ ≤ ∑ d ∈ range (k + 1), price τ d :=
      sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => (price_pos hτ d).le
    _ ≤ Real.exp (-τ) * (1 + τ * (1 - 1 / (1 + (k : ℝ)))) := price_initial hτ k
    _ ≤ Real.exp (-τ) * Real.exp τ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h : 0 ≤ τ * (1 / (1 + (k : ℝ))) := by positivity
      linarith [Real.add_one_le_exp τ]
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem records_mass (hτ : 0 < τ) (W : Finset Ω) (d : Ω → ℕ → ℕ) (n : ℕ) :
    partition W d (fun x i => price τ (d x i)) n ≤ 1 := by
  apply partition_subprob (fun x _ i _ => (price_pos hτ (d x i)).le)
  intro i _ V _ _ sep
  have hinj : Set.InjOn (fun x => d x i) (↑V : Set Ω) := by
    intro x hx y hy h
    apply sep x hx y hy
    simpa [Agrees] using h
  rw [← sum_image hinj]
  exact price_sum hτ _

/-- The logarithmic form avoids multiplying small real masses. -/
theorem price_cover {r : Ω → ℕ → ℕ} (hτ : 0 < τ)
    (cost : ∀ x ∈ W, (∑ i ∈ range n, -Real.log (price τ (r x i))) ≤ B)
    (piece : ∀ U : Finset Ω, U ⊆ W →
      (∀ x ∈ U, ∀ y ∈ U, Agrees r 0 n x y) →
      partition U c w n ≤ Real.exp A) :
    partition W c w n ≤ Real.exp (B + A) := by
  apply record_cover (records_mass hτ W r n) _ piece
  intro x hx
  have h := cost x hx
  rw [sum_neg_distrib, neg_le] at h
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_sum]
  exact le_of_eq (prod_congr rfl fun _ _ => Real.exp_log (price_pos hτ _))

end Erdos1110.Extraction

end ExtractionRecord

section ExtractionDisplacement

/-!
One record digit per occupied rank. A long gap gets the dedicated symbol 1.
Every other gap records the change of coarse cells, with positive changes
shifted by one to leave 1 free. The sum of the price and the cell displacement
loss is controlled by the total log cost of medium gaps and two cheap counts.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {M L Q J : ℕ} {g : ℕ → ℕ} {τ : ℝ}

/-- Position before rank i, shifted so the virtual start is zero. -/
def cursor (g : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, g j

@[simp] theorem cursor_zero (g : ℕ → ℕ) : cursor g 0 = 0 := by simp [cursor]

theorem cursor_succ (g : ℕ → ℕ) (i : ℕ) : cursor g (i+1) = cursor g i + g i := by
  simp only [cursor, sum_range_succ]

def cell (g : ℕ → ℕ) (Q i : ℕ) : ℕ := cursor g i / Q

def disp (g : ℕ → ℕ) (Q i : ℕ) : ℕ := cell g Q (i+1) - cell g Q i

theorem cell_succ (g : ℕ → ℕ) (Q i : ℕ) :
    cell g Q (i+1) = cell g Q i + disp g Q i := by
  unfold disp cell
  rw [cursor_succ]
  exact (Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right ..))).symm

theorem disp_eq (g : ℕ → ℕ) (Q i : ℕ) :
    Q * disp g Q i + cursor g (i+1) % Q = g i + cursor g i % Q := by
  have a : cursor g i % Q + Q * cell g Q i = cursor g i := Nat.mod_add_div _ _
  have b : cursor g (i+1) % Q + Q * cell g Q (i+1) = cursor g (i+1) :=
    Nat.mod_add_div _ _
  rw [cell_succ, Nat.mul_add, cursor_succ] at b
  rw [cursor_succ]
  omega

theorem disp_le_gap (g : ℕ → ℕ) (hQ : 0 < Q) (i : ℕ) :
    disp g Q i ≤ g i := by
  by_contra h
  have hmul := Nat.mul_le_mul_left Q (show g i + 1 ≤ disp g Q i by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hgap := Nat.le_mul_of_pos_left (g i) hQ
  have hmod := Nat.mod_lt (cursor g i) hQ
  have hdisp := disp_eq g Q i
  omega

theorem disp_short (g : ℕ → ℕ) {i : ℕ} (hQ : 0 < Q) (hi : g i ≤ Q) :
    disp g Q i ≤ 1 := by
  by_contra h
  have hmul := Nat.mul_le_mul_left Q (show 2 ≤ disp g Q i by omega)
  rw [Nat.mul_two] at hmul
  have hmod := Nat.mod_lt (cursor g i) hQ
  have hdisp := disp_eq g Q i
  omega

/-- Long, stationary and moving records respectively. -/
def digit (g : ℕ → ℕ) (Q L i : ℕ) : ℕ :=
  if L < g i then 1 else if disp g Q i = 0 then 0 else disp g Q i + 1

theorem digit_eq_one {i : ℕ} : digit g Q L i = 1 ↔ L < g i := by
  by_cases h : L < g i
  · simp [digit, h]
  · by_cases hd : disp g Q i = 0 <;> simp [digit, h, hd]

theorem digit_sub_one {i : ℕ} (hi : g i ≤ L) :
    digit g Q L i - 1 = disp g Q i := by
  unfold digit
  split_ifs <;> omega

noncomputable def loss (d : ℕ) : ℝ := Real.log (1 + ((d - 1 : ℕ) : ℝ))

theorem loss_nonneg (d : ℕ) : 0 ≤ loss d :=
  Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))

noncomputable def medium (g : ℕ → ℕ) (M L i : ℕ) : ℝ :=
  if M < g i ∧ g i ≤ L then Real.log (1 + (g i : ℝ)) else 0

theorem medium_nonneg (g : ℕ → ℕ) (M L i : ℕ) : 0 ≤ medium g M L i := by
  unfold medium
  split
  · exact Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · exact le_rfl

/-- The ordinary crossing count plus a unit for every nonsmall gap. -/
noncomputable def charge (g : ℕ → ℕ) (Q M i : ℕ) : ℝ :=
  if M < g i then 1 else (disp g Q i : ℝ)

def large (g : ℕ → ℕ) (M J : ℕ) : Finset ℕ := (range J).filter (fun i => M < g i)

@[simp] theorem mem_large {i : ℕ} : i ∈ large g M J ↔ i < J ∧ M < g i := by
  simp [large]

/-- The remainders of the positions telescope, including across the large
gaps where the remainder might reset. -/
theorem sum_charge (g : ℕ → ℕ) (hQ : 0 < Q) (M J : ℕ) :
    (∑ i ∈ range J, charge g Q M i) ≤
      J * ((M : ℝ) / Q) + 2 * (large g M J).card := by
  let r (i : ℕ) : ℝ := ↑(cursor g i % Q)
  have h (i : ℕ) (_ : i ∈ range J) :
      (Q : ℝ) * charge g Q M i ≤
        (M : ℝ) + 2 * Q * (if M < g i then (1 : ℝ) else 0) + (r i - r (i+1)) := by
    unfold charge
    by_cases hi : M < g i
    · rw [ite_eq_left hi, ite_eq_left hi]
      have hlo : 0 ≤ r i := Nat.cast_nonneg _
      have hhi : r (i+1) < Q := Nat.cast_lt.mpr (Nat.mod_lt _ hQ)
      linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) Q]
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hr : (Q : ℝ) * disp g Q i + r (i+1) = g i + r i := by
        unfold r
        exact_mod_cast disp_eq g Q i
      have hh : (g i : ℝ) ≤ M := Nat.cast_le.mpr (Nat.le_of_not_lt hi)
      linarith
  have hs := sum_le_sum h
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_range_sub'] at hs
  have h0 : r 0 = 0 := by simp [r]
  rw [h0] at hs
  change (Q : ℝ) * _ ≤ (J : ℝ) * M + 2 * Q * (large g M J).card + (0 - r J) at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hQ : (0:ℝ) < Q)
  calc
    _ ≤ (J : ℝ) * M + 2 * Q * (large g M J).card := hs.trans
      (add_le_of_nonpos_right (sub_nonpos.mpr (Nat.cast_nonneg _)))
    _ = _ := by
      have hp : (Q : ℝ) ≠ 0 := by positivity
      field_simp

theorem price_neg_log_nonneg (hτ : 0 < τ) (d : ℕ) : 0 ≤ -Real.log (price τ d) := by
  have h : price τ d ≤ 1 := by simpa using price_sum hτ {d}
  exact neg_nonneg.mpr (Real.log_nonpos (price_pos hτ d).le h)

private theorem price_zero (τ : ℝ) :
    -Real.log (price τ 0) + loss 0 = τ := by
  simp [price, loss]

private theorem price_digit (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (d e : ℕ) (hd : d ≤ e + 2) :
    -Real.log (price τ d) + loss d ≤
      τ + (6 - Real.log τ) + 3 * Real.log (1 + (e : ℝ)) := by
  have ht : Real.log τ ≤ 0 := Real.log_nonpos hτ.le hτ'
  have he : 0 ≤ Real.log (1 + (e : ℝ)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  by_cases hd0 : d = 0
  · rw [hd0, price_zero]
    linarith
  have hlog : Real.log (1 + (d : ℝ)) ≤ 2 + Real.log (1 + (e : ℝ)) := by
    have h : (d : ℝ) ≤ (e : ℝ) + 2 := by exact_mod_cast hd
    calc
      _ ≤ Real.log (3 * (1 + (e : ℝ))) :=
        Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) e])
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hcost : loss d ≤ Real.log (1 + (d : ℝ)) := by
    unfold loss
    exact Real.log_le_log (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le _ _)))
  rw [price, ite_eq_right hd0, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_div hτ.ne' (by positivity), Real.log_pow, Nat.cast_two]
  linarith

theorem price_charge (hτ : 0 < τ) (hτ' : τ ≤ 1) (hQ : 0 < Q) (hMQ : M ≤ Q)
    (hML : M ≤ L) (g : ℕ → ℕ) (i : ℕ) :
    -Real.log (price τ (digit g Q L i)) + loss (digit g Q L i) ≤
      τ + (6 - Real.log τ) * charge g Q M i + 3 * medium g M L i := by
  by_cases hi : M < g i
  · rw [charge, ite_eq_left hi, mul_one]
    by_cases hl : g i ≤ L
    · rw [medium, ite_eq_left ⟨hi, hl⟩]
      apply price_digit hτ hτ'
      have := digit_sub_one (Q := Q) hl
      have := disp_le_gap g hQ i
      omega
    · have he : digit g Q L i = 1 := digit_eq_one.mpr (lt_of_not_ge hl)
      rw [medium, ite_eq_right (fun h => hl h.2), he]
      simpa using price_digit hτ hτ' 1 0 (by decide)
  · have hle := Nat.le_of_not_lt hi
    rw [medium, ite_eq_right (fun h => hi h.1), charge, ite_eq_right hi]
    have hd := disp_short g hQ (hle.trans hMQ)
    have hlg := hle.trans hML
    rcases (show disp g Q i = 0 ∨ disp g Q i = 1 by omega) with h|h
    · have he : digit g Q L i = 0 := by simp [digit, not_lt_of_ge hlg, h]
      simp [he, h, price_zero]
    · have he : digit g Q L i = 2 := by simp [digit, not_lt_of_ge hlg, h]
      rw [he, h]
      simpa using price_digit hτ hτ' 2 0 (by decide)

/-- The cost on the left pays for both the record and the candidate jumps. -/
theorem record_expense (hτ : 0 < τ) (hτ' : τ ≤ 1) (hQ : 0 < Q) (hMQ : M ≤ Q)
    (hML : M ≤ L) (g : ℕ → ℕ) (J : ℕ) :
    (∑ i ∈ range J, -Real.log (price τ (digit g Q L i))) +
      (∑ i ∈ range J, loss (digit g Q L i)) ≤
      J * τ + (6 - Real.log τ) * (J * ((M : ℝ) / Q) + 2 * (large g M J).card) +
      3 * (∑ i ∈ range J, medium g M L i) := by
  have ht : 0 ≤ 6 - Real.log τ := by linarith [Real.log_nonpos hτ.le hτ']
  have h := sum_le_sum (s := range J) fun i _ => price_charge hτ hτ' hQ hMQ hML g i
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, ← mul_sum] at h
  exact h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_charge g hQ M J) ht)) le_rfl)

end Erdos1110.Extraction

end ExtractionDisplacement

section PackingPositions

/-!
Canonical zero-based ranks for a finite candidate set. Extending past
the final rank allows the finite estimates to use `StrictMono` directly.
-/

open Finset

namespace Erdos1110.Packing

variable {S : Finset ℕ} {i j x y : ℕ}

/-- Increasing enumeration, with an arbitrary strictly increasing tail
beyond every element of the original set. -/
noncomputable def sortedPositions (S : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else S.sup id + i + 1

theorem sortedPositions_mem (hi : i < S.card) : sortedPositions S i ∈ S := by
  rw [sortedPositions, dite_eq_left hi]
  exact S.orderEmbOfFin_mem rfl _

theorem sortedPositions_strictMono (S : Finset ℕ) : StrictMono (sortedPositions S) := by
  intro i j hij
  by_cases hj : j < S.card
  · have hi := hij.trans hj
    rw [sortedPositions, sortedPositions, dite_eq_left hi, dite_eq_left hj]
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  have late : sortedPositions S j = S.sup id + j + 1 := dite_eq_right hj
  rw [late]
  by_cases hi : i < S.card
  · have le : sortedPositions S i ≤ S.sup id := Finset.le_sup (f := id) (sortedPositions_mem hi)
    omega
  · rw [sortedPositions, dite_eq_right hi]
    omega

theorem exists_sortedPositions (hx : x ∈ S) : ∃ i < S.card, sortedPositions S i = x := by
  have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hx
  obtain ⟨i, hi⟩ := hx'
  exact ⟨i, i.isLt, by rw [sortedPositions, dite_eq_left i.isLt]; exact hi⟩

theorem sortedPositions_mem_iff : sortedPositions S i ∈ S ↔ i < S.card := by
  refine ⟨fun h => ?_, sortedPositions_mem⟩
  obtain ⟨j, hj, he⟩ := exists_sortedPositions h
  exact (sortedPositions_strictMono S).injective he ▸ hj

theorem image_sortedPositions (S : Finset ℕ) :
    (range S.card).image (sortedPositions S) = S := by
  ext x
  simp only [mem_image, mem_range]
  exact ⟨fun ⟨_, hi, he⟩ => he ▸ sortedPositions_mem hi, exists_sortedPositions⟩

theorem notMem_of_between_sortedPositions (h : sortedPositions S i < y)
    (h' : y < sortedPositions S (i + 1)) : y ∉ S := by
  intro hy
  obtain ⟨j, _, rfl⟩ := exists_sortedPositions hy
  have hx := sortedPositions_strictMono S
  exact (not_lt_of_ge (Nat.succ_le_of_lt (hx.lt_iff_lt.mp h))) (hx.lt_iff_lt.mp h')

/-- Moving one rank advances at least one physical position. -/
theorem sortedPositions_spacing (S : Finset ℕ) (i j : ℕ) :
    sortedPositions S i + j ≤ sortedPositions S (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (sortedPositions_strictMono S (Nat.lt_succ_self _)))

end Erdos1110.Packing

end PackingPositions

section Selection

/-! Finite forward selection for separated intervals. Indices start at zero. -/

open Finset
open scoped Classical

namespace Erdos1110

/-- Every nonempty prefix of the marks starting at `i` and ending before `m`
has mean at least `δ`. The endpoint `j` is exclusive. -/
def GoodStart (h : ℕ → ℝ) (m : ℕ) (δ : ℝ) (i : ℕ) : Prop :=
  ∀ j : ℕ, i < j → j ≤ m → ((j - i : ℕ) : ℝ) * δ ≤ ∑ k ∈ Ico i j, h k

noncomputable def selectedStarts (h : ℕ → ℝ) (m : ℕ) (δ : ℝ) : Finset ℕ :=
  (range m).filter (GoodStart h m δ)

@[simp] theorem mem_selectedStarts {h : ℕ → ℝ} {m i : ℕ} {δ : ℝ} :
    i ∈ selectedStarts h m δ ↔ i < m ∧ GoodStart h m δ i := by
  simp [selectedStarts]

/-- Greedily extend a prefix on which the two sums are ordered. -/
private theorem sum_le_of_local_blocks (f g : ℕ → ℝ) (m : ℕ)
    (step : ∀ i < m, ∃ j, i < j ∧ j ≤ m ∧
      (∑ k ∈ Ico i j, f k) ≤ ∑ k ∈ Ico i j, g k) :
    (∑ k ∈ range m, f k) ≤ ∑ k ∈ range m, g k := by
  let s := (range (m + 1)).filter fun i => (∑ k ∈ range i, f k) ≤ ∑ k ∈ range i, g k
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let i := s.max' hs
  have hi : i ∈ s := s.max'_mem hs
  obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
  have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi₁)
  rcases him.eq_or_lt with he | hlt
  · exact he ▸ hi₂
  obtain ⟨j, hij, hjm, hblock⟩ := step i hlt
  rw [sum_Ico_eq_sub f hij.le, sum_Ico_eq_sub g hij.le] at hblock
  have hj : j ∈ s := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjm), by linarith⟩
  exact (not_lt_of_ge (s.le_max' j hj) hij).elim

/-- Finite Pliss selection. A bound from above suffices even for marks
with arbitrarily large negative values. -/
theorem pliss_selection {h : ℕ → ℝ} {m : ℕ} {δ c H : ℝ}
    (hδ : 0 ≤ δ) (hH : 0 < H) (cap : ∀ i < m, h i ≤ H)
    (total : c * m ≤ ∑ k ∈ range m, h k) :
    (c - δ) / H * m ≤ ((selectedStarts h m δ).card : ℝ) := by
  let bonus (i : ℕ) := if GoodStart h m δ i then H else 0
  have hbonus (i : ℕ) : 0 ≤ bonus i := by
    simp only [bonus]
    split
    · exact hH.le
    · exact le_rfl
  have bound : (∑ k ∈ range m, h k) ≤ ∑ k ∈ range m, (δ + bonus k) := by
    apply sum_le_of_local_blocks
    intro i hi
    by_cases good : GoodStart h m δ i
    · refine ⟨i + 1, Nat.lt_succ_self _, hi, ?_⟩
      simp only [Nat.Ico_succ_singleton, sum_singleton, bonus, ite_eq_left good]
      linarith [cap i hi]
    · unfold GoodStart at good
      push Not at good
      obtain ⟨j, hij, hjm, hj⟩ := good
      refine ⟨j, hij, hjm, ?_⟩
      rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact hj.le.trans (le_add_of_nonneg_right (sum_nonneg fun k _ => hbonus k))
  have mass : (∑ i ∈ range m, bonus i) = ((selectedStarts h m δ).card : ℝ) * H := by
    unfold bonus selectedStarts
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mass] at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ hH]
  linarith

end Erdos1110

end Selection

section PackingDefs

/-!
Finite tests for the two counts of correction lists. Candidate ranks are zero
based, strictly increasing in physical position. A core with index offset K
contains K+1 candidates. The last argument of `goodStarts` is the number of
further ranks reserved to ensure enough physical slots for the test.
-/

open Finset
open scoped Classical

namespace Erdos1110.Packing

/-- Candidate ranks whose physical positions lie in the half-open window. -/
def window (x : ℕ → ℕ) (m p r : ℕ) : Finset ℕ :=
  (range m).filter fun i => p ≤ x i ∧ x i < p + r

@[simp] theorem mem_window {x : ℕ → ℕ} {m p r i : ℕ} :
    i ∈ window x m p r ↔ i < m ∧ p ≤ x i ∧ x i < p + r := by
  simp [window]

/-- The prefix selection at a start with K+1 candidates in M slots. -/
def GoodCore (x : ℕ → ℕ) (h : ℕ → ℝ) (m K M : ℕ) (δ : ℝ) (i : ℕ) : Prop :=
  i + K < m ∧ x (i + K) < x i + M ∧ GoodStart h m δ i

noncomputable def goodStarts (x : ℕ → ℕ) (h : ℕ → ℝ) (m K M : ℕ) (δ : ℝ)
    (k : ℕ) : Finset ℕ :=
  (range m).filter fun i => GoodCore x h m K M δ i ∧ i + k < m

@[simp] theorem mem_goodStarts {x : ℕ → ℕ} {h : ℕ → ℝ} {m K M k i : ℕ} {δ : ℝ} :
    i ∈ goodStarts x h m K M δ k ↔ GoodCore x h m K M δ i ∧ i + k < m := by
  simp only [goodStarts, mem_filter, mem_range]
  exact ⟨And.right, fun hi => ⟨by omega, hi⟩⟩

/-- Two selected cores separated by a distance in the t-th dyadic band
force many candidates in the two forward windows. -/
def LowerCount (x : ℕ → ℕ) (h : ℕ → ℝ) (m K M : ℕ) (δ : ℝ)
    (F : ℕ → ℝ) (t : ℕ) : Prop :=
  ∀ i j : ℕ, GoodCore x h m K M δ i → GoodCore x h m K M δ j → i < j →
    2 ^ t ≤ x j - x i → x j - x i < 2 ^ (t + 1) → j + 2 ^ t < m →
    F t ≤ ((window x m (x i) (2 ^ t)).card : ℝ) + ((window x m (x j) (2 ^ t)).card : ℝ)

/-- Local cap in any window of length 2^t, with k ranks reserved. -/
def UpperCount (x : ℕ → ℕ) (h : ℕ → ℝ) (m K M : ℕ) (δ : ℝ)
    (U : ℕ → ℝ) (t k : ℕ) : Prop :=
  ∀ p : ℕ, (((goodStarts x h m K M δ k ∩ window x m p (2 ^ t)).card) : ℝ) ≤ U t

end Erdos1110.Packing

end PackingDefs

section PackingCost

/-!
One rank-gap budget pays both for the starts with an excessively long
core and for the pairs too long for the fixed set of dyadic tests.
-/

open Finset
open scoped Classical

namespace Erdos1110.Packing

variable {x : ℕ → ℕ} {h : ℕ → ℝ} {m K M k : ℕ} {δ : ℝ}

/-- Natural logarithm of one plus an adjacent physical gap. -/
noncomputable def gapCost (x : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.log (1 + ((x (i + 1) - x i : ℕ) : ℝ))

theorem gapCost_nonneg (x : ℕ → ℕ) (i : ℕ) : 0 ≤ gapCost x i :=
  Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- The adjacent costs dominate the log of one plus the entire span. -/
theorem span_cost (hx : StrictMono x) {a b : ℕ} (hab : a ≤ b) :
    Real.log (1 + ((x b - x a : ℕ) : ℝ)) ≤ ∑ i ∈ Ico a b, gapCost x i := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h₁ := hx.monotone hab
    have h₂ : x b < x (b + 1) := hx (Nat.lt_succ_self b)
    have hsum : x (b + 1) - x a = (x b - x a) + (x (b + 1) - x b) := by omega
    rw [sum_Ico_succ_top hab, hsum, Nat.cast_add]
    refine le_trans ?_ (add_le_add_left ih (gapCost x b))
    unfold gapCost
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (x b - x a))
      (Nat.cast_nonneg (α := ℝ) (x (b + 1) - x b))]

/-- Pay for a collection of long spans by charging the entries of the
ordinary rank-gap list. The charge on a rank is its coverage multiplicity. -/
theorem long_span_bound (hx : StrictMono x) {P : Finset ℕ} {b : ℕ → ℕ}
    {L d : ℕ} (ends : ∀ i ∈ P, b i < m)
    (far : ∀ i ∈ P, x i + 2 ^ L ≤ x (b i))
    (mult : ∀ j : ℕ, (P.filter fun i => j ∈ Ico i (b i)).card ≤ d) :
    (P.card : ℝ) * (L * Real.log 2) ≤ d * ∑ i ∈ range (m - 1), gapCost x i := by
  have one (i : ℕ) (hi : i ∈ P) :
      (L : ℝ) * Real.log 2 ≤ ∑ j ∈ Ico i (b i), gapCost x j := by
    have hfar := far i hi
    have ord := hx.le_iff_le.mp ((Nat.le_add_right ..).trans hfar)
    refine le_trans ?_ (span_cost hx ord)
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2 ^ L ≤ 1 + (x (b i) - x i) by omega)
  calc
    _ = ∑ _i ∈ P, (L : ℝ) * Real.log 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ P, ∑ j ∈ Ico i (b i), gapCost x j := sum_le_sum one
    _ = ∑ j ∈ range (m - 1), ∑ i ∈ P, if j ∈ Ico i (b i) then gapCost x j else 0 := by
      rw [sum_comm (s := range (m - 1))]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter]
      have e : ((range (m - 1)).filter fun j => j ∈ Ico i (b i)) = Ico i (b i) := by
        ext j
        simp only [mem_filter, mem_range, mem_Ico]
        have hbi := ends i hi
        omega
      rw [e]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mult j)) (gapCost_nonneg x j)

/-- In disjoint rank spans the logarithmic budget is paid at most once. -/
theorem pair_cost (hx : StrictMono x) {P : Finset ℕ} {b : ℕ → ℕ} {L : ℕ}
    (ends : ∀ i ∈ P, b i < m)
    (far : ∀ i ∈ P, x i + 2 ^ L ≤ x (b i))
    (ordered : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ j) :
    (P.card : ℝ) * (L * Real.log 2) ≤ ∑ i ∈ range (m - 1), gapCost x i := by
  rw [← one_mul (∑ i ∈ range (m - 1), gapCost x i), ← Nat.cast_one (R := ℝ)]
  apply long_span_bound hx ends far
  intro j
  apply Finset.card_le_one.mpr
  intro a ha c hc
  obtain ⟨ha, ha'⟩ := mem_filter.mp ha
  obtain ⟨hc, hc'⟩ := mem_filter.mp hc
  rw [mem_Ico] at ha' hc'
  rcases lt_trichotomy a c with lt | eq | gt
  · have hh := ordered a ha c hc lt
    omega
  · exact eq
  · have hh := ordered c hc a ha gt
    omega

/-- Starts with a full core of K+1 candidates that extends past M slots. -/
def longCores (x : ℕ → ℕ) (m K M : ℕ) : Finset ℕ :=
  (range m).filter fun i => i + K < m ∧ x i + M ≤ x (i + K)

/-- One rank gap affects at most K cores with offset K. -/
theorem long_core_cost (hx : StrictMono x) (m K J : ℕ) :
    ((longCores x m K (2 ^ J)).card : ℝ) * (J * Real.log 2) ≤
      K * ∑ i ∈ range (m - 1), gapCost x i := by
  refine long_span_bound hx (b := fun i => i + K) (fun i hi => (mem_filter.mp hi).2.1)
    (fun i hi => (mem_filter.mp hi).2.2) ?_
  intro j
  have sub : ((longCores x m K (2 ^ J)).filter fun i => j ∈ Ico i (i + K)) ⊆
      Ico (j + 1 - K) (j + 1) := by
    intro i hi
    have hi' := mem_Ico.mp (mem_filter.mp hi).2
    rw [mem_Ico]
    omega
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Ico]
  omega

/-- Discard overlong cores and the terminal ranks reserved for lookahead. -/
theorem selected_le_good (x : ℕ → ℕ) (h : ℕ → ℝ) (m K M : ℕ) (δ : ℝ) (k : ℕ) :
    (selectedStarts h m δ).card ≤ (goodStarts x h m K M δ k).card +
      (longCores x m K M).card + (K + k) := by
  let tail := Ico (m - (K + k)) m
  have sub : selectedStarts h m δ ⊆ goodStarts x h m K M δ k ∪ longCores x m K M ∪ tail := by
    intro i hi
    obtain ⟨hi, hs⟩ := mem_selectedStarts.mp hi
    rw [mem_union, mem_union]
    by_cases ht : m - (K + k) ≤ i
    · exact Or.inr (mem_Ico.mpr ⟨ht,hi⟩)
    have hk : i + K < m := by omega
    rcases lt_or_ge (x (i + K)) (x i + M) with hsmall | hlarge
    · exact Or.inl (Or.inl (mem_goodStarts.mpr ⟨⟨hk,hsmall,hs⟩,by omega⟩))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_range.mpr hi,hk,hlarge⟩))
  have htail : tail.card ≤ K + k := by
    unfold tail
    rw [Nat.card_Ico]
    omega
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) htail))

end Erdos1110.Packing

end PackingCost

section PackingCandidates

/-!
Candidate positions for the single-symbol record in ShortExtraction §6.
Occupations with zero-based ranks i are at shifted slots z(i+1)-1. Use all
slots of the visited cells after the last known slot, omitting the final
cell. The displacement logarithms are charged by telescoping at a chosen
visit to each cell. No bound on the number of visits to a cell is needed.
-/

open Finset

namespace Erdos1110.Packing

variable {z : ℕ → ℕ} {Q a b t : ℕ}

/-- Slots in every visited cell other than the final cell. -/
def candidates (z : ℕ → ℕ) (Q a b : ℕ) : Finset ℕ :=
  (Ico (z a) (z b)).filter fun t =>
    (t + 1) / Q < z b / Q ∧ ∃ i ∈ Ico a b, z (i + 1) / Q = (t + 1) / Q

@[simp] theorem mem_candidates :
    t ∈ candidates z Q a b ↔ z a ≤ t ∧ t < z b ∧
      (t + 1) / Q < z b / Q ∧ ∃ i ∈ Ico a b, z (i + 1) / Q = (t + 1) / Q := by
  simp only [candidates, mem_filter, mem_Ico, and_assoc]

/-- At most Q candidate positions per rank. -/
theorem card_candidates (z : ℕ → ℕ) (a b : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    (candidates z Q a b).card ≤ Q * (b - a) := by
  let key (t : ℕ) := ((t + 1) % Q, (t + 1) / Q)
  have inj : Function.Injective key := by
    intro i j h
    have hm : (i + 1) % Q = (j + 1) % Q := congrArg Prod.fst h
    have hd : (i + 1) / Q = (j + 1) / Q := congrArg Prod.snd h
    have hi := Nat.mod_add_div (i + 1) Q
    rw [hm, hd, Nat.mod_add_div] at hi
    omega
  have sub : (candidates z Q a b).image key ⊆
      (range Q) ×ˢ ((Ico a b).image fun i => z (i + 1) / Q) := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ),
      mem_image.mpr (mem_candidates.mp ht).2.2.2⟩
  have he := card_le_card sub
  rw [card_image_of_injective _ inj, card_product, card_range] at he
  exact he.trans (Nat.mul_le_mul_left Q (card_image_le.trans (Nat.card_Ico ..).le))

private theorem movement {y : ℕ → ℕ} (hy : Monotone y) {u v : ℕ} (hu : a ≤ u) (hv : u ≤ v) :
    Real.log (1 + ((y v - y u : ℕ) : ℝ)) ≤
      (∑ i ∈ Ico a v, gapCost y i) - ∑ i ∈ Ico a u, gapCost y i := by
  induction v, hv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    have h₁ := hy huv
    have h₂ : y v ≤ y (v + 1) := hy (Nat.le_succ _)
    have eq : y (v + 1) - y u = y v - y u + (y (v + 1) - y v) := by omega
    rw [sum_Ico_succ_top (hu.trans huv), add_sub_right_comm, eq, Nat.cast_add]
    refine le_trans ?_ (add_le_add_left ih _)
    unfold gapCost
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (y v - y u))
      (Nat.cast_nonneg (α := ℝ) (y (v + 1) - y v))]

private theorem cell_step (hQ : 0 < Q) (i j : ℕ) :
    Real.log (1 + ((j - i : ℕ) : ℝ)) ≤ Real.log (1 + (Q : ℝ)) +
      Real.log (1 + (((j + 1) / Q - (i + 1) / Q : ℕ) : ℝ)) := by
  have hmod := Nat.mod_lt (j + 1) hQ
  have h₁ := Nat.mod_add_div (j + 1) Q
  have h₂ := Nat.mod_add_div (i + 1) Q
  have hs : 1 + (j - i) ≤ (1 + Q) * (1 + ((j + 1)/Q - (i + 1)/Q)) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_sub]
    omega
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hs)

/-- Every inter-cell jump is covered by a disjoint portion of the visited
cell walk. The entry and exit positions within a cell cost at most log(1+Q)
per candidate. -/
theorem cost_candidates (hz : Monotone z) (hQ : 0 < Q) (hab : a ≤ b) :
    (∑ i ∈ range ((candidates z Q a b).card - 1),
      gapCost (sortedPositions (candidates z Q a b)) i) ≤
      ((candidates z Q a b).card : ℝ) * Real.log (1 + (Q:ℝ)) +
        ∑ i ∈ Ico a b, Real.log (1 + ((z (i + 1) / Q - z i / Q : ℕ) : ℝ)) := by
  classical
  let S := candidates z Q a b
  let x := sortedPositions S
  let y (i : ℕ) := z i / Q
  let c (i : ℕ) := (x i + 1) / Q
  have hy : Monotone y := fun _ _ h => Nat.div_le_div_right (hz h)
  have hc : Monotone c := fun _ _ h => Nat.div_le_div_right
    (Nat.add_le_add_right ((sortedPositions_strictMono S).monotone h) 1)
  let pick (u : ℕ) := if h : ∃ i ∈ Ico a b, y (i + 1) = u then h.choose + 1 else a
  let pay (i : ℕ) := ∑ r ∈ Ico a (pick (c i)), gapCost y r
  have endpoints (u : ℕ) : a ≤ pick u ∧ pick u ≤ b := by
    unfold pick
    split
    · rename_i h
      have := mem_Ico.mp h.choose_spec.1
      omega
    · exact ⟨le_rfl,hab⟩
  have chosen (i : ℕ) (hi : i < S.card) : y (pick (c i)) = c i := by
    have e : ∃ j ∈ Ico a b, y (j + 1) = c i :=
      (mem_candidates.mp (sortedPositions_mem hi)).2.2.2
    unfold pick
    rw [dite_eq_left e]
    exact e.choose_spec.2
  have each (i : ℕ) (hi : i ∈ range (S.card - 1)) :
      gapCost x i ≤ Real.log (1 + (Q:ℝ)) + (pay (i + 1) - pay i) := by
    replace hi := mem_range.mp hi
    have e₁ := chosen i (by omega)
    have e₂ := chosen (i+1) (by omega)
    have ord : pick (c i) ≤ pick (c (i+1)) := by
      rcases (hc (Nat.le_succ i)).eq_or_lt with he | he
      · exact le_of_eq (congrArg pick he)
      · by_contra! hh
        have hbad := hy hh.le
        rw [e₁, e₂] at hbad
        exact he.not_ge hbad
    have cost := movement hy (endpoints (c i)).1 ord
    rw [e₁, e₂] at cost
    exact (cell_step hQ (x i) (x (i+1))).trans (add_le_add le_rfl cost)
  have hs := sum_le_sum each
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_sub] at hs
  refine hs.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..))
      (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · refine (sub_le_self _ (sum_nonneg fun i _ => gapCost_nonneg y i)).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => gapCost_nonneg y i)
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨hi,hi'.trans_le (endpoints _).2⟩

end Erdos1110.Packing

end PackingCandidates

section ExtractionSlots

/-!
Pass between occupied ranks and physical slots. A common record may conceal
the true integer time of an occupation. On a segment following a fixed past,
it nevertheless fixes every coarse cell, hence the candidate slots. A final
cell of length Q is allowed as a separate suffix.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {a b i j t J T L Q : ℕ} {u v : Ω}

theorem cursor_mono (g : ℕ → ℕ) : Monotone (cursor g) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cursor_succ]
  exact Nat.le_add_right ..

theorem cursor_at {y : ℕ → ℕ} (hy : LongWait.Path y J T) (hi : i < J) :
    cursor (LongWait.gap y) (i+1) = y i + 1 := by
  induction i with
  | zero => simp [cursor_succ, LongWait.gap]
  | succ i ih =>
    rw [cursor_succ _ (i+1), ih (by omega), LongWait.gap_succ]
    have h : y i < y (i + 1) := hy.lt (Nat.lt_succ_self _) hi
    omega

theorem cursor_before {y : ℕ → ℕ} (hy : LongWait.Path y J T) (hi : i < J)
    (ha : a ≤ J) : y i < cursor (LongWait.gap y) a ↔ i < a := by
  cases a with
  | zero => simp
  | succ a =>
    rw [cursor_at hy ha]
    constructor
    · intro h
      by_contra! h'
      have := hy.lt (show a < i by omega) hi
      omega
    · intro h
      have := hy.mono (show i ≤ a by omega) ha
      omega

theorem cursor_le_horizon {y : ℕ → ℕ} (hy : LongWait.Path y J T)
    (ha : a ≤ J) : cursor (LongWait.gap y) a ≤ T := by
  cases a with
  | zero => simp
  | succ a => rw [cursor_at hy ha]; exact hy.bound ha

theorem past_cursor (hu : LongWait.Path (x u) J T) (hv : LongWait.Path (x v) J T)
    (ha : a ≤ J) (same : Agrees (LongWait.code x c) 0 a u v) :
    cursor (LongWait.gap (x u)) a = cursor (LongWait.gap (x v)) a := by
  cases a with
  | zero => simp
  | succ a =>
    rw [cursor_at hu ha, cursor_at hv ha]
    exact congrArg (fun z : ℕ × Α => z.1 + 1)
      (same a (mem_Ico.mpr ⟨a.zero_le, Nat.lt_succ_self a⟩))

/-- Empty slots are represented by none. -/
noncomputable def slot (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (J : ℕ) (ω : Ω)
    (t : ℕ) : Option Α :=
  if h : ∃ i < J, x ω i = t then some (c ω h.choose) else none

theorem slot_some (hu : LongWait.Path (x u) J T) {s : Α} :
    slot x c J u t = some s ↔ ∃ i < J, x u i = t ∧ c u i = s := by
  unfold slot
  split
  next h =>
    obtain ⟨hi, hit⟩ := h.choose_spec
    constructor
    · intro he
      exact ⟨_, hi, hit, Option.some.inj he⟩
    · rintro ⟨j, hj, hjt, rfl⟩
      have he : h.choose = j := by
        rcases lt_trichotomy h.choose j with h'|h'|h'
        · have := hu.lt h' hj
          omega
        · exact h'
        · have := hu.lt h' hi
          omega
      rw [he]
  next h =>
    constructor
    · simp
    · rintro ⟨j, hj, hjt, _⟩
      exact (h ⟨j, hj, hjt⟩).elim

theorem slot_at (hu : LongWait.Path (x u) J T) (hi : i < J) :
    slot x c J u (x u i) = some (c u i) :=
  (slot_some hu).mpr ⟨i, hi, rfl, rfl⟩

private theorem transfer_slot (hu : LongWait.Path (x u) J T) (hv : LongWait.Path (x v) J T)
    (ha : a ≤ J) (same : Agrees (LongWait.code x c) 0 a u v)
    (ht : t < cursor (LongWait.gap (x u)) a) {s : Α}
    (hs : slot x c J u t = some s) : slot x c J v t = some s := by
  obtain ⟨i, hi, rfl, rfl⟩ := (slot_some hu).mp hs
  have he := same i (mem_Ico.mpr ⟨i.zero_le, (cursor_before hu hi ha).mp ht⟩)
  exact (slot_some hv).mpr ⟨i, hi, congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩

theorem past_slot (hu : LongWait.Path (x u) J T) (hv : LongWait.Path (x v) J T)
    (ha : a ≤ J) (same : Agrees (LongWait.code x c) 0 a u v)
    (ht : t < cursor (LongWait.gap (x u)) a) :
    slot x c J u t = slot x c J v t := by
  cases he : slot x c J u t with
  | some s => exact (transfer_slot hu hv ha same ht he).symm
  | none =>
    cases he' : slot x c J v t with
    | none => rfl
    | some s =>
      rw [past_cursor hu hv ha same] at ht
      exact he.symm.trans (transfer_slot hv hu ha same.symm ht he')

/-- Rankwise records of coarse displacements. -/
def record (x : Ω → ℕ → ℕ) (Q L : ℕ) (ω : Ω) : ℕ → ℕ :=
  digit (LongWait.gap (x ω)) Q L

/-- For fixed past, all cell indices agree through a stretch of ranks
whose records contain no long marker. -/
theorem cell_eq (hu : LongWait.Path (x u) J T) (hv : LongWait.Path (x v) J T)
    (hb : b ≤ J) (same : Agrees (LongWait.code x c) 0 a u v)
    (recEq : Agrees (record x Q L) 0 J u v)
    (hno : ∀ k ∈ Ico a b, record x Q L u k ≠ 1) (hai : a ≤ i) (hib : i ≤ b) :
    cell (LongWait.gap (x u)) Q i = cell (LongWait.gap (x v)) Q i := by
  induction i, hai using Nat.le_induction with
  | base => unfold cell; rw [past_cursor hu hv (hib.trans hb) same]
  | succ k hak ih =>
    have he := recEq k (mem_Ico.mpr ⟨k.zero_le, lt_of_lt_of_le hib hb⟩)
    have hne := hno k (mem_Ico.mpr ⟨hak, hib⟩)
    have hne' : record x Q L v k ≠ 1 := fun h => hne (he.trans h)
    have hle : LongWait.gap (x u) k ≤ L := le_of_not_gt (mt digit_eq_one.mpr hne)
    have hle' : LongWait.gap (x v) k ≤ L := le_of_not_gt (mt digit_eq_one.mpr hne')
    rw [cell_succ, cell_succ, ih (Nat.le_of_lt hib), ← digit_sub_one (Q := Q) hle,
      ← digit_sub_one (Q := Q) hle']
    unfold record at he
    rw [he]

theorem candidates_eq {f g : ℕ → ℕ}
    (hstart : f a = g a) (hend : f b / Q = g b / Q)
    (hcell : ∀ i ∈ Ico a b, f (i+1) / Q = g (i+1) / Q) :
    Packing.candidates f Q a b = Packing.candidates g Q a b := by
  ext t
  simp only [Packing.mem_candidates]
  have hmem : (∃ i ∈ Ico a b, f (i+1) / Q = (t+1)/Q) ↔
      (∃ i ∈ Ico a b, g (i+1) / Q = (t+1)/Q) := by
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨i, hi, (hcell i hi).symm.trans he⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨i, hi, (hcell i hi).trans he⟩
  rw [hstart, hend, hmem]
  constructor
  · rintro ⟨h₁, _, h₃, h₄⟩
    exact ⟨h₁, lt_of_not_ge fun h => h₃.not_ge
      (Nat.div_le_div_right (h.trans (Nat.le_succ t))), h₃, h₄⟩
  · rintro ⟨h₁, _, h₃, h₄⟩
    rw [← hend] at h₃
    exact ⟨h₁, lt_of_not_ge fun h => h₃.not_ge
      (Nat.div_le_div_right (h.trans (Nat.le_succ t))), hend ▸ h₃, h₄⟩

/-- A fixed initial past followed by candidate slots, with only quiet slots
between them. There is no condition on the unused suffix of a path. -/
structure Framed (V : Finset Ω) (s : Ω → ℕ → Option Α)
    (S : Finset ℕ) (lo T : ℕ) : Prop where
  inside : ∀ t ∈ S, lo ≤ t ∧ t < T
  past : ∀ u ∈ V, ∀ v ∈ V, Agrees s 0 lo u v
  quiet : ∀ u ∈ V, ∀ j ∈ S, ∀ t ∈ Ico lo (j+1), t ∉ S → s u t = none

theorem Framed.subset {S : Finset ℕ} {lo : ℕ} {s : Ω → ℕ → Option Α}
    (h : Framed W s S lo T) (hs : V ⊆ W) : Framed V s S lo T where
  inside := h.inside
  past := fun u hu v hv => h.past u (hs hu) v (hs hv)
  quiet := fun u hu => h.quiet u (hs hu)

theorem position_le (hu : LongWait.Path (x u) J T) (hv : LongWait.Path (x v) J T)
    (hi : i < J) (earlier : Agrees (LongWait.code x c) 0 i u v)
    (he : slot x c J u (x u i) = slot x c J v (x u i)) :
    x v i ≤ x u i := by
  rw [slot_at hu hi] at he
  obtain ⟨j, hj, hjt, _⟩ := (slot_some hv).mp he.symm
  have hij : i ≤ j := by
    by_contra! h
    have hp : x u j = x v j := congrArg Prod.fst (earlier j (mem_Ico.mpr ⟨j.zero_le, h⟩))
    exact (hu.lt h hi).ne (hp.trans hjt)
  exact (hv.mono hij hj).trans_eq hjt

/-- To recover the ranks it suffices to see both slot codes at the union
of the occupied slots of the two paths. -/
theorem recover_code (hu : LongWait.Path (x u) J T) (hv : LongWait.Path (x v) J T)
    (hb : b ≤ J) (past : Agrees (LongWait.code x c) 0 a u v)
    (forward : ∀ i ∈ Ico a b, slot x c J u (x u i) = slot x c J v (x u i))
    (backward : ∀ i ∈ Ico a b, slot x c J v (x v i) = slot x c J u (x v i)) :
    Agrees (LongWait.code x c) a b u v := by
  suffices he : ∀ i < b, LongWait.code x c u i = LongWait.code x c v i from
    fun i hi => he i (mem_Ico.mp hi).2
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases ha : i < a
    · exact past i (mem_Ico.mpr ⟨i.zero_le, ha⟩)
    have hpre : Agrees (LongWait.code x c) 0 i u v :=
      fun j hj => ih j (mem_Ico.mp hj).2 ((mem_Ico.mp hj).2.trans hi)
    have hm := mem_Ico.mpr ⟨le_of_not_gt ha, hi⟩
    have hij := hi.trans_le hb
    have eq := le_antisymm (position_le hv hu hij hpre.symm (backward i hm))
      (position_le hu hv hij hpre (forward i hm))
    have h := forward i hm
    rw [slot_at hu hij, eq, slot_at hv hij] at h
    exact Prod.ext eq (Option.some.inj h)

/-- The hypotheses shared by all paths in a single segment. -/
structure Segment (V : Finset Ω) (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α)
    (J T Q L a b : ℕ) : Prop where
  pos : 0 < Q
  le : a ≤ b
  bound : b ≤ J
  path : ∀ u ∈ V, LongWait.Path (x u) J T
  past : ∀ u ∈ V, ∀ v ∈ V, Agrees (LongWait.code x c) 0 a u v
  same : ∀ u ∈ V, ∀ v ∈ V, Agrees (record x Q L) 0 J u v
  noLong : ∀ u ∈ V, ∀ i ∈ Ico a b, record x Q L u i ≠ 1

def cand (x : Ω → ℕ → ℕ) (Q a b : ℕ) (u : Ω) : Finset ℕ :=
  Packing.candidates (cursor (LongWait.gap (x u))) Q a b

namespace Segment

variable (h : Segment V x c J T Q L a b)
include h

theorem lo_eq (hu : u ∈ V) (hv : v ∈ V) :
    cursor (LongWait.gap (x u)) a = cursor (LongWait.gap (x v)) a :=
  past_cursor (h.path u hu) (h.path v hv) (h.le.trans h.bound) (h.past u hu v hv)

theorem end_eq (hu : u ∈ V) (hv : v ∈ V) :
    cell (LongWait.gap (x u)) Q b = cell (LongWait.gap (x v)) Q b :=
  cell_eq (h.path u hu) (h.path v hv) h.bound (h.past u hu v hv) (h.same u hu v hv)
    (h.noLong u hu) h.le le_rfl

theorem cand_eq (hu : u ∈ V) (hv : v ∈ V) : cand x Q a b u = cand x Q a b v := by
  apply candidates_eq (h.lo_eq hu hv) (h.end_eq hu hv)
  intro i hi
  exact cell_eq (h.path u hu) (h.path v hv) h.bound (h.past u hu v hv)
    (h.same u hu v hv) (h.noLong u hu)
    (Nat.le_succ_of_le (mem_Ico.mp hi).1) (mem_Ico.mp hi).2

theorem covered (hu : u ∈ V) (hi : i ∈ Ico a b) :
    x u i ∈ cand x Q a b u ∨ (x u i + 1) / Q = cell (LongWait.gap (x u)) Q b := by
  obtain ⟨hai, hib⟩ := mem_Ico.mp hi
  have hp := h.path u hu
  have hij := hib.trans_le h.bound
  have ht := (cursor_before hp hij h.bound).mpr hib
  have hd : (x u i + 1) / Q ≤ cell (LongWait.gap (x u)) Q b :=
    Nat.div_le_div_right ht
  rcases hd.eq_or_lt with he|hl
  · exact Or.inr he
  · refine Or.inl (Packing.mem_candidates.mpr ⟨?_, ht, hl, i, hi, ?_⟩)
    · exact le_of_not_gt fun ht' =>
        hai.not_gt ((cursor_before hp hij (h.le.trans h.bound)).mp ht')
    · rw [cursor_at hp hij]

theorem frame (hu : u ∈ V) :
    Framed V (slot x c J) (cand x Q a b u) (cursor (LongWait.gap (x u)) a) T := by
  constructor
  · intro t ht
    obtain ⟨hlo, hhi, _⟩ := Packing.mem_candidates.mp ht
    exact ⟨hlo, hhi.trans_le (cursor_le_horizon (h.path u hu) h.bound)⟩
  · intro y hy z hz t ht
    rw [h.lo_eq hu hy] at ht
    exact past_slot (h.path y hy) (h.path z hz) (h.le.trans h.bound)
      (h.past y hy z hz) (mem_Ico.mp ht).2
  · intro y hy j hj t ht hout
    rw [h.cand_eq hu hy] at hj hout
    rw [h.lo_eq hu hy] at ht
    obtain ⟨_, hhi, hcell, _⟩ := Packing.mem_candidates.mp hj
    obtain ⟨hlo, htj⟩ := mem_Ico.mp ht
    cases hs : slot x c J y t with
    | none => rfl
    | some s =>
      obtain ⟨i, hi, rfl, _⟩ := (slot_some (h.path y hy)).mp hs
      have ha : a ≤ i := le_of_not_gt fun hi' =>
        hlo.not_gt ((cursor_before (h.path y hy) hi (h.le.trans h.bound)).mpr hi')
      have hb := (cursor_before (h.path y hy) hi h.bound).mp
        (lt_of_le_of_lt (Nat.le_of_lt_succ htj) hhi)
      rcases h.covered hy (mem_Ico.mpr ⟨ha, hb⟩) with hm|he
      · exact (hout hm).elim
      · have hd : (x y i + 1) / Q ≤ (j + 1) / Q :=
          Nat.div_le_div_right (Nat.succ_le_succ (Nat.le_of_lt_succ htj))
        exact (hcell.not_ge (he.symm.le.trans hd)).elim

end Segment

end Erdos1110.Extraction

end ExtractionSlots

section ExtractionMeasures

/-!
Transfer a candidate estimate to the sum over occupied rank words. Only
the last coarse cell is paid separately. The price is the number of possible
slot patterns in that cell, independent of the length of the segment.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {w : Ω → ℕ → ℝ} {a b i j t J T L Q : ℕ} {u v y : Ω}

/-- Assign each block of slots to its last candidate. -/
noncomputable def blocks (w : Ω → ℕ → ℝ) (f : ℕ → ℕ) (u : Ω) (i : ℕ) : ℝ :=
  ∏ t ∈ Ico (f i) (f (i+1)), w u t

/-- Assign to each occupied rank all slots since the preceding occupation. -/
noncomputable def rankWeight (x : Ω → ℕ → ℕ) (w : Ω → ℕ → ℝ)
    (u : Ω) (i : ℕ) : ℝ := blocks w (cursor (LongWait.gap (x u))) u i

/-- Drop any initial quiet stretch before the first candidate. -/
def cut (z : ℕ → ℕ) : ℕ → ℕ
  | 0 => z 0
  | i+1 => z i + 1

theorem cut_mono {z : ℕ → ℕ} (hz : StrictMono z) : Monotone (cut z) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact Nat.le_succ _
  | succ i => exact Nat.succ_le_succ (hz (Nat.lt_succ_self i)).le

noncomputable def candidateWeight (w : Ω → ℕ → ℝ) (S : Finset ℕ) :=
  blocks w (cut (Packing.sortedPositions S))

noncomputable def candidateCode (s : Ω → ℕ → Option Α) (S : Finset ℕ) (u : Ω) (i : ℕ) :=
  s u (Packing.sortedPositions S i)

theorem blocks_product (w : Ω → ℕ → ℝ) (u : Ω) {f : ℕ → ℕ} (hf : Monotone f)
    (hab : a ≤ b) :
    (∏ i ∈ Ico a b, blocks w f u i) = ∏ t ∈ Ico (f a) (f b), w u t := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [prod_Ico_succ_top hk, ih]
    exact prod_Ico_consecutive _ (hf hk) (hf (Nat.le_succ k))

theorem blocks_valid {f : ℕ → ℕ} (hw : ∀ t < T, 0 < w u t ∧ w u t ≤ 1)
    (hi : f (i+1) ≤ T) :
    0 < blocks w f u i ∧ blocks w f u i ≤ 1 := by
  have h (t : ℕ) (ht : t ∈ Ico (f i) (f (i+1))) := hw t ((mem_Ico.mp ht).2.trans_le hi)
  exact ⟨prod_pos fun t ht => (h t ht).1,
    prod_le_one₀ (fun t ht => (h t ht).1.le) (fun t ht => (h t ht).2)⟩

theorem rankWeight_valid (hpath : LongWait.Path (x u) J T)
    (hw : ∀ t < T, 0 < w u t ∧ w u t ≤ 1) (hi : i < J) :
    0 < rankWeight x w u i ∧ rankWeight x w u i ≤ 1 :=
  blocks_valid hw (cursor_le_horizon hpath hi)

theorem candidateWeight_valid {S : Finset ℕ}
    (hw : ∀ t < T, 0 < w u t ∧ w u t ≤ 1)
    (small : ∀ t ∈ S, t < T) (hi : i < S.card) :
    0 < candidateWeight w S u i ∧ candidateWeight w S u i ≤ 1 :=
  blocks_valid hw (small _ (Packing.sortedPositions_mem hi))

/-- Discarding factors from a product of numbers in [0,1] can only
increase it, including when the larger slot set is empty. -/
theorem prod_restrict {S R : Finset ℕ} {f : ℕ → ℝ} (hs : S ⊆ R)
    (h : ∀ i ∈ R, 0 ≤ f i ∧ f i ≤ 1) :
    (∏ i ∈ R, f i) ≤ ∏ i ∈ S, f i := by
  have hsmall : (∏ i ∈ R \ S, f i) ≤ 1 :=
    prod_le_one₀ (fun i hi => (h i (mem_sdiff.mp hi).1).1)
      (fun i hi => (h i (mem_sdiff.mp hi).1).2)
  rw [← prod_sdiff hs]
  exact mul_le_of_le_one_left (prod_nonneg fun i hi => (h i (hs hi)).1) hsmall

/-- All occupied-rank weights in a segment include the slots used in the
candidate product. -/
theorem candidate_domination (hpath : LongWait.Path (x u) J T)
    (hw : ∀ t < T, 0 < w u t ∧ w u t ≤ 1) (Q : ℕ) (hab : a ≤ b) (hb : b ≤ J) :
    (∏ i ∈ Ico a b, rankWeight x w u i) ≤
      ∏ i ∈ range (cand x Q a b u).card, candidateWeight w (cand x Q a b u) u i := by
  let S := cand x Q a b u
  let z := Packing.sortedPositions S
  let f := cursor (LongWait.gap (x u))
  change (∏ i ∈ Ico a b, blocks w f u i) ≤ ∏ i ∈ range S.card, blocks w (cut z) u i
  rw [blocks_product w u (cursor_mono _) hab, ← Nat.Ico_zero_eq_range,
    blocks_product w u (cut_mono (Packing.sortedPositions_strictMono S)) (Nat.zero_le _)]
  apply prod_restrict
  · intro t ht
    obtain ⟨hl, hh⟩ := mem_Ico.mp ht
    have hsub (i : ℕ) (hi : i < S.card) : f a ≤ z i ∧ z i < f b := by
      obtain ⟨h₀, h₁, _⟩ := Packing.mem_candidates.mp
        (show z i ∈ cand x Q a b u from Packing.sortedPositions_mem hi)
      exact ⟨h₀, h₁⟩
    cases hs : S.card with
    | zero =>
      rw [hs] at hh
      exact (hh.not_ge hl).elim
    | succ k =>
      have hk : k < S.card := by omega
      rw [hs] at hh
      exact mem_Ico.mpr ⟨(hsub 0 (by omega)).1.trans hl,
        lt_of_le_of_lt (Nat.le_of_lt_succ hh) (hsub k hk).2⟩
  · intro t ht
    have ht' := (mem_Ico.mp ht).2.trans_le (cursor_le_horizon hpath hb)
    exact ⟨(hw t ht').1.le, (hw t ht').2⟩

/-- At most Q slots of the last touched cell are omitted from the candidates. -/
def suffix (s : Ω → ℕ → Option Α) (Q d : ℕ) (u : Ω) (r : Fin Q) :=
  s u (Q * d + r.val - 1)

theorem suffix_eq {d : ℕ} {s : Ω → ℕ → Option Α} (hQ : 0 < Q)
    (ht : (t + 1) / Q = d) (he : suffix s Q d u = suffix s Q d v) :
    s u t = s v t := by
  have e : Q * d + (t+1) % Q - 1 = t := by
    rw [← ht, Nat.add_comm, Nat.mod_add_div]
    exact Nat.add_sub_cancel _ _
  have h := congrFun he (⟨(t+1) % Q, Nat.mod_lt _ hQ⟩ : Fin Q)
  simpa only [suffix, e] using h

theorem candidateCode_eq {s : Ω → ℕ → Option Α} {S : Finset ℕ}
    (h : Agrees (candidateCode s S) 0 S.card u v) (ht : t ∈ S) : s u t = s v t := by
  obtain ⟨j, hj, rfl⟩ := Packing.exists_sortedPositions ht
  exact h j (mem_Ico.mpr ⟨j.zero_le, hj⟩)

namespace Segment

variable (h : Segment V x c J T Q L a b)
include h

theorem trace_eq (hy : y ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (he : Agrees (candidateCode (slot x c J) (cand x Q a b y)) 0
      (cand x Q a b y).card u v)
    (hend : suffix (slot x c J) Q (cell (LongWait.gap (x y)) Q b) u =
      suffix (slot x c J) Q (cell (LongWait.gap (x y)) Q b) v) :
    Agrees (LongWait.code x c) a b u v := by
  apply recover_code (h.path u hu) (h.path v hv) h.bound (h.past u hu v hv)
  · intro i hi
    rcases h.covered hu hi with hm|hd
    · rw [h.cand_eq hu hy] at hm
      exact candidateCode_eq he hm
    · exact suffix_eq h.pos (hd.trans (h.end_eq hu hy)) hend
  · intro i hi
    rcases h.covered hv hi with hm|hd
    · rw [h.cand_eq hv hy] at hm
      exact candidateCode_eq he.symm hm
    · exact suffix_eq h.pos (hd.trans (h.end_eq hv hy)) hend.symm

/-- Bound a sum over different occupied words by the candidate partition
times the number of possible suffixes. No past is allowed to vary here. -/
theorem to_candidates [Fintype Α] (hy : y ∈ V)
    (hw : ∀ u ∈ V, ∀ t < T, 0 < w u t ∧ w u t ≤ 1)
    (sep : Separated (LongWait.code x c) a b V) :
    (∑ u ∈ V, ∏ i ∈ Ico a b, rankWeight x w u i) ≤
      (Fintype.card (Option Α) : ℝ) ^ Q * partition V
        (candidateCode (slot x c J) (cand x Q a b y))
        (candidateWeight w (cand x Q a b y)) (cand x Q a b y).card := by
  let S := cand x Q a b y
  let key := suffix (slot x c J) Q (cell (LongWait.gap (x y)) Q b)
  let f := candidateCode (slot x c J) S
  let g := candidateWeight w S
  let P := partition V f g S.card
  have hsum (k : Fin Q → Option Α) :
      (∑ u ∈ V with key u = k, ∏ i ∈ Ico a b, rankWeight x w u i) ≤ P := by
    let U := V.filter fun u => key u = k
    have hs : U ⊆ V := filter_subset _ _
    have hsep : Separated f 0 S.card U := by
      intro u hu v hv he
      exact sep u (hs hu) v (hs hv) (h.trace_eq hy (hs hu) (hs hv) he
        ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
    refine le_trans ?_ (le_partition hs hsep g)
    refine sum_le_sum fun u hu => ?_
    have hdom := candidate_domination (h.path u (hs hu)) (hw u (hs hu)) Q h.le h.bound
    rw [h.cand_eq (hs hu) hy] at hdom
    exact hdom
  rw [← sum_fiberwise V key]
  refine (sum_le_sum fun k _ => hsum k).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

end Segment

end Erdos1110.Extraction

end ExtractionMeasures

section ExtractionDeterministic

/-!
Local pressure on bounded-gap candidate families gives a uniform bound
for occupied words in one segment. The last cell cost and the bounded-length
cost enter one fixed fee paid at each cut. This is the finite estimate (4)
in ShortExtraction.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {w : Ω → ℕ → ℝ} {a b J T L Q B : ℕ} {u : Ω} {η : ℝ}

/-- The exact finite input required from the two counts. It suffices to
control the few families that can occur on a prescribed list of candidates
with fixed earlier slot symbols. -/
def CandidatePressure (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (W : Finset Ω) (J T : ℕ) (κ G : ℝ) (B : ℕ) : Prop :=
  ∀ V : Finset Ω, V ⊆ W → V.Nonempty → ∀ (S : Finset ℕ) (lo : ℕ),
    Framed V (slot x c J) S lo T →
    (∑ i ∈ range (S.card - 1), Packing.gapCost (Packing.sortedPositions S) i) ≤
        G * S.card →
    B ≤ S.card →
    partition V (candidateCode (slot x c J) S) (candidateWeight w S) S.card ≤
        Real.exp (κ * S.card)

theorem CandidatePressure.subset {κ G : ℝ}
    (h : CandidatePressure x c w W J T κ G B) (hs : V ⊆ W) :
    CandidatePressure x c w V J T κ G B :=
  fun U hu => h U (hu.trans hs)

/-- Trivial alphabet bound, also covering a very sparse set of candidates. -/
theorem trivial_cap {Δ : Type*} [Fintype Δ] [Nonempty Δ] (d : Ω → ℕ → Δ)
    {m : ℕ} (hne : V.Nonempty) (hw : ∀ v ∈ V, ∀ i < m, 0 < w v i ∧ w v i ≤ 1) :
    partition V d w m ≤ Real.exp (Real.log (Fintype.card Δ) * m) := by
  have hp : 0 < partition V d w m :=
    partition_pos d hne fun v hv i hi => (hw v hv i hi).1
  rw [← Real.log_le_iff_le_exp hp, ← sum_mark_range hne]
  calc
    _ ≤ ∑ _i ∈ range m, Real.log (Fintype.card Δ) :=
      sum_le_sum fun i hi => mark_cap hne hw d (mem_range.mp hi)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

variable [Fintype Α]

/-- Log alphabet size, including the empty symbol. -/
noncomputable def alphabet (Α : Type*) [Fintype Α] : ℝ :=
  Real.log (Fintype.card (Option Α))

theorem alphabet_nonneg (Α : Type*) [Fintype Α] : 0 ≤ alphabet Α :=
  Real.log_natCast_nonneg _

/-- Fixed fee at every cut including the cost of retaining the final cell
as a completely unrestricted pattern. -/
noncomputable def cutFee (Α : Type*) [Fintype Α] (Q B : ℕ) : ℝ :=
  alphabet Α * Q + alphabet Α * B

theorem cutFee_nonneg (Α : Type*) [Fintype Α] (Q B : ℕ) : 0 ≤ cutFee Α Q B :=
  add_nonneg (mul_nonneg (alphabet_nonneg Α) (Nat.cast_nonneg _))
    (mul_nonneg (alphabet_nonneg Α) (Nat.cast_nonneg _))

/-- A segment pays a fixed fee, an arbitrarily small charge per occupied
rank, and the additive loss carried by its record. -/
theorem candidate_bound {S : Finset ℕ} {lo r : ℕ} {E : ℝ} (hη : 0 < η)
    (hQ : 0 < Q) (hsub : V ⊆ W) (hne : V.Nonempty)
    (frame : Framed V (slot x c J) S lo T)
    (hw : ∀ v ∈ W, ∀ t < T, 0 < w v t ∧ w v t ≤ 1)
    (hc : S.card ≤ Q * r) (hE : 0 ≤ E)
    (budget : (∑ i ∈ range (S.card-1), Packing.gapCost (Packing.sortedPositions S) i) ≤
      S.card * Real.log (1 + (Q : ℝ)) + E)
    (pressure : CandidatePressure x c w W J T (η / Q)
      (Real.log (1 + (Q : ℝ)) + alphabet Α) B) :
    partition V (candidateCode (slot x c J) S) (candidateWeight w S) S.card ≤
      Real.exp (alphabet Α * B + η * r + E) := by
  have hh : 0 ≤ alphabet Α := alphabet_nonneg _
  have htriv :
      partition V (candidateCode (slot x c J) S) (candidateWeight w S) S.card ≤
        Real.exp (alphabet Α * S.card) :=
    trivial_cap _ hne (fun v hv _ hi =>
      candidateWeight_valid (hw v (hsub hv)) (fun t ht => (frame.inside t ht).2) hi)
  by_cases hbig : B ≤ S.card
  · by_cases hhigh : alphabet Α * S.card ≤ E
    · exact htriv.trans (Real.exp_le_exp.mpr
        (hhigh.trans (le_add_of_nonneg_left (by positivity))))
    have hgood : (∑ i ∈ range (S.card-1), Packing.gapCost (Packing.sortedPositions S) i) ≤
        (Real.log (1 + (Q : ℝ)) + alphabet Α) * S.card := by linarith
    apply (pressure V hsub hne S lo frame hgood hbig).trans
    apply Real.exp_le_exp.mpr
    have hk : (η / Q) * S.card ≤ η * r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hcr : (S.card : ℝ) ≤ Q * (r : ℝ) := by exact_mod_cast hc
      exact (mul_le_mul_of_nonneg_left hcr hη.le).trans_eq (by ring)
    exact hk.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hE))
  · apply htriv.trans
    apply Real.exp_le_exp.mpr
    have hi := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_of_not_ge hbig) : (S.card : ℝ) ≤ B) hh
    exact hi.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hE))

theorem Segment.occupied_bound (seg : Segment V x c J T Q L a b)
    (hη : 0 < η) (hsub : V ⊆ W) (hu : u ∈ V)
    (hw : ∀ v ∈ W, ∀ t < T, 0 < w v t ∧ w v t ≤ 1)
    (sep : Separated (LongWait.code x c) a b V)
    (pressure : CandidatePressure x c w W J T (η / Q)
      (Real.log (1 + (Q : ℝ)) + alphabet Α) B) :
    (∑ v ∈ V, ∏ i ∈ Ico a b, rankWeight x w v i) ≤
      Real.exp (cutFee Α Q B + η * ((b - a : ℕ) : ℝ) + ∑ i ∈ Ico a b, loss (record x Q L u i)) := by
  let S := cand x Q a b u
  let E := ∑ i ∈ Ico a b, loss (record x Q L u i)
  have hE : 0 ≤ E := sum_nonneg fun _ _ => loss_nonneg _
  have he : E = ∑ i ∈ Ico a b,
      Real.log (1 + (disp (LongWait.gap (x u)) Q i : ℝ)) := by
    apply sum_congr rfl
    intro i hi
    have hle : LongWait.gap (x u) i ≤ L :=
      le_of_not_gt (mt digit_eq_one.mpr (seg.noLong u hu i hi))
    unfold loss record
    rw [digit_sub_one hle]
  have budget : (∑ i ∈ range (S.card-1), Packing.gapCost (Packing.sortedPositions S) i) ≤
      S.card * Real.log (1 + (Q : ℝ)) + E := by
    rw [he]
    exact Packing.cost_candidates (cursor_mono _) seg.pos seg.le
  have htest := candidate_bound hη seg.pos hsub ⟨u, hu⟩ (seg.frame hu) hw
    (Packing.card_candidates _ a b seg.pos) hE budget pressure
  refine (seg.to_candidates hu (fun v hv => hw v (hsub hv)) sep).trans ?_
  apply (mul_le_mul_of_nonneg_left htest (show 0 ≤ (Fintype.card (Option Α) : ℝ) ^ Q
    by positivity)).trans
  have hpow : (Fintype.card (Option Α) : ℝ) ^ Q = Real.exp (alphabet Α * Q) := by
    rw [mul_comm, Real.exp_nat_mul, alphabet, Real.exp_log (by positivity)]
  rw [hpow, ← Real.exp_add]
  unfold cutFee
  simp only [E, add_assoc, le_refl]

end Erdos1110.Extraction

/-!
Finite choice of thresholds. A single longest gap is free, including when it
lands in the selected band. The constants may depend on the finitely many
chosen thresholds but are independent of the horizon and of the family.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {M L J N e d : ℕ} {g r : ℕ → ℕ} {A B C η : ℝ}

theorem log_gap_nonneg (k : ℕ) : 0 ≤ Real.log (1 + (k : ℝ)) :=
  Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem log_gap_mono {k l : ℕ} (h : k ≤ l) :
    Real.log (1 + (k : ℝ)) ≤ Real.log (1 + (l : ℝ)) :=
  Real.log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h))

/-- Each rank can contribute to at most one of the disjoint bands. -/
theorem band_disjoint (hr : Monotone r) (g : ℕ → ℕ) (d i : ℕ) :
    (∑ j ∈ range d, medium g (r j) (r (j+1)) i) ≤ Real.log (1 + (g i : ℝ)) := by
  by_cases h : ∃ j ∈ range d, r j < g i ∧ g i ≤ r (j+1)
  · obtain ⟨j, hj, hjl, hjr⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · exact le_of_eq (ite_eq_left ⟨hjl, hjr⟩)
    · intro k _ hkj
      apply ite_eq_right
      intro hk
      rcases hkj.lt_or_gt with hlt|hlt
      · exact hjl.not_ge (hk.2.trans (hr hlt))
      · exact hk.1.not_ge (hjr.trans (hr hlt))
  · rw [sum_eq_zero]
    · exact log_gap_nonneg _
    · intro j hj
      exact ite_eq_right fun hmem => h ⟨j, hj, hmem⟩

/-- Finitely many predetermined cutoffs suffice, without taking a limit
of the empirical gap frequencies. -/
theorem exists_band (hr : Monotone r) (hd : 0 < d)
    (h : (∑ i ∈ (range J).erase e, Real.log (1 + (g i : ℝ))) ≤ (d : ℝ) * B) :
    ∃ j < d, (∑ i ∈ range J, medium g (r j) (r (j+1)) i) ≤
      B + Real.log (1 + (r (j+1) : ℝ)) := by
  have hsum :
      ∑ j ∈ range d, ∑ i ∈ (range J).erase e, medium g (r j) (r (j+1)) i ≤ (d : ℝ) * B := by
    rw [sum_comm]
    exact (sum_le_sum fun i _ => band_disjoint hr g d i).trans h
  have hsome : ∃ j ∈ range d,
      (∑ i ∈ (range J).erase e, medium g (r j) (r (j+1)) i) ≤ B := by
    by_contra! hn
    have hlt := sum_lt_sum_of_nonempty (show (range d).Nonempty from
      ⟨0, mem_range.mpr hd⟩) hn
    rw [sum_const, card_range, nsmul_eq_mul] at hlt
    exact hlt.not_ge hsum
  obtain ⟨j, hj, hsmall⟩ := hsome
  refine ⟨j, mem_range.mp hj, ?_⟩
  by_cases he : e ∈ range J
  · rw [← sum_erase_add _ _ he]
    apply add_le_add hsmall
    unfold medium
    split
    next hm => exact log_gap_mono hm.2
    next => exact log_gap_nonneg _
  · rw [erase_eq_of_notMem he] at hsmall
    exact hsmall.trans (le_add_of_nonneg_right (log_gap_nonneg _))

theorem large_cost (M : ℕ)
    (h : (∑ i ∈ (range J).erase e, Real.log (1 + (g i : ℝ))) ≤ B) :
    ((large g M J).card : ℝ) * Real.log (1 + (M : ℝ)) ≤ B + Real.log (1 + (M : ℝ)) := by
  let s := large g M J
  have hs : s.erase e ⊆ (range J).erase e := by
    intro i hi
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨hne, mem_range.mpr (mem_large.mp hi).1⟩
  have he : (((s.erase e).card : ℝ) * Real.log (1 + (M : ℝ))) ≤ B := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ h
    have hsub := sum_le_sum_of_subset_of_nonneg
      (f := fun i => Real.log (1 + (g i : ℝ))) hs (fun i _ _ => log_gap_nonneg _)
    exact (sum_le_sum fun i hi => log_gap_mono (mem_large.mp (mem_erase.mp hi).2).2.le).trans hsub
  by_cases hmem : e ∈ s
  · change (s.card : ℝ) * _ ≤ _
    rw [← card_erase_add_one hmem, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add he le_rfl
  · rw [erase_eq_of_notMem hmem] at he
    exact he.trans (le_add_of_nonneg_right (log_gap_nonneg _))

/-- Any fixed fee can be made cheap by raising the next cutoff. -/
theorem large_fee (hM : 0 < M) (hA : 0 ≤ A)
    (bound : (∑ i ∈ (range J).erase e, Real.log (1 + (g i : ℝ))) ≤ C * N)
    (choice : A * C ≤ η * Real.log (1 + (M : ℝ))) :
    A * (large g M J).card ≤ η * N + A := by
  have hlog : 0 < Real.log (1 + (M : ℝ)) := Real.log_pos <| by
    simpa using (Nat.cast_pos.mpr hM : (0:ℝ) < M)
  apply le_of_mul_le_mul_right _ hlog
  have h1 := mul_le_mul_of_nonneg_left (large_cost M bound) hA
  have h2 := mul_le_mul_of_nonneg_right choice (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-- Coefficient paid by a cell crossing, see record_expense. -/
noncomputable def crossing (η : ℝ) := 6 - Real.log η

theorem crossing_nonneg (hη : 0 < η) (hη' : η ≤ 1) : 0 ≤ crossing η := by
  unfold crossing
  linarith [Real.log_nonpos hη.le hη']

/-- The first two conditions pay for short crossings and the number of
gaps larger than M. The last pays for cuts beyond L, at a rate depending
on M but fixed before L is chosen. -/
structure Ready (η C D : ℝ) (F : ℕ → ℝ) (M L : ℕ) : Prop where
  pos : 0 < M
  inc : M ≤ L
  small : crossing η * ((M : ℝ) / ↑(M*M : ℕ)) ≤ η
  many : 2 * crossing η * C ≤ η * Real.log (1 + (M : ℝ))
  few : (D + F M) * C ≤ η * Real.log (1 + (L : ℝ))

private theorem small_crossing {n m : ℕ} (hη : 0 < η)
    (hn : crossing η / η ≤ n) (hm : 0 < m) (hnm : n ≤ m) :
    crossing η * ((m : ℝ) / ↑(m*m : ℕ)) ≤ η := by
  have hr : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have h := ((div_le_iff₀ hη).mp hn).trans (mul_le_mul_of_nonneg_right hr hη.le)
  rw [Nat.cast_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)).trans_eq (by ring)

theorem pick_levels (hη : 0 < η) (C D : ℝ) (F : ℕ → ℝ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j : ℕ, Ready η C D F (r j) (r (j+1)) := by
  let A := 2 * crossing η * C
  let B := fun n => (D + F n) * C
  have grow (y : ℝ) : ∃ n : ℕ, 0 < n ∧ crossing η / η ≤ n ∧
      A ≤ η * Real.log (1 + (n : ℝ)) ∧ y < n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max 0 (crossing η / η)) (max (Real.exp (A / η)) y))
    simp only [max_lt_iff] at hn
    refine ⟨n, Nat.cast_pos.mp hn.1.1, hn.1.2.le, ?_, hn.2.2⟩
    rw [mul_comm η, ← div_le_iff₀ hη]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [hn.2.1]
  obtain ⟨n, hn, hn', ha, _⟩ := grow 0
  have more (m : ℕ) : ∃ n : ℕ, m < n ∧ crossing η / η ≤ n ∧
      A ≤ η * Real.log (1 + (n : ℝ)) ∧ B m ≤ η * Real.log (1 + (n : ℝ)) := by
    obtain ⟨k, _, hkc, hka, hk⟩ := grow (max (m : ℝ) (Real.exp (B m / η)))
    obtain ⟨hm, he⟩ := max_lt_iff.mp hk
    refine ⟨k, Nat.cast_lt.mp hm, hkc, hka, ?_⟩
    rw [mul_comm η, ← div_le_iff₀ hη]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith
  let next := fun m => Classical.choose (more m)
  let r : ℕ → ℕ := Nat.rec n (fun _ prev => next prev)
  have hnext (i : ℕ) : r i < r (i+1) ∧ crossing η / η ≤ r (i+1) ∧
      A ≤ η * Real.log (1 + (r (i+1) : ℝ)) ∧
      B (r i) ≤ η * Real.log (1 + (r (i+1) : ℝ)) :=
    Classical.choose_spec (more (r i))
  have hstrict := strictMono_nat_of_lt_succ fun i => (hnext i).1
  refine ⟨r, hstrict, ?_⟩
  intro j
  have hnr : n ≤ r j := hstrict.monotone (Nat.zero_le j)
  have hj : 0 < r j := lt_of_lt_of_le hn hnr
  exact ⟨hj, (hnext j).1.le, small_crossing hη hn' hj hnr, ha.trans
    (mul_le_mul_of_nonneg_left (log_gap_mono hnr) hη.le), (hnext j).2.2.2⟩

/-- Uniform fee for a successful band. -/
noncomputable def allowance (η : ℝ) (L N : ℕ) : ℝ :=
  6 * η * N + (2 * crossing η + 3 * Real.log (1 + (L : ℝ)))

theorem paid_record {D : ℝ} {F : ℕ → ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (hJ : J ≤ N)
    (ready : Ready η C D F M L)
    (budget : (∑ i ∈ (range J).erase e, Real.log (1 + (g i : ℝ))) ≤ C * N)
    (band : (∑ i ∈ range J, medium g M L i) ≤ η * N + Real.log (1 + (L : ℝ))) :
    (∑ i ∈ range J, -Real.log (price η (digit g (M*M) L i))) +
      (∑ i ∈ range J, loss (digit g (M*M) L i)) ≤ allowance η L N := by
  have hM := ready.pos
  apply (record_expense hη hη' (Nat.mul_pos hM hM) (Nat.le_mul_of_pos_left _ hM)
    ready.inc g J).trans
  have hcross := crossing_nonneg hη hη'
  have hfee := large_fee hM (show 0 ≤ 2 * crossing η by positivity) budget ready.many
  have hs := mul_le_mul_of_nonneg_left ready.small (Nat.cast_nonneg (α := ℝ) J)
  have hj := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ : (J : ℝ) ≤ N) hη.le
  unfold allowance
  unfold crossing at hfee hs ⊢
  linarith

end Erdos1110.Extraction

/-!
Compose the estimate on a segment with the pathwise costs of the long ranks.
All symbols here refer to actual absolute positions and their labels.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {w q : Ω → ℕ → ℝ} {J T M L Q B N : ℕ} {u : Ω} {η C D : ℝ}

/-- A finite family of admissible paths with strictly positive slot factors. -/
structure Paths (W : Finset Ω) (x : Ω → ℕ → ℕ) (w : Ω → ℕ → ℝ)
    (J T : ℕ) : Prop where
  path : ∀ v ∈ W, LongWait.Path (x v) J T
  weight : ∀ v ∈ W, ∀ t < T, 0 < w v t ∧ w v t ≤ 1

theorem Paths.subset (h : Paths W x w J T) (hs : V ⊆ W) : Paths V x w J T :=
  ⟨fun v hv => h.path v (hs hv), fun v hv => h.weight v (hs hv)⟩

/-- Uniform reference masses as supplied by the long-wait argument. -/
structure Reference (W : Finset Ω) (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α)
    (q : Ω → ℕ → ℝ) (J N : ℕ) (η D : ℝ) : Prop where
  pos : ∀ v i, 0 < q v i
  localSum : ∀ i < J, LocalBound W (LongWait.code x c) q i (i+1) 1
  cost : ∀ v ∈ W, ∀ R : Finset ℕ, R ⊆ range J →
    Real.exp (-(η * N + D * R.card)) ≤ ∏ i ∈ R, q v i

theorem Reference.subset (h : Reference W x c q J N η D) (hs : V ⊆ W) :
    Reference V x c q J N η D :=
  ⟨h.pos, fun i hi U hu => h.localSum i hi U (hu.trans hs),
    fun v hv => h.cost v (hs hv)⟩

/-- Price at each exceptional rank is one whole segment fee. -/
noncomputable def bill (R : Finset ℕ) (d : ℕ → ℕ) (F η : ℝ) (i : ℕ) : ℝ :=
  if i ∈ R then F else η + loss (d i)

theorem bill_sum {R : Finset ℕ} (hR : R ⊆ range J) (d : ℕ → ℕ)
    (F : ℝ) (hη : 0 < η) :
    (∑ i ∈ range J, bill R d F η i) ≤
      F * R.card + η * J + ∑ i ∈ range J, loss (d i) := by
  have h (i : ℕ) (_ : i ∈ range J) :
      bill R d F η i ≤ (if i ∈ R then F else 0) + η + loss (d i) := by
    by_cases hi : i ∈ R
    · rw [bill, ite_eq_left hi, ite_eq_left hi]
      exact (le_add_of_nonneg_right hη.le).trans (le_add_of_nonneg_right (loss_nonneg _))
    · simp [bill, hi]
  have he : (range J).filter (· ∈ R) = R := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨hR hi, hi⟩⟩
  apply (sum_le_sum h).trans
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, he, sum_const, sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ F, mul_comm _ η]

variable [Fintype Α]

/-- One fixed record. The trailing fee accounts for the final segment even
if it is empty. -/
theorem one_record (path : Paths W x w J T) (ref : Reference W x c q J N η D)
    (hη : 0 < η) (hQ : 0 < Q)
    (pressure : CandidatePressure x c w W J T (η / Q)
      (Real.log (1 + (Q : ℝ)) + alphabet Α) B)
    (hu : u ∈ W) (same : ∀ v ∈ W, ∀ y ∈ W, Agrees (record x Q L) 0 J v y) :
    partition W (LongWait.code x c) (rankWeight x w) J ≤
      Real.exp (η * N + η * J +
        (D + cutFee Α Q B) * (large (LongWait.gap (x u)) L J).card + cutFee Α Q B +
        ∑ i ∈ range J, loss (record x Q L u i)) := by
  let R := large (LongWait.gap (x u)) L J
  let F := cutFee Α Q B
  let fee := bill R (record x Q L u) F η
  have hR : R ⊆ range J := filter_subset _ _
  have hrw (v : Ω) (hv : v ∈ W) (i : ℕ) (hi : i < J) :
      0 ≤ rankWeight x w v i ∧ rankWeight x w v i ≤ 1 := by
    have h := rankWeight_valid (path.path v hv) (path.weight v hv) hi
    exact ⟨h.1.le, h.2⟩
  have body : ∀ a b : ℕ, a ≤ b → b ≤ J → (∀ i ∈ Ico a b, i ∉ R) →
      LocalBound W (LongWait.code x c) (rankWeight x w) a b
        (Real.exp (F + ∑ i ∈ Ico a b, fee i)) := by
    intro a b hab hb hno V hs past sep
    rcases V.eq_empty_or_nonempty with he|⟨y, hy⟩
    · rw [he, sum_empty]
      exact (Real.exp_pos _).le
    have absent (v : Ω) (hv : v ∈ V) (i : ℕ) (hi : i ∈ Ico a b) :
        record x Q L v i ≠ 1 := by
      have hij := (mem_Ico.mp hi).2.trans_le hb
      rw [same v (hs hv) u hu i (mem_Ico.mpr ⟨i.zero_le, hij⟩)]
      exact fun he => hno i hi (mem_large.mpr ⟨hij, digit_eq_one.mp he⟩)
    have seg : Segment V x c J T Q L a b :=
      ⟨hQ, hab, hb, (path.subset hs).path, past,
        fun v hv z hz => same v (hs hv) z (hs hz), absent⟩
    have hfee : (∑ i ∈ Ico a b, fee i) = ∑ i ∈ Ico a b, (η + loss (record x Q L y i)) := by
      refine sum_congr rfl fun i hi => ?_
      change bill R _ _ _ _ = _
      rw [bill, ite_eq_right (hno i hi), same u hu y (hs hy) i
        (mem_Ico.mpr ⟨i.zero_le, (mem_Ico.mp hi).2.trans_le hb⟩)]
    rw [hfee, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm _ η, ← add_assoc]
    exact seg.occupied_bound hη hs hy path.weight sep pressure
  have est := fixed_record_bound hR hrw (fun v _ i _ => (ref.pos v i).le)
    (fun v hv => ref.cost v hv R hR)
    (show ∀ i ∈ R, fee i = F from fun i hi => ite_eq_left hi)
    (fun i _ hi => ref.localSum i hi) body
  apply est.trans
  apply Real.exp_le_exp.mpr
  have pay := bill_sum hR (record x Q L u) F hη
  change (η * N + D * R.card) + (F + ∑ i ∈ range J, bill R (record x Q L u) F η i) ≤
      η * N + η * J + (D + F) * R.card + F + ∑ i ∈ range J, loss (record x Q L u i)
  linarith

/-- A budget on all occupied ranks after one possible exemption. -/
def GapBudget (g : ℕ → ℕ) (J N : ℕ) (C : ℝ) : Prop :=
  ∃ e : ℕ, (∑ i ∈ (range J).erase e, Real.log (1 + (g i : ℝ))) ≤ C * N

def GoodBand (g : ℕ → ℕ) (M L J N : ℕ) (η : ℝ) : Prop :=
  (∑ i ∈ range J, medium g M L i) ≤ η * N + Real.log (1 + (L : ℝ))

noncomputable def feeAt (Α : Type*) [Fintype Α] (threshold : ℕ → ℕ) (M : ℕ) : ℝ :=
  cutFee Α (M*M) (threshold M)

noncomputable def overhead (η D F : ℝ) (L : ℕ) : ℝ :=
  2 * (2 * crossing η + 3 * Real.log (1 + (L : ℝ))) + D + 2 * F

/-- Remove the record restriction on one successful band. -/
theorem one_band {threshold : ℕ → ℕ} (path : Paths W x w J T)
    (ref : Reference W x c q J N η D)
    (hη : 0 < η) (hη' : η ≤ 1) (hD : 0 ≤ D) (hJ : J ≤ N)
    (ready : Ready η C D (feeAt Α threshold) M L)
    (pressure : CandidatePressure x c w W J T (η / ↑(M*M : ℕ))
      (Real.log (1 + ↑(M*M : ℕ)) + alphabet Α) (threshold M))
    (budget : ∀ u ∈ W, GapBudget (LongWait.gap (x u)) J N C)
    (band : ∀ u ∈ W, GoodBand (LongWait.gap (x u)) M L J N η) :
    partition W (LongWait.code x c) (rankWeight x w) J ≤
      Real.exp (15 * η * N + overhead η D (feeAt Α threshold M) L) := by
  let Q := M*M
  let F := feeAt Α threshold M
  let E := allowance η L N
  have expenses (u : Ω) (hu : u ∈ W) :
      (∑ i ∈ range J, -Real.log (price η (record x Q L u i))) ≤ E ∧
      (∑ i ∈ range J, loss (record x Q L u i)) ≤ E := by
    obtain ⟨e, h⟩ := budget u hu
    have hh := paid_record hη hη' hJ ready h (band u hu)
    exact ⟨(le_add_of_nonneg_right
      (sum_nonneg fun _ _ => loss_nonneg _)).trans hh,
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => price_neg_log_nonneg hη _)).trans hh⟩
  have eq : 15 * η * N + overhead η D (feeAt Α threshold M) L =
      E + (3 * η * N + (D + 2 * F) + E) := by
    unfold E allowance overhead F
    ring
  rw [eq]
  apply price_cover hη (fun u hu => (expenses u hu).1)
  intro V hsub same
  rcases V.eq_empty_or_nonempty with he|⟨u, hu⟩
  · subst V
    apply partition_le
    intro U hs _
    rw [subset_empty.mp hs, sum_empty]
    exact (Real.exp_pos _).le
  have hQ : 0 < Q := Nat.mul_pos ready.pos ready.pos
  have raw := one_record (path.subset hsub) (ref.subset hsub) hη hQ
    (pressure.subset hsub) hu same
  apply raw.trans
  apply Real.exp_le_exp.mpr
  change η * N + η * J + (D + F) * (large (LongWait.gap (x u)) L J).card +
      F + ∑ i ∈ range J, loss (record x Q L u i) ≤ _
  obtain ⟨e, h⟩ := budget u (hsub hu)
  have hfee : 0 ≤ D + F := add_nonneg hD (cutFee_nonneg _ _ _)
  have hf := large_fee (ready.pos.trans_le ready.inc) hfee h ready.few
  have hj := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ : (J:ℝ) ≤ N) hη.le
  linarith [(expenses u (hsub hu)).2]

end Erdos1110.Extraction

/-!
The deterministic finite sum theorem. The result applies uniformly in the
horizon with an additive constant fixed before the family. A family can
contribute to more than one band. No disjointness of that cover is required.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
variable {n d : ℕ} {E η : ℝ}

/-- Sum over a finite cover of records. -/
theorem partition_cover {good : Ω → ℕ → Prop} {cost : ℕ → ℝ}
    (cover : ∀ x ∈ W, ∃ j < d, good x j)
    (piece : ∀ j < d, ∀ V : Finset Ω, V ⊆ W →
      (∀ x ∈ V, good x j) → partition V c w n ≤ Real.exp (E + cost j)) :
    partition W c w n ≤ Real.exp (E + Real.log (1 + ∑ j ∈ range d, Real.exp (cost j))) := by
  apply partition_le
  intro V hs sep
  let key := fun x => if hx : x ∈ V then Classical.choose (cover x (hs hx)) else 0
  have chosen (x : Ω) (hx : x ∈ V) : key x < d ∧ good x (key x) := by
    simp only [key, dite_eq_left hx]
    exact Classical.choose_spec (cover x (hs hx))
  have hk : ∀ x ∈ V, key x ∈ range d := fun x hx => mem_range.mpr (chosen x hx).1
  rw [← sum_fiberwise_of_maps_to hk]
  calc
    _ ≤ ∑ j ∈ range d, Real.exp (E + cost j) := by
      refine sum_le_sum fun j hj => ?_
      have hsub : V.filter (fun x => key x = j) ⊆ V := filter_subset _ _
      apply (le_partition Subset.rfl (sep.subset hsub) w).trans
      apply piece j (mem_range.mp hj) _ (hsub.trans hs)
      intro x hx
      obtain ⟨hv, rfl⟩ := mem_filter.mp hx
      exact (chosen x hv).2
    _ ≤ _ := by
      have h0 : 0 ≤ ∑ j ∈ range d, Real.exp (cost j) :=
        sum_nonneg fun _ _ => (Real.exp_pos _).le
      simp_rw [Real.exp_add]
      rw [← mul_sum, Real.exp_log (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Real.exp_pos _).le

/-- The uniform statement needed from the candidate pressure estimate. -/
def AllScales (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (W : Finset Ω) (J T : ℕ) [Fintype Α] (η : ℝ) (threshold : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → CandidatePressure x c w W J T (η / ↑(M*M : ℕ))
    (Real.log (1 + ↑(M*M : ℕ)) + alphabet Α) (threshold M)

/-- Uniform estimate at a fixed rate. Only finitely many of the available
candidate thresholds are used. In particular no dependence on the number
of observations or possible earlier histories is hidden in the constant. -/
theorem deterministic_bound (Α : Type*) [Fintype Α]
    (hη : 0 < η) (hη' : η ≤ 1) (C : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (threshold : ℕ → ℕ) :
    ∃ K : ℝ, ∀ {Ω : Type*} (W : Finset Ω) (x : Ω → ℕ → ℕ)
      (c : Ω → ℕ → Α) (w q : Ω → ℕ → ℝ) (T J N : ℕ),
      Paths W x w J T → J ≤ N →
      (∀ u ∈ W, GapBudget (LongWait.gap (x u)) J N C) →
      Reference W x c q J N η D → AllScales x c w W J T η threshold →
      partition W (LongWait.code x c) (rankWeight x w) J ≤ Real.exp (15 * η * N + K) := by
  obtain ⟨d, hd'⟩ := exists_nat_gt (max 0 (C / η))
  obtain ⟨hd0, hcd⟩ := max_lt_iff.mp hd'
  have hd : 0 < d := Nat.cast_pos.mp hd0
  have hC : C ≤ d * η := ((div_lt_iff₀ hη).mp hcd).le
  obtain ⟨r, hr, hready⟩ := pick_levels hη C D (feeAt Α threshold)
  let cost := fun j => overhead η D (feeAt Α threshold (r j)) (r (j+1))
  refine ⟨Real.log (1 + ∑ j ∈ range d, Real.exp (cost j)), ?_⟩
  intro Ω W x c w q T J N path hJ budget ref scales
  let good := fun u j => GoodBand (LongWait.gap (x u)) (r j) (r (j+1)) J N η
  have cover : ∀ u ∈ W, ∃ j < d, good u j := by
    intro u hu
    obtain ⟨e, he⟩ := budget u hu
    have hh : C * N ≤ d * (η * N) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
    exact exists_band hr.monotone hd (he.trans hh)
  apply partition_cover (cost := cost) cover
  intro j _ V hs band
  exact one_band (path.subset hs) (ref.subset hs) hη hη' hD hJ (hready j)
    ((scales _ (hready j).pos).subset hs) (fun u hu => budget u (hs hu)) band

end Erdos1110.Extraction

end ExtractionDeterministic
