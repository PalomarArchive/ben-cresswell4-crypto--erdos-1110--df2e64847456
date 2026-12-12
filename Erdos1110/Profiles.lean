module

public import Erdos1110.Coding
public import Erdos1110.Corrections
public import Erdos1110.LocalRate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section LocalProfileLine

/-!
A common affine coordinate on every conditioned family. Use the left
starting state shifted by a half. The right intercept can depend on the
entire past, while the speeds are fixed by the slot alone.
-/

open Finset Real

namespace Erdos1110.TwoStart

noncomputable section

namespace Tape

variable (v : Tape) {T t l : ℕ} {B : ℝ}

/-- Upper expansion beyond the lower bound already in Admissible. -/
def Expansion (T : ℕ) (B : ℝ) : Prop :=
  ∀ t l, t+l ≤ T →
    (cols (v.shift t) (v.run t l):ℝ) ≤ exp (B+l) * (v.Q:ℝ)^v.run t l

theorem mesh_speed (he : v.Expansion T B) (ht : t+l ≤ T)
    {s L : ℝ} {K : ℕ} (hs' : s ≤ exp B)
    (hK : exp (B+B) ≤ K) (hL : exp l ≤ L) :
    s * (cols (v.shift t) (v.run t l):ℝ) ≤ (K:ℝ)*L*(v.Q:ℝ)^v.run t l := by
  calc
    _ ≤ exp B * (exp (B+l) * (v.Q:ℝ)^v.run t l) :=
      mul_le_mul hs' (he t l ht) (Nat.cast_nonneg _) (exp_pos _).le
    _ = exp (B+B) * exp l * (v.Q:ℝ)^v.run t l := by
      rw [exp_add, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hK hL (exp_pos _).le (Nat.cast_nonneg _)) (by positivity)

theorem slice_start (p : v.Path T) (ht : t+l ≤ T) :
    (v.slice p t l ht).z 0 = p.z (v.cut t) := by
  change p.z (v.cut t + 0) = _
  rw [Nat.add_zero]

end Tape

namespace SlotModel

variable {Ω Α : Type*} [Zero Α] {W V : Finset Ω} {C : Ω → ℕ → Α}
  {T t l : ℕ} {B : ℝ} {slope : ℕ → ℝ} (m : SlotModel W C T B slope)

/-- Time for the local mesh after a common prefix of length t. -/
def timeAt (t : ℕ) (a : Ω) : ℝ := (m.left a).z (m.L.cut t) + 1/2

theorem timeAt_mem (ht : t ≤ T) (a : Ω) :
    0 ≤ m.timeAt t a ∧ m.timeAt t a < 1 := by
  obtain ⟨h₁,h₂⟩ := (m.left a).cent _ (m.L.mono ht)
  unfold timeAt
  constructor <;> linarith

theorem timeAt_mesh (ht : t ≤ T) {L : ℝ} {N : ℕ} (hL : 0 ≤ L) (hN : L ≤ N)
    (a : Ω) : 0 ≤ L*m.timeAt t a ∧ L*m.timeAt t a ≤ N :=
  ⟨mul_nonneg hL (m.timeAt_mem ht a).1,
    (mul_le_of_le_one_right hL (m.timeAt_mem ht a).2.le).trans hN⟩

theorem left_line (ht : t+l ≤ T) (a : Ω) :
    (m.L.slice (m.left a) t l ht).z 0 = 1 * m.timeAt t a + (-(1/2:ℝ)) := by
  rw [m.L.slice_start, timeAt]
  ring

/-- The same intercept works for every member of the prefix class,
including when distinct observations have the same time. -/
theorem right_line (ht : t+l ≤ T) (hV : V ⊆ W)
    (hp : ∀ a ∈ V, ∀ b ∈ V, ∀ j < t, C a j = C b j) :
    ∃ c : ℝ, ∀ a ∈ V,
      (m.R.slice (m.right a) t l ht).z 0 = slope t * m.timeAt t a + c := by
  rcases V.eq_empty_or_nonempty with he | ⟨b,hb⟩
  · exact ⟨0,by simp [he]⟩
  refine ⟨(m.right b).z (m.R.cut t) - slope t * m.timeAt t b, ?_⟩
  intro a ha
  have h := m.moved (hV ha) (hV hb) (show t ≤ T by omega) (hp a ha b hb)
  rw [m.R.slice_start, timeAt, timeAt]
  linarith only [h]

include m in
theorem speed_bounds (ht : t ≤ T) :
    exp (-B) ≤ 1 ∧ 1 ≤ exp B ∧ exp (-B) ≤ slope t ∧ slope t ≤ exp B := by
  obtain ⟨hl,hu⟩ := m.bounded t ht
  exact ⟨exp_le_one_iff.mpr (by linarith [m.hB]),
    one_le_exp_iff.mpr (by linarith [m.hB]),hl,by linarith⟩

include m in
/-- Slope of contracted readings at the end of a length l block. -/
theorem terminal_speed {u v : ℝ} (ht : t ≤ T)
    (hu : |u - (l:ℝ)| ≤ B) (hv : |v - (l:ℝ)| ≤ B) :
    exp (-(3*B)) ≤ slope t * exp v / exp u ∧
      slope t * exp v / exp u ≤ exp (3*B) := by
  obtain ⟨_,_,hs,hs'⟩ := m.speed_bounds ht
  obtain ⟨hu,hu'⟩ := abs_le.mp hu
  obtain ⟨hv,hv'⟩ := abs_le.mp hv
  rw [mul_div_assoc, ← exp_sub]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right hs' (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp]
    linarith

end SlotModel

end

end Erdos1110.TwoStart

end LocalProfileLine

section LocalProfile

/-!
Exact slope geometry on two finite reversed profiles. The index at the
second wing is the last prefix whose logarithmic drift is no larger
than that of the first prefix. The logarithmic difference has the
required rotation form and a uniformly bounded overshoot.
-/

open Finset Real Erdos1110.TwoStart

namespace Erdos1110.Local

noncomputable section

/-- Positive column heights and constant row width, in contracting order. -/
structure Rise (p q : ℕ) where
  h : ℕ → ℕ
  w : ℕ
  pos : ∀ j, 0 < h j

namespace Rise

variable {p q n N i j : ℕ} (L : Rise p q) (R : Rise q p)

def column (i : ℕ) : ℕ := p ^ L.h i
def row : ℕ := q ^ L.w

def total (j : ℕ) : ℕ := ∑ i ∈ range j, L.h i
def U (j : ℕ) : ℝ := L.total j * log p - (L.w:ℝ)*j*log q

@[simp] theorem total_zero : L.total 0 = 0 := by simp [total]

theorem total_succ (j : ℕ) : L.total (j+1) = L.total j + L.h j := sum_range_succ _ _

theorem strict : StrictMono L.total :=
  strictMono_nat_of_lt_succ fun i => by rw [total_succ]; exact Nat.lt_add_of_pos_right (L.pos i)

theorem total_upper {A : ℕ} (hA : ∀ i < n, L.h i ≤ A) : L.total n ≤ n*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hA i (by omega))) (hA _ (by omega))

theorem cols_eq (j : ℕ) : cols L.column j = p ^ L.total j := by
  induction j with
  | zero => simp [cols]
  | succ j ih => rw [cols, ih, total_succ, pow_add, Nat.mul_comm, column]

@[simp] theorem U_zero : L.U 0 = 0 := by simp [U]

theorem U_succ (j : ℕ) :
    L.U (j+1) = L.U j + (L.h j * log p - (L.w:ℝ)*log q) := by
  rw [U, U, total_succ, Nat.cast_add, Nat.cast_succ]
  ring

theorem exp_U (hp : 0 < p) (hq : 0 < q) (j : ℕ) :
    exp (L.U j) = (cols L.column j:ℝ) / (L.row:ℝ)^j := by
  rw [U, exp_sub, exp_nat_mul, exp_log (by positivity), cols_eq, Nat.cast_pow,
    row, Nat.cast_pow, mul_comm (L.w:ℝ), mul_assoc (j:ℝ), exp_nat_mul, exp_nat_mul,
    exp_log (by positivity)]

theorem U_step (hp : 0 < p) (hq : 0 < q) (j : ℕ) :
    L.U (j+1) = L.U j + log ((L.column j:ℝ) / L.row) := by
  rw [U_succ, column, row, Nat.cast_pow, Nat.cast_pow,
    log_div (by positivity) (by positivity), log_pow, log_pow]

theorem U_mono (h : ∀ i < n, L.U i ≤ L.U (i+1)) (hij : i ≤ j) (hj : j ≤ n) :
    L.U i ≤ L.U j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h _ hj)

theorem U_nonneg (h : ∀ i < n, L.U i ≤ L.U (i+1)) (hj : j ≤ n) : 0 ≤ L.U j :=
  L.U_zero.symm.trans_le (L.U_mono h (Nat.zero_le _) hj)

/-- Matching cut in the second wing, with a finite horizon N. -/
def cut (N j : ℕ) : ℕ :=
  Nat.findGreatest (fun i => R.U i ≤ L.U j) N

theorem cut_le (N j : ℕ) : L.cut R N j ≤ N := Nat.findGreatest_le _

theorem cut_valid (N : ℕ) (hj : 0 ≤ L.U j) : R.U (L.cut R N j) ≤ L.U j :=
  Nat.findGreatest_spec (P:=fun i => R.U i ≤ L.U j) (Nat.zero_le _)
    (R.U_zero.trans_le hj)

theorem cut_maximal (hj : L.cut R N j < i) (hi : i ≤ N) : L.U j < R.U i :=
  lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun a => R.U a ≤ L.U j) hj hi)

theorem cut_mono (N : ℕ) (h : L.U i ≤ L.U j) : L.cut R N i ≤ L.cut R N j :=
  Nat.findGreatest_mono_left (P:=fun a => R.U a ≤ L.U i)
    (Q:=fun a => R.U a ≤ L.U j) (fun _ ha => ha.trans h) _

theorem gap_bounds {C : ℝ} (hC : 0 ≤ C) (hj : 0 ≤ L.U j) (he : L.U j ≤ R.U N)
    (hstep : ∀ i < N, R.U (i+1) ≤ R.U i + C) :
    0 ≤ L.U j - R.U (L.cut R N j) ∧ L.U j - R.U (L.cut R N j) ≤ C := by
  refine ⟨sub_nonneg.mpr (L.cut_valid R N hj), ?_⟩
  rcases (L.cut_le R N j).eq_or_lt with h | h
  · rw [h]
    exact (sub_nonpos.mpr he).trans hC
  · have hm := L.cut_maximal R (Nat.lt_succ_self _) h
    linarith only [hm,hstep _ h]

theorem suffix_room {r : ℝ} (hj : 0 ≤ L.U j) (he : L.U j + r ≤ R.U N) :
    r ≤ R.U N - R.U (L.cut R N j) := by
  linarith only [he,L.cut_valid R N hj]

def b (N j : ℕ) : ℕ := L.total j + R.w * L.cut R N j
def d (N j : ℕ) : ℤ := (R.total (L.cut R N j) + L.w*j : ℕ)
def slope (s : ℝ) (N j : ℕ) : ℝ := s * exp (L.U j - R.U (L.cut R N j))
def bin (s : ℝ) (N r j : ℕ) : ℕ := ⌊r * L.slope R s N j⌋₊

theorem drift_rotation (hq : 1 < q) (N j : ℕ) :
    L.U j - R.U (L.cut R N j) =
      log q * ((L.b R N j:ℝ)*(log p/log q) - (L.d R N j:ℝ)) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hlog : log q ≠ 0 := (log_pos hq').ne'
  unfold U b d
  push_cast
  field_simp
  ring

theorem slope_rotation (hq : 1 < q) (s : ℝ) (N j : ℕ) :
    L.slope R s N j = s * exp
      (log q * ((L.b R N j:ℝ)*(log p/log q) - (L.d R N j:ℝ))) := by
  rw [slope, drift_rotation _ _ hq]

theorem b_strict (N : ℕ) (h : ∀ i < n, L.U i ≤ L.U (i+1)) (hij : i < j) (hj : j ≤ n) :
    L.b R N i < L.b R N j :=
  Nat.add_lt_add_of_lt_of_le (L.strict hij)
    (Nat.mul_le_mul_left _ (L.cut_mono R N (L.U_mono h hij.le hj)))

theorem b_injective (N : ℕ) (h : ∀ i < n, L.U i ≤ L.U (i+1)) :
    Set.InjOn (L.b R N) (range n) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((L.b_strict R N h hij (mem_range.mp hj).le).ne he).elim
  · exact hij
  · exact ((L.b_strict R N h hij (mem_range.mp hi).le).ne he.symm).elim

theorem b_upper (N : ℕ) (hj : j ≤ n) : L.b R N j ≤ L.total n + R.w*N :=
  Nat.add_le_add (L.strict.monotone hj) (Nat.mul_le_mul_left _ (L.cut_le R N j))

/-- Number of blocks of r consecutive exponents meeting the range. -/
def blocks (n N r : ℕ) := (L.total n + R.w*N) / r + 1

theorem b_block {r : ℕ} (hr : 0 < r) (N : ℕ) (hj : j ∈ range n) :
    L.b R N j < L.blocks R n N r * r := by
  apply (L.b_upper R N (mem_range.mp hj).le).trans_lt
  rw [← Nat.div_lt_iff_lt_mul hr, blocks]
  exact Nat.lt_succ_self _

theorem blocks_bound (n N r : ℕ) :
    L.blocks R n N r * r ≤ L.total n + R.w*N + r := by
  rw [blocks, Nat.succ_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl

theorem blocks_linear {A r H : ℕ} (hA : ∀ i < n, L.h i ≤ A)
    (hn : n ≤ H) (hN : N ≤ H) (hr : r ≤ H) :
    L.blocks R n N r * r ≤ (A + R.w + 1) * H := by
  refine (L.blocks_bound R n N r).trans ?_
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm A]
  exact Nat.add_le_add (Nat.add_le_add
    ((L.total_upper hA).trans (Nat.mul_le_mul_right _ hn))
      (Nat.mul_le_mul_left _ hN)) hr

theorem slope_bounds {C s : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hj : 0 ≤ L.U j) (he : L.U j ≤ R.U N)
    (hstep : ∀ i < N, R.U (i+1) ≤ R.U i + C) :
    s ≤ L.slope R s N j ∧ L.slope R s N j ≤ s * exp C := by
  obtain ⟨h₁,h₂⟩ := L.gap_bounds R hC hj he hstep
  exact ⟨le_mul_of_one_le_right hs (one_le_exp_iff.mpr h₁),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) hs⟩

theorem bin_upper {D s : ℝ} (r : ℕ) (h : L.slope R s N j ≤ D) :
    L.bin R s N r j ≤ ⌊(r:ℝ)*D⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem bin_error {s : ℝ} {r : ℕ} (hr : 0 < r) (hs : 0 ≤ s) (N j : ℕ) :
    |L.slope R s N j - (L.bin R s N r j:ℝ) / r| ≤ 1 / r := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₁ : (L.bin R s N r j:ℝ) ≤ (r:ℝ)*L.slope R s N j :=
    Nat.floor_le (mul_nonneg hr'.le (mul_nonneg hs (exp_pos _).le))
  have h₂ : (r:ℝ)*L.slope R s N j < (L.bin R s N r j:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h₃ : (L.bin R s N r j:ℝ) / r ≤ L.slope R s N j :=
    (div_le_iff₀ hr').mpr (by rw [mul_comm]; exact h₁)
  rw [abs_of_nonneg (sub_nonneg.mpr h₃), sub_le_iff_le_add, ← add_div, le_div_iff₀ hr']
  linarith

/-- A sum of bounded steps over a suffix. -/
theorem suffix_bounds {u v : ℝ} (hj : j ≤ n)
    (h : ∀ i < n, L.U i + u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + v) :
    ((n-j:ℕ):ℝ)*u ≤ L.U n - L.U j ∧ L.U n - L.U j ≤ ((n-j:ℕ):ℝ)*v := by
  induction n,hj using Nat.le_induction with
  | base => simp
  | succ n hj ih =>
    obtain ⟨hl,hr⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hu,hv⟩ := h n (Nat.lt_succ_self _)
    rw [Nat.succ_sub hj, Nat.cast_succ]
    constructor <;> linarith

/-- The last b steps are reserved for the suffix estimate. -/
def width (n b : ℕ) (k : ℝ) := exp (-L.U (n-b)) * exp (-k)

theorem width_bounds {u v k : ℝ} {b : ℕ} (hb : b ≤ n) (hk : 0 ≤ k)
    (hroom : k ≤ (b:ℝ)*u)
    (h : ∀ i < n, L.U i + u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + v) :
    exp (-L.U n) ≤ L.width n b k ∧
      L.width n b k ≤ exp ((b:ℝ)*v) * exp (-L.U n) := by
  have ht := L.suffix_bounds (Nat.sub_le n b) h
  rw [show n-(n-b)=b by omega] at ht
  obtain ⟨hl,hr⟩ := ht
  rw [width, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith

/-- Each earlier matched cut leaves enough drift in both original
profiles. No extension beyond either end is needed. -/
theorem suffixes {u v k D : ℝ} {b : ℕ} (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hroom : 3*k + D ≤ (b:ℝ)*u)
    (h : ∀ i < n, L.U i + u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + v)
    (he : L.U n ≤ R.U N + D) (hj : j ∈ range (n-b)) :
    3*k ≤ L.U n - L.U j ∧ 3*k ≤ R.U N - R.U (L.cut R N j) := by
  have hj' := mem_range.mp hj
  have h₁ := (L.suffix_bounds (j:=j) (by omega : j ≤ n) h).1
  have h₂ : b ≤ n-j := by omega
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hu
  refine ⟨by linarith, L.suffix_room R ?_ (by linarith)⟩
  exact L.U_nonneg (n:=n) (fun i hi =>
    (le_add_of_nonneg_right hu).trans (h i hi).1) (by omega)

end Rise

end

end Erdos1110.Local

/-!
Exact passage from the expanding slot order to a reversed list of
heights. Reversing a block preserves its total drift. Omitting the
last b steps keeps the smoothing width on the original mesh scale.
-/

open Real Finset Erdos1110.TwoStart

namespace Erdos1110.Local

noncomputable section

theorem cols_product (P : ℕ → ℕ) (n : ℕ) :
    cols P n = ∏ i ∈ range n, P i := by
  induction n with
  | zero => simp [cols]
  | succ n ih => rw [cols, prod_range_succ, ih, Nat.mul_comm]

theorem reverse_product (P : ℕ → ℕ) (n : ℕ) :
    (∏ i ∈ range n, P (n-(i+1))) = cols P n := by
  rw [cols_product, ← prod_range_reflect P n]
  apply prod_congr rfl
  intro i _
  congr 1
  omega

namespace Rise

variable {p q n N b t l T Q : ℕ} {P : ℕ → ℕ} {u v B k : ℝ}
  (L : Rise p q)

/-- Column data for the opposite reading order on one finite interval. -/
structure Reverses (L : Rise p q) (P : ℕ → ℕ) (Q n : ℕ) : Prop where
  row_eq : L.row = Q
  column_eq : ∀ i < n, L.column i = P (n-(i+1))

def reverse (p q w n : ℕ) (h : ℕ → ℕ) (hpos : ∀ i, 0 < h i) : Rise p q where
  h i := h (n-(i+1))
  w := w
  pos _ := hpos _

theorem reverse_realizes {w : ℕ} (h : ℕ → ℕ) (hpos : ∀ i, 0 < h i)
    (hp : ∀ i < n, P i = p ^ h i) (hq : Q = q^w) :
    (reverse p q w n h hpos).Reverses P Q n :=
  ⟨hq.symm,fun i hi => (hp (n-(i+1)) (by omega)).symm⟩

theorem Reverses.cols_eq {L : Rise p q} (h : L.Reverses P Q n) :
    cols L.column n = cols P n := by
  rw [cols_product, ← reverse_product P n]
  exact prod_congr rfl (fun i hi => h.column_eq i (mem_range.mp hi))

theorem Reverses.exp_eq {L : Rise p q} (h : L.Reverses P Q n)
    (hp : 0 < p) (hq : 0 < q) :
    exp (L.U n) = (cols P n:ℝ) / (Q:ℝ)^n := by
  rw [L.exp_U hp hq, h.cols_eq, h.row_eq]

/-- The lower and upper expansion estimates of the slot tape imply the
same additive drift error in the opposite reading order. -/
theorem Reverses.drift {L : Rise p q} {w : Tape}
    (h : L.Reverses (w.shift t) w.Q (w.run t l))
    (hp : 0 < p) (hq : 0 < q) (ht : t+l ≤ T)
    (ha : w.Admissible T B) (he : w.Expansion T B) :
    |L.U (w.run t l) - (l:ℝ)| ≤ B := by
  have hw := w.hq
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    have h' : exp (-L.U (w.run t l)) ≤ exp (B-l) := by
      rw [exp_neg,h.exp_eq hp hq,inv_div]
      exact ha.drift t l ht
    rw [exp_le_exp] at h'
    linarith only [h']
  · rw [sub_le_iff_le_add, ← exp_le_exp, h.exp_eq hp hq, div_le_iff₀ (by positivity)]
    exact he t l ht

/-- Bounds uniform in the physical block length l. -/
theorem width_mesh (hb : b ≤ n) (hk : 0 ≤ k) (hroom : k ≤ (b:ℝ)*u)
    (h : ∀ i < n, L.U i + u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + v)
    (hend : |L.U n - (l:ℝ)| ≤ B) :
    exp (-B) ≤ exp l * L.width n b k ∧
      exp l * L.width n b k ≤ exp (B+(b:ℝ)*v) := by
  obtain ⟨hl,hr⟩ := L.width_bounds hb hk hroom h
  obtain ⟨hx,hy⟩ := abs_le.mp hend
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left hr (exp_pos _).le) ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith

/-- Step bounds from two possible column heights. -/
theorem binary_steps {a e : ℕ} (hp : 1 < p)
    (h : ∀ i < n, L.h i = a ∨ L.h i = a+e) :
    ∀ i < n,
      L.U i + ((a:ℝ)*log p-L.w*log q) ≤ L.U (i+1) ∧
      L.U (i+1) ≤ L.U i + (((a+e:ℕ):ℝ)*log p-L.w*log q) := by
  intro i hi
  have hlow : a ≤ L.h i := by have := h i hi; omega
  have hhigh : L.h i ≤ a+e := by have := h i hi; omega
  have hlog := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.le)
  rw [L.U_succ]
  exact ⟨add_le_add le_rfl (sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlow) hlog) le_rfl),
    add_le_add le_rfl (sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhigh) hlog) le_rfl)⟩

end Rise

end

end Erdos1110.Local

namespace Erdos1110.GridAlphabet

open Local

variable {p q t n : ℕ} {s : Finset ℕ} {P : ℕ → ℕ} (G : GridAlphabet p q)

/-- Reversed heights inside a block of n consecutive physical columns
starting at offset t. After the block the first height is repeated. -/
noncomputable def scheduleRise (s : Finset ℕ) (t n : ℕ) : Rise p q where
  h i := G.height s (t + (n-(i+1)))
  w := G.w
  pos i := by
    apply lt_of_lt_of_le _ (G.small_height s (t + (n-(i+1))))
    by_contra! he
    have h := G.expands
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at h
    exact (not_le.mpr h) (Nat.pow_pos (Nat.zero_lt_of_lt G.hq))

theorem schedule_reverses (hs : ∀ i < n, P i = p ^ G.height s (t+i)) :
    (G.scheduleRise s t n).Reverses P (q^G.w) n :=
  ⟨rfl,fun i hi => (hs _ (show n-(i+1) < n by omega)).symm⟩

theorem schedule_binary (s : Finset ℕ) (t n i : ℕ) :
    (G.scheduleRise s t n).h i = G.h ∨ (G.scheduleRise s t n).h i = G.h+G.step := by
  simp only [scheduleRise,height]
  split <;> simp

end Erdos1110.GridAlphabet

end LocalProfile

section MaskUniform

/-!
# Conditioning on the numerator residue

An independent word of balanced normalised digits has uniform numerator
modulo the full denominator, even after fixing the fair bits. The joint
numerator for coprime denominators is likewise uniform.
-/

namespace Erdos1110.GridLaw

open Finset ZMod
noncomputable section

variable {α β : Type*} {P : GridLaw α} {X : α → ℕ} {R M N Q n : ℕ}

/-- DFT criterion for exactly uniform residue distribution. -/
def Flat (P : GridLaw α) (X : α → ℕ) (R : ℕ) [NeZero R] : Prop :=
  ∀ k : ZMod R, k ≠ 0 → dft (P.law R X) k = 0

/-- Probability on the fibre above a given residue. -/
def fibre (P : GridLaw α) (X : α → ℕ) (l : ZMod R) (d : α) : ℝ :=
  if (X d : ZMod R) = l then (R:ℝ) * P.wt d else 0

theorem fibre_nonneg (l : ZMod R) {d : α} (hd : d ∈ P.outcomes) :
    0 ≤ P.fibre X l d := by
  unfold fibre
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (P.nonneg _ hd)
  · exact le_rfl

theorem Flat.mass [NeZero R] (h : P.Flat X R) (l : ZMod R) :
    (∑ d ∈ P.outcomes, P.fibre X l d) = 1 := by
  have he : (R:ℂ) * P.law R X l = 1 := by
    have hu := congrFun (dft_dft (P.law R X)) (-l)
    simp only [neg_neg,smul_eq_mul] at hu
    rw [← hu, dft_apply, sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [dft_apply,P.law_mass]
    · intro k _ hk
      rw [h k hk,smul_zero]
  apply Complex.ofReal_injective
  have hh (d : α) : P.fibre X l d =
      R * (if (X d : ZMod R) = l then P.wt d else 0) := by simp [fibre,mul_ite]
  simp only [hh,← mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one]
  exact he

theorem Flat.pair [NeZero M] [NeZero N] {P' : GridLaw β} {Y : β → ℕ}
    (h : P.Flat X M) (h' : P'.Flat Y N) (hc : Nat.Coprime M N) :
    (P.prod P').Flat (fun x => N * X x.1 + M * Y x.2) (M*N) := by
  intro k hk
  rw [dft_prod, ← natCast_zmod_val k,
    dft_shrink _ _ (Nat.mul_comm M N), dft_shrink _ _ (C := M) (L := N) rfl]
  by_cases hl : (k.val : ZMod M) = 0
  · have hr : (k.val : ZMod N) ≠ 0 := by
      intro hr
      rw [Ne,← natCast_zmod_val k,natCast_eq_zero_iff] at hk
      rw [natCast_eq_zero_iff] at hl hr
      exact hk (hc.mul_dvd_of_dvd_of_dvd hl hr)
    rw [h' _ hr,mul_zero]
  · rw [h _ hl,zero_mul]

private theorem cutoff {u z : ZMod R} (hz : z ≠ 0) (hu : u^n * z = 0) :
    ∃ i < n, u^i * z ≠ 0 ∧ u^(i+1) * z = 0 := by
  induction n with
  | zero => simp [hz] at hu
  | succ n ih =>
    by_cases hh : u^n * z = 0
    · obtain ⟨i,hi,ha,hb⟩ := ih hh
      exact ⟨i,hi.trans (Nat.lt_succ_self n),ha,hb⟩
    · exact ⟨n,Nat.lt_succ_self n,hh,hu⟩

/-- Integer numerator in expanding order, with multiplier before step j
given by r j. -/
def numerator (r : ℕ → ℕ) (Q : ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, (Q ^ (n - (j.val+1)) * r j.val) * x j

theorem Flat.word [NeZero Q] {P : Fin n → GridLaw ℕ} {r : ℕ → ℕ}
    (h : ∀ i, (P i).Balanced 1 Q) (hu : ∀ j < n, Nat.Coprime (r j) Q) :
    (GridLaw.pi P).Flat (numerator r Q) (Q^n) := by
  intro k hk
  have he : (Q : ZMod (Q^n))^n * k = 0 := by
    rw [← Nat.cast_pow,natCast_self,zero_mul]
  obtain ⟨i,hi,ha,hb⟩ := cutoff hk he
  let j : Fin n := ⟨n - (i+1),by omega⟩
  let c (j : Fin n) := Q ^ (n - (j.val+1)) * r j.val
  have hc : (c j : ZMod (Q^n)) = (Q:ZMod (Q^n))^i * r j.val := by
    have hj : n - (j.val+1) = i := by unfold j; simp; omega
    rw [show c j = Q^i * r j.val by unfold c; rw [hj], Nat.cast_mul,Nat.cast_pow]
  have hr : IsUnit (r j.val : ZMod (Q^n)) :=
    (isUnit_iff_coprime _ _).mpr ((hu _ j.isLt).pow_right n)
  rw [show (@numerator n r Q) = (fun x => ∑ i, c i * id (x i)) from rfl,
    dft_pi P (fun i x => c i * id x) k]
  apply prod_eq_zero (mem_univ j)
  rw [dft_dilate (P j) id (c j) k, hc]

  let : NeZero (1*Q) := ⟨by simpa using NeZero.ne Q⟩
  apply (h j).dft_zero
  · rw [one_mul,mul_comm ((Q:ZMod (Q^n))^i),mul_assoc (r j.val : ZMod (Q^n)),
      mul_left_comm,← mul_assoc (Q:ZMod (Q^n)),← pow_succ',hb,mul_zero]
  · rw [Nat.cast_one,one_mul,mul_comm ((Q:ZMod (Q^n))^i),mul_assoc]
    exact fun hh => ha (hr.mul_left_cancel (hh.trans (mul_zero _).symm))

end
end Erdos1110.GridLaw

/-! Expand the fair-bit product into ordinary products of balanced
probability masks. Any bound uniform in the bit vector transfers to
the altered product without loss. -/

namespace Erdos1110.GridLaw.Switch
open Finset
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] {P : ι → GridLaw ℕ} {L : ι → ℕ}
    (F : ∀ i, Switch (P i) (L i))

theorem product_star_eq (x : ι → ℝ) :
    (∏ i, (F i).star (x i)) =
      ((2:ℝ)⁻¹)^Fintype.card ι *
        ∑ b : ι → Bool, (∏ i, ‖((F i).altered (b i)).mask (x i)‖)^2 := by
  classical
  let f (i : ι) (b : Bool) := ‖((F i).altered b).mask (x i)‖^2
  have he (i : ι) : (F i).star (x i) = (2:ℝ)⁻¹ * ∑ b, f i b := by
    rw [star,Fintype.sum_bool]
    unfold f
    ring
  simp only [he,prod_mul_distrib,prod_const,card_univ,← prod_pow]
  rw [Fintype.prod_sum f]

variable {κ : Type*} [Fintype κ] {P' : κ → GridLaw ℕ} {L' : κ → ℕ}
    (G : ∀ i, Switch (P' i) (L' i))

/-- Independent fair bits in the two wings. -/
def bits (ι κ : Type*) [Fintype ι] [Fintype κ] : GridLaw ((ι → Bool) × (κ → Bool)) := by
  classical
  exact (uniform univ univ_nonempty).prod (uniform univ univ_nonempty)

theorem star_pair_eq (x : ι → ℝ) (y : κ → ℝ) :
    (∏ i, (F i).star (x i)) * (∏ j, (G j).star (y j)) =
      ∑ b ∈ (bits ι κ).outcomes, (bits ι κ).wt b *
        ‖(∏ i, ((F i).altered (b.1 i)).mask (x i)) *
          (∏ j, ((G j).altered (b.2 j)).mask (y j))‖^2 := by
  classical
  rw [product_star_eq F,product_star_eq G]
  simp only [bits,GridLaw.prod,uniform,card_univ,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,← inv_pow,norm_mul,
    norm_prod,mul_pow,sum_product]
  rw [mul_mul_mul_comm,sum_mul]
  simp_rw [mul_sum]

end
end Erdos1110.GridLaw.Switch

end MaskUniform

section MaskReadings

/-! Exact expanding/contracting reversal and real masks of an
independent word, at arbitrary lifts of the root label. -/

namespace Erdos1110
open Finset ZMod
noncomputable section

namespace Mask

theorem phase_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    phase (∑ i ∈ s, x i) = ∏ i ∈ s, phase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

end Mask

namespace GridLaw
open Mask

variable {α β : Type*} {n m Q M N : ℕ}

theorem cols_coprime {P : ℕ → ℕ} (h : ∀ i < n, Nat.Coprime (P i) Q)
    (j : ℕ) (hj : j ≤ n) : Nat.Coprime (TwoStart.cols P j) Q := by
  induction j with
  | zero => simp [TwoStart.cols]
  | succ j ih =>
    rw [TwoStart.cols]
    exact (h j hj).mul_left (ih (by omega))

theorem numerator_rev (P : ℕ → ℕ) (Q : ℕ) (d : Fin n → ℕ) :
    numerator (TwoStart.cols P) Q d =
      wordValue Q (fun i => P (n-(i+1))) (fun i => rawWord d (n-(i+1))) n := by
  have hp (i : ℕ) : TwoStart.cols P i = ∏ j ∈ range i, P j := by
    induction i with
    | zero => simp [TwoStart.cols]
    | succ i ih => rw [TwoStart.cols,prod_range_succ,ih,mul_comm]
  rw [show (fun i => P (n-(i+1))) = (fun i => P (n-1-i)) by
    funext i; congr 1; omega]
  rw [wordValue_eq_sum,← sum_range_reflect _ n,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt

  rw [prod_Ico_reflect P _ (m := n) (n := n-1) (by omega),
    show n - 1 + 1 - n = 0 by omega,
    show n - 1 + 1 - (n - 1 - i.val + 1) = i.val by omega,
    Nat.Ico_zero_eq_range, show n - (n - 1 - i.val + 1) = i.val by omega,
    show n - 1 - i.val = n - (i.val + 1) by omega, rawWord,dite_eq_left hi,hp,mul_right_comm]

/-- The mask of a numerator at an unreduced root. -/
def score (P : GridLaw α) (X : α → ℕ) (M : ℕ) (z : ℝ) (b : ℕ) : ℂ :=
  ∑ d ∈ P.outcomes, (P.wt d : ℂ) * phase ((z+b)*X d/M)

theorem score_congr (P : GridLaw α) (X : α → ℕ) [NeZero M]
    (z : ℝ) {a b : ℕ} (h : (a : ZMod M) = b) :
    P.score X M z a = P.score X M z b := by
  have he (d : α) (k : ℕ) :
      phase ((z+k) * (X d : ℝ)/M) =
        phase (z * X d / M) * stdAddChar (-((X d : ZMod M) * (k : ZMod M))) := by
    rw [add_mul,add_div,mul_comm (k:ℝ),mul_div_assoc (X d : ℝ),phase_add,phase_zmod]
  refine sum_congr rfl fun d _ => ?_
  rw [he,he,h]

theorem score_word [NeZero Q] (P : Fin n → GridLaw ℕ) (r : ℕ → ℕ) (z : ℝ) (a : ℕ) :
    (GridLaw.pi P).score (numerator r Q) (Q^n) z a =
      ∏ i : Fin n, (P i).mask (((z+a)*(r i.val:ℝ)) / (Q:ℝ)^(i.val+1)) := by
  have he (d : Fin n → ℕ) :
      (z+a)*(numerator r Q d:ℝ)/((Q^n:ℕ):ℝ) =
        ∑ i : Fin n, (d i : ℝ) * (((z+a)*(r i.val:ℝ)) / (Q:ℝ)^(i.val+1)) := by
    simp only [numerator,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_sum,sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hi : (Q:ℝ)^n = (Q:ℝ)^(n-(i.val+1)) * (Q:ℝ)^(i.val+1) := by
      rw [← pow_add,Nat.sub_add_cancel i.isLt]
    have hQ := NeZero.pos Q
    rw [hi]
    field_simp
  simp only [score,mask,GridLaw.pi,prod_univ_sum,Complex.ofReal_prod,
    prod_mul_distrib,he,phase_sum]

/-- Projection in the variable of the sampling estimate. -/
def projection (M N : ℕ) (X : α → ℕ) (Y : β → ℕ) (a b : ℝ) (d : α × β) : ℝ :=
  a * X d.1 / M + b * Y d.2 / N

theorem score_pair [NeZero M] [NeZero N] (P : GridLaw α) (P' : GridLaw β)
    (X : α → ℕ) (Y : β → ℕ) (a b s u t : ℝ) (k : ℕ) :
    P.score X M (a+s*t) k * P'.score Y N (b+u*t) k =
      ∑ d ∈ (P.prod P').outcomes, ((P.prod P').wt d : ℂ) *
        phase (projection M N X Y a b d + projection M N X Y s u d * t +
          ((N*X d.1 + M*Y d.2 : ℕ):ℝ) * (k/((M*N : ℕ):ℝ))) := by
  simp only [score,GridLaw.prod,sum_product,Complex.ofReal_mul]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,← phase_add]
  congr 2
  unfold projection
  push_cast
  have hm := NeZero.pos M
  have hn := NeZero.pos N
  field_simp
  ring

end GridLaw
end
end Erdos1110

end MaskReadings

section LocalProfileReading

/-! Bounded readings on every physical block, including empty blocks. -/

open Finset Real Erdos1110.TwoStart

namespace Erdos1110.Local

variable {n m Q Q' : ℕ} {P P' : ℕ → ℕ}

/-- The geometric prefix estimate can be proved over the naturals. -/
theorem numerator_bound (d : Fin n → ℕ) {C : ℕ}
    (hd : ∀ i, d i + Q*C ≤ P i.val*C) :
    GridLaw.numerator (cols P) Q d + Q^n*C ≤ cols P n*C := by
  rw [GridLaw.numerator_rev, ← reverse_product P n]
  refine wordValue_bound ?_
  intro i hi
  have hj : n-(i+1) < n := by omega
  rw [rawWord,dite_eq_left hj]
  exact hd ⟨_,hj⟩

theorem reading_le (d : Fin n → ℕ) (hq : 0 < Q)
    (hp : ∀ i < n, 2*Q ≤ P i) (hd : ∀ i, d i ≤ P i.val) :
    (GridLaw.numerator (cols P) Q d:ℝ) / (cols P n:ℝ) ≤ 2 := by
  have hp' : ∀ i < n, 0 < P i := fun i hi =>
    (show 0 < 2*Q by omega).trans_le (hp i hi)
  have h : GridLaw.numerator (cols P) Q d ≤ 2 * cols P n := by
    rw [Nat.mul_comm 2]
    refine (Nat.le_add_right _ (Q^n*2)).trans (numerator_bound d ?_)
    intro i
    have := hp _ i.isLt
    have := hd i
    omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr (cols_pos hp'))]
  exact_mod_cast h

theorem projected_reading_le {s S : ℝ} (hs : 0 ≤ s) (hs' : s ≤ S)
    (d : Fin n → ℕ) (d' : Fin m → ℕ) (hq : 0 < Q) (hq' : 0 < Q')
    (hp : ∀ i < n, 2*Q ≤ P i) (hp' : ∀ i < m, 2*Q' ≤ P' i)
    (hd : ∀ i, d i ≤ P i.val) (hd' : ∀ i, d' i ≤ P' i.val) :
    |(GridLaw.numerator (cols P) Q d:ℝ) / (cols P n:ℝ) +
      s*((GridLaw.numerator (cols P') Q' d':ℝ) / (cols P' m:ℝ))| ≤ 2 + S*2 := by
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add (reading_le d hq hp hd)
    (mul_le_mul hs' (reading_le d' hq' hp' hd') (by positivity) (hs.trans hs'))

/-- On a reversed profile each numerator is the ordinary integer word
of the reversed digit list, with the same row modulus. -/
theorem Rise.Reverses.numerator {p q : ℕ} {L : Rise p q} (h : L.Reverses P Q n)
    (d : Fin n → ℕ) :
    GridLaw.numerator (cols P) Q d =
      wordValue L.row L.column (fun i => rawWord d (n-(i+1))) n := by
  rw [GridLaw.numerator_rev,h.row_eq]
  have he (r : ℕ) (hr : r ≤ n) :
      wordValue Q (fun i => P (n-(i+1))) (fun i => rawWord d (n-(i+1))) r =
        wordValue Q L.column (fun i => rawWord d (n-(i+1))) r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [wordValue_succ,wordValue_succ,ih (by omega),h.column_eq r hr]
  exact he n le_rfl

end Erdos1110.Local

end LocalProfileReading

section LocalDigitDefs

namespace Erdos1110.Local

/-- An infinite index is convenient for dropping arbitrary prefixes.
Only finitely many sites are ever used. -/
structure Digits (Q : ℕ) where
  P : ℕ → ℕ
  D : ℕ → GridLaw ℕ
  expands : ∀ i, Q < P i
  cop : ∀ i, Nat.Coprime (P i) Q
  balanced : ∀ i, (D i).Balanced 1 Q
  unique : ∀ i, Set.InjOn (fun x => x % P i) (D i).outcomes

end Erdos1110.Local

end LocalDigitDefs

section LocalDigits

/-! A label above a concatenation is a prefix label and a suffix
label. After the prefix is fixed its only effect on the latter is
translation by a known carry. -/
noncomputable section
open Finset ZMod
namespace Erdos1110.Local

variable {ι κ : Type*} {M N F : ℕ} [NeZero M] [NeZero N]

def joinLabel (F : ℕ) (a : ZMod M) (b : ZMod N) : ZMod (M*N) :=
  ((F*a.val + M*b.val : ℕ) : ZMod (M*N))

def residual (M F x : ℕ) (b : ZMod N) := b - ((F*(x/M) : ℕ) : ZMod N)

omit [NeZero M] [NeZero N] in
theorem residual_perm (M F x : ℕ) : Function.Bijective (residual (N:=N) M F x) :=
  (Equiv.subRight ((F*(x/M) : ℕ) : ZMod N)).bijective

/-- The split works at any composite modulus. -/
theorem joinLabel_iff (hc : Nat.Coprime F M) (a : ZMod M) (b : ZMod N) (x z : ℕ) :
    ((F*x + M*z : ℕ) : ZMod (M*N)) = joinLabel F a b ↔
      (x:ZMod M) = a ∧ (z:ZMod N) = residual M F x b := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have decomp : F*x + M*z = F*(x%M)+ M*(z + F*(x/M)) := by
    rw [mul_add M z, mul_left_comm M F, add_comm (M*z), ← add_assoc, ← mul_add F,
      Nat.mod_add_div]
  unfold joinLabel residual
  rw [natCast_eq_natCast_iff, eq_sub_iff_add_eq, ← Nat.cast_add]

  have xt : (x:ZMod M) = a ↔ x%M = a.val := by
    rw [← (ZMod.val_injective M).eq_iff, val_natCast]
  have zt : ((z + F*(x/M):ℕ):ZMod N) = b ↔ z + F*(x/M) ≡ b.val [MOD N] := by
    rw [← natCast_eq_natCast_iff, natCast_zmod_val]
  rw [xt,zt,decomp]
  constructor
  · intro h
    have h₀ := h.of_mul_right N
    simp only [Nat.ModEq,Nat.add_mul_mod_self_left] at h₀
    have hl : x%M ≡ a.val [MOD M] := Nat.ModEq.cancel_left_of_coprime hc.symm h₀
    have hl' : x%M = a.val := by
      simpa only [Nat.ModEq,Nat.mod_mod,Nat.mod_eq_of_lt a.val_lt] using hl
    rw [hl'] at h
    exact ⟨hl',Nat.ModEq.mul_left_cancel' hM.ne' (Nat.ModEq.add_left_cancel' _ h)⟩
  rintro ⟨hl,hr⟩
  rw [hl]
  exact (hr.mul_left' M).add_left _

theorem joinLabel_bij (hc : Nat.Coprime F M) :
    Function.Bijective (fun u : ZMod M × ZMod N => joinLabel F u.1 u.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by
    simp only [Fintype.card_prod,ZMod.card]⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he := (joinLabel_iff hc c d a.val b.val).mp h
  rw [natCast_zmod_val,natCast_zmod_val,residual,Nat.div_eq_of_lt a.val_lt,mul_zero,
    Nat.cast_zero,sub_zero] at he
  exact Prod.ext he.1 he.2

theorem fibre_join (P : GridLaw ι) (Q : GridLaw κ) (x : ι → ℕ) (z : κ → ℕ)
    (hc : Nat.Coprime F M) (a : ZMod M) (b : ZMod N) (p : ι × κ) :
    (P.prod Q).fibre (fun i => F*x i.1 + M*z i.2) (joinLabel F a b) p =
      P.fibre x a p.1 * Q.fibre z (residual M F (x p.1) b) p.2 := by
  simp only [GridLaw.fibre,GridLaw.prod,joinLabel_iff hc,Nat.cast_mul]
  split_ifs <;> first | tauto | ring

/-- For opposite wings the extra carry vanishes. -/
theorem fibre_crt (P : GridLaw ι) (Q : GridLaw κ) (x : ι → ℕ) (z : κ → ℕ)
    (hc : Nat.Coprime M N) (a : ZMod M) (b : ZMod N) (p : ι × κ) :
    (P.prod Q).fibre (fun i => N*x i.1 + M*z i.2) (joinLabel N a b) p =
      P.fibre x a p.1 * Q.fibre z b p.2 := by
  rw [fibre_join P Q x z hc.symm a b p]
  simp only [residual,Nat.cast_mul,natCast_self,zero_mul,sub_zero]

end Erdos1110.Local
end

/-! Real readings of independent digits conditioned on the numerator
residue. At every cut a word has a prefix and a fresh suffix whose
label is translated by the known carry. -/
noncomputable section
open Finset ZMod Erdos1110.Native
namespace Erdos1110.Local

namespace Digits

variable {Q n j k : ℕ} (A : Digits Q)

def drop (j : ℕ) : Digits Q where
  P := dropN j A.P
  D := dropN j A.D
  expands i := A.expands (j+i)
  cop i := A.cop (j+i)
  balanced i := A.balanced (j+i)
  unique i := A.unique (j+i)

def word (n : ℕ) : GridLaw (Fin n → ℕ) := GridLaw.pi (fun i => A.D i.val)

def value (d : Fin n → ℕ) : ℕ := wordValue Q A.P (rawWord d) n

def scale (n : ℕ) : ℝ := (Q:ℝ)^n / factorN A.P n

theorem factor_pos (n : ℕ) : 0 < factorN A.P n :=
  prod_pos fun i _ => Nat.zero_lt_of_lt (A.expands i)

theorem factor_split (j k : ℕ) :
    factorN A.P (j+k) = factorN A.P j * factorN (A.drop j).P k :=
  prod_range_add A.P j k

theorem value_split (d : Fin (j+k) → ℕ) :
    A.value d =
      factorN (A.drop j).P k * A.value (fun i : Fin j => d (Fin.castAdd k i)) +
      Q^j * (A.drop j).value (fun i : Fin k => d (Fin.natAdd j i)) := by
  unfold value
  rw [wordValue_drop]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) (wordValue_eq ?_))
    (congrArg (_ * ·) (wordValue_eq ?_))
  · intro i hi
    rw [rawWord,dite_eq_left (show i < j+k by omega),rawWord,dite_eq_left hi]
    rfl
  · intro i hi
    rw [dropN,rawWord,dite_eq_left (show j+i < j+k by omega),rawWord,dite_eq_left hi]
    rfl

theorem mem_word {d : Fin n → ℕ} :
    d ∈ (A.word n).outcomes ↔ ∀ i, d i ∈ (A.D i.val).outcomes :=
  Fintype.mem_piFinset

theorem word_split (d : Fin (j+k) → ℕ) :
    (A.word (j+k)).wt d =
      (A.word j).wt (fun i => d (Fin.castAdd k i)) *
      ((A.drop j).word k).wt (fun i => d (Fin.natAdd j i)) :=
  Fin.prod_univ_add _

theorem mem_split (d : Fin (j+k) → ℕ) :
    d ∈ (A.word (j+k)).outcomes ↔
      (fun i : Fin j => d (Fin.castAdd k i)) ∈ (A.word j).outcomes ∧
      (fun i : Fin k => d (Fin.natAdd j i)) ∈ ((A.drop j).word k).outcomes := by
  rw [mem_word,mem_word,mem_word]
  constructor
  · intro h
    exact ⟨fun i => h (Fin.castAdd k i), fun i => h (Fin.natAdd j i)⟩
  rintro ⟨hx,hy⟩ i
  exact Fin.addCases (fun i => hx i) (fun i => hy i) i

private theorem first_kill {x z : ZMod n} (hz : z ≠ 0) (h : x^k*z = 0) :
    ∃ i < k, x^i*z ≠ 0 ∧ x^(i+1)*z = 0 := by
  induction k with
  | zero => simp [hz] at h
  | succ k ih =>
    by_cases he : x^k*z = 0
    · obtain ⟨i,hi,a,b⟩ := ih he
      exact ⟨i,hi.trans (Nat.lt_succ_self _),a,b⟩
    exact ⟨k,Nat.lt_succ_self _,he,h⟩

variable [NeZero Q]

theorem flat (n : ℕ) : (A.word n).Flat A.value (Q^n) := by
  intro k hk
  have he : (Q : ZMod (Q^n))^n*k = 0 := by
    rw [← Nat.cast_pow,natCast_self,zero_mul]
  obtain ⟨i,hi,ha,hb⟩ := first_kill hk he
  let m : Fin n := ⟨i,hi⟩
  let R (j : Fin n) := ∏ l ∈ Ico (j.val+1) n, A.P l
  let c (j : Fin n) := Q^j.val * R j
  have hu : IsUnit (R m : ZMod (Q^n)) := (isUnit_iff_coprime _ _).mpr
    ((Nat.Coprime.prod_left fun l _ => A.cop l).pow_right n)
  have hh : A.value (n:=n) = (fun d => ∑ j, c j * id (d j)) := by
    funext d
    unfold value
    rw [wordValue_eq_sum,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp only [c,R,id_eq,rawWord,dite_eq_left j.isLt]
    ac_rfl
  rw [word,hh,GridLaw.dft_pi (fun j : Fin n => A.D j.val) (fun j x => c j * id x) k]
  apply prod_eq_zero (mem_univ m)
  rw [GridLaw.dft_dilate (A.D m.val) id (c m) k,
    show (c m:ZMod (Q^n)) = (Q:ZMod (Q^n))^i * R m by
      unfold c; rw [Nat.cast_mul,Nat.cast_pow]]
  let : NeZero (1*Q) := ⟨by simpa using NeZero.ne Q⟩
  apply (A.balanced m.val).dft_zero
  · rw [one_mul,mul_comm ((Q:ZMod (Q^n))^i),mul_assoc (R m:ZMod (Q^n)),
      mul_left_comm,← mul_assoc (Q:ZMod (Q^n)),← pow_succ',hb,mul_zero]
  · rw [Nat.cast_one,one_mul,mul_comm ((Q:ZMod (Q^n))^i),mul_assoc]
    exact fun h => ha (hu.mul_left_cancel (h.trans (mul_zero _).symm))

def read (n : ℕ) : Reading (ZMod (Q^n)) (Fin n → ℕ) where
  s := (A.word n).outcomes
  w := (A.word n).fibre A.value
  x d := (A.value d : ℝ) / factorN A.P n
  nonneg a _ hi := GridLaw.fibre_nonneg a hi
  mass := (A.flat n).mass

theorem read_val {d : Fin n → ℕ} :
    (A.read n).x d = (A.value d : ℝ) / factorN A.P n := rfl

theorem scale_pos (n : ℕ) : 0 < A.scale n := by
  have h₁ : 0 < Q := NeZero.pos Q
  have h₂ := A.factor_pos n
  unfold scale
  positivity

theorem reading_split (d : Fin (j+k) → ℕ) :
    (A.read (j+k)).x d =
      (A.read j).x (fun i => d (Fin.castAdd k i)) +
      A.scale j * ((A.drop j).read k).x (fun i => d (Fin.natAdd j i)) := by
  simp only [read_val,scale,A.factor_split j k,A.value_split d]
  push_cast
  have := A.factor_pos j
  have := (A.drop j).factor_pos k
  field_simp

end Digits
end Erdos1110.Local
end

/-! Exact disintegration at a word boundary. -/
noncomputable section
open Finset ZMod Erdos1110.Native
namespace Erdos1110.Local.Digits

variable {Q n j k : ℕ} [NeZero Q] (A : Digits Q)

def shift (j k : ℕ) (d : Fin j → ℕ) : ZMod (Q^k) ≃ ZMod (Q^k) :=
  Equiv.subRight ((factorN (A.drop j).P k * (A.value d / Q^j) : ℕ) : ZMod (Q^k))

omit [NeZero Q] in
theorem tail_coprime (j k : ℕ) : Nat.Coprime (factorN (A.drop j).P k) (Q^j) :=
  (factorN_coprime fun i _ => (A.drop j).cop i).pow_right j

def joined (j k : ℕ) : ZMod (Q^j) × ZMod (Q^k) ≃ ZMod (Q^(j+k)) :=
  (Equiv.ofBijective _ (joinLabel_bij (N:=Q^k) (A.tail_coprime j k))).trans
    (ringEquivCongr (pow_add Q j k).symm).toEquiv

theorem fibre_split (a : ZMod (Q^j)) (b : ZMod (Q^k)) (d : Fin (j+k) → ℕ) :
    (A.read (j+k)).w (A.joined j k (a,b)) d =
      (A.read j).w a (fun i => d (Fin.castAdd k i)) *
      ((A.drop j).read k).w (A.shift j k (fun i => d (Fin.castAdd k i)) b)
        (fun i => d (Fin.natAdd j i)) := by
  let e := ringEquivCongr (pow_add Q j k).symm
  let x : Fin j → ℕ := fun i => d (Fin.castAdd k i)
  let y : Fin k → ℕ := fun i => d (Fin.natAdd j i)
  let F := factorN (A.drop j).P k
  change (A.word (j+k)).fibre A.value (e (joinLabel F a b)) d =
    (A.word j).fibre A.value a x * ((A.drop j).word k).fibre (A.drop j).value
      (residual (Q^j) F (A.value x) b) y
  rw [← fibre_join (A.word j) ((A.drop j).word k) A.value (A.drop j).value
    (A.tail_coprime j k) a b (x,y)]
  unfold GridLaw.fibre
  rw [A.value_split d,← map_natCast e]
  simp only [e.injective.eq_iff,A.word_split d,pow_add Q j k]
  rfl

def cut (j k : ℕ) : Reading.Rename (A.read (j+k))
    ((A.read j).append ((A.drop j).read k) (A.shift j k) (A.scale j)) where
  labels := (A.joined j k).symm
  words := (Fin.appendEquiv j k).symm
  support d := by
    change d ∈ (A.word (j+k)).outcomes ↔
      (Fin.appendEquiv j k).symm d ∈ (A.word j).outcomes ×ˢ ((A.drop j).word k).outcomes
    rw [mem_product]
    exact A.mem_split d
  prob a d _ := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (A.joined j k).surjective a
    rw [Equiv.symm_apply_apply]
    exact A.fibre_split u v d
  read d _ := A.reading_split d

def cutEq (he : n = j+k) : Reading.Rename (A.read n)
    ((A.read j).append ((A.drop j).read k) (A.shift j k) (A.scale j)) := by
  subst n
  exact A.cut j k

def cutAt (hj : j ≤ n) : Reading.Rename (A.read n)
    ((A.read j).append ((A.drop j).read (n-j)) (A.shift j (n-j)) (A.scale j)) := by
  exact A.cutEq (Nat.add_sub_of_le hj).symm

variable {A} {B : Digits Q}

omit [NeZero Q] in
theorem value_congr (h : ∀ i < n, A.P i = B.P i) (d : Fin n → ℕ) :
    A.value d = B.value d := by
  rw [value,value,wordValue_eq_sum,wordValue_eq_sum]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·)
    (prod_congr rfl fun i hi => h i (mem_Ico.mp hi).2)

omit [NeZero Q] in
theorem word_congr (h : ∀ i < n, A.D i = B.D i) : A.word n = B.word n :=
  congrArg GridLaw.pi (show (fun i : Fin n => A.D i.val) = (fun i => B.D i.val) from
    funext fun i => h _ i.isLt)

def reindex (h : ∀ i < n, A.P i = B.P i) (g : ∀ i < n, A.D i = B.D i) :
    Reading.Rename (A.read n) (B.read n) where
  labels := Equiv.refl _
  words := Equiv.refl _
  support d := by simp only [read,word_congr g,Equiv.refl_apply]
  prob a d _ := by simp only [read,GridLaw.fibre,word_congr g,value_congr h,Equiv.refl_apply]
  read d _ := by
    have he : factorN A.P n = factorN B.P n :=
      prod_congr rfl fun i hi => h _ (mem_range.mp hi)
    simp only [read_val,he,value_congr h,Equiv.refl_apply]

end Erdos1110.Local.Digits
end

end LocalDigits

section LocalProfileDigits

/-!
Reading a physical word in the opposite order changes neither its
integer numerator nor its conditional weight at any fixed tape label.
-/

open Finset Real Erdos1110.TwoStart Erdos1110.Native

namespace Erdos1110.Local.Digits

noncomputable section

variable {Q n : ℕ} {P : ℕ → ℕ} {E : Fin n → GridLaw ℕ} {A : Digits Q}

/-- P and E are written in expanding order. -/
structure Reversal (A : Digits Q) (P : ℕ → ℕ) (E : Fin n → GridLaw ℕ) : Prop where
  column : ∀ i : Fin n, A.P i.val = P i.rev.val
  law : ∀ i : Fin n, A.D i.val = E i.rev

def reverseWord (n : ℕ) : Equiv.Perm (Fin n → ℕ) where
  toFun d i := d i.rev
  invFun d i := d i.rev
  left_inv d := funext fun i => congrArg d (Fin.rev_rev i)
  right_inv d := funext fun i => congrArg d (Fin.rev_rev i)

@[simp] theorem reverseWord_apply (d : Fin n → ℕ) (i : Fin n) :
    reverseWord n d i = d i.rev := rfl

namespace Reversal

variable (h : A.Reversal P E)

include h in
theorem factor : factorN A.P n = cols P n := by
  rw [← reverse_product P n]
  exact prod_congr rfl (fun i hi => h.column ⟨i,mem_range.mp hi⟩)

include h in
theorem value (d : Fin n → ℕ) :
    A.value (reverseWord n d) = GridLaw.numerator (cols P) Q d := by
  rw [GridLaw.numerator_rev, Digits.value,wordValue_eq_sum,wordValue_eq_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hj : n-(i+1) < n := by omega

  rw [rawWord,dite_eq_left hi',rawWord,dite_eq_left hj]
  exact congrArg (Q^i * d ⟨_,hj⟩ * ·)
    (prod_congr rfl fun j hj => h.column ⟨j,(mem_Ico.mp hj).2⟩)

include h in
theorem mem (d : Fin n → ℕ) :
    d ∈ (GridLaw.pi E).outcomes ↔ reverseWord n d ∈ (A.word n).outcomes := by
  rw [A.mem_word]
  constructor
  · intro hd i
    rw [h.law,reverseWord_apply]
    exact Fintype.mem_piFinset.mp hd i.rev
  intro hd
  apply Fintype.mem_piFinset.mpr
  intro i
  simpa only [h.law,reverseWord_apply,Fin.rev_rev] using hd i.rev

include h in
theorem wt (d : Fin n → ℕ) :
    (A.word n).wt (reverseWord n d) = (GridLaw.pi E).wt d := by
  change (∏ i : Fin n, (A.D i.val).wt (reverseWord n d i)) = ∏ i, (E i).wt (d i)
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by rw [h.law]; rfl

include h in
theorem fibre (a : ZMod (Q^n)) (d : Fin n → ℕ) :
    (A.word n).fibre A.value a (reverseWord n d) =
      (GridLaw.pi E).fibre (GridLaw.numerator (cols P) Q) a d := by
  unfold GridLaw.fibre
  rw [h.value,h.wt]

variable [NeZero Q]

/-- The reading directly in the expanding order. -/
def source (h : A.Reversal P E) : Reading (ZMod (Q^n)) (Fin n → ℕ) where
  s := (GridLaw.pi E).outcomes
  w := (GridLaw.pi E).fibre (GridLaw.numerator (cols P) Q)
  x d := (GridLaw.numerator (cols P) Q d : ℝ) / cols P n
  nonneg a _ hd := GridLaw.fibre_nonneg a hd
  mass a := by
    refine Eq.trans ?_ ((A.read n).mass a)
    exact sum_equiv (reverseWord n) h.mem (fun d _ => (h.fibre a d).symm)

def rename (h : A.Reversal P E) : Reading.Rename h.source (A.read n) where
  labels := Equiv.refl _
  words := reverseWord n
  support := h.mem
  prob a d _ := (h.fibre a d).symm
  read d _ := by
    rw [A.read_val,h.factor,h.value]
    rfl

end Reversal
end
end Erdos1110.Local.Digits

end LocalProfileDigits

section LocalProfileLabels

/-! Two binary labels per position suffice to reconstruct any local
profile. The number of positions is recovered from either list. -/

namespace Erdos1110.Local.Digits

structure Labels {Q : ℕ} (A : Digits Q) where
  height : ℕ → Bool
  bit : ℕ → Bool
  determine : ∀ i j, height i = height j → bit i = bit j →
    A.P i = A.P j ∧ A.D i = A.D j

def record (f : ℕ → Bool) (i n : ℕ) : List Bool :=
  List.ofFn (fun a : Fin n => f (i+a.val))

@[simp] theorem record_length (f : ℕ → Bool) (i n : ℕ) :
    (record f i n).length = n := by simp [record]

theorem record_eq {f : ℕ → Bool} {i j n m : ℕ} (h : record f i n = record f j m) :
    n = m ∧ ∀ a < n, f (i+a) = f (j+a) := by
  have he : n = m := by simpa using congrArg List.length h
  subst m
  refine ⟨rfl,fun a ha => ?_⟩
  have hs : (record f i n)[a]? = (record f j n)[a]? :=
    congrArg (fun l : List Bool => l[a]?) h
  rw [List.getElem?_eq_getElem (by simpa using ha),
    List.getElem?_eq_getElem (by simpa using ha)] at hs
  simpa [record] using hs

end Erdos1110.Local.Digits

end LocalProfileLabels

section LocalProfileWords

/-!
Counting possible stopped suffixes. Each deterministic binary height
profile is read only to its first crossing of the required drift.
-/

open Finset Real

namespace Erdos1110.Local

noncomputable section

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => insert [] (((words n).image (List.cons false)) ∪
    ((words n).image (List.cons true)))

theorem mem_words {n : ℕ} {w : List Bool} : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      cases x <;> simp [words,mem_image,ih]

theorem words_card (n : ℕ) : (words n).card + 1 ≤ 2^(n+1) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    let A := (words n).image (List.cons false)
    let B := (words n).image (List.cons true)
    have h : A.card ≤ (words n).card := card_image_le
    have h' : B.card ≤ (words n).card := card_image_le
    have h₁ := card_union_le A B
    have h₂ := card_insert_le ([] : List Bool) (A ∪ B)
    change (insert [] (A ∪ B)).card + 1 ≤ _
    rw [pow_succ]
    omega

def profiles (u v k : ℝ) : Finset (List Bool × List Bool) :=
  words ⌊3*k/u+1⌋₊ ×ˢ words ⌊3*k/v+1⌋₊

theorem mem_profiles {u v k : ℝ} {a b : List Bool}
    (ha : (a.length:ℝ) ≤ 3*k/u+1) (hb : (b.length:ℝ) ≤ 3*k/v+1) :
    (a,b) ∈ profiles u v k :=
  mem_product.mpr ⟨mem_words.mpr (Nat.le_floor ha),mem_words.mpr (Nat.le_floor hb)⟩

private theorem words_exp {u k : ℝ} (hu : 0 < u) (hk : 0 ≤ k) :
    ((words ⌊3*k/u+1⌋₊).card : ℝ) ≤ 4 * exp (3 * (log 2/u) * k) := by
  let n := ⌊3*k/u+1⌋₊
  have hn : (n:ℝ) ≤ 3*k/u + 1 := Nat.floor_le (by positivity)
  have hc : (words n).card ≤ 2^(n+1) := (Nat.le_succ _).trans (words_card n)
  calc
    _ ≤ (2:ℝ)^(n+1) := by exact_mod_cast hc
    _ = exp (((n+1:ℕ):ℝ)*log 2) := by rw [exp_nat_mul, exp_log (by norm_num)]
    _ ≤ exp ((3*k/u+2)*log 2) := by
      rw [exp_le_exp]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
      push_cast
      linarith
    _ = 4 * exp (3 * (log 2/u) * k) := by
      rw [show (3*k/u+2)*log 2 = log 2 + log 2 + (3 * (log 2/u) * k) by ring,
        exp_add, exp_add, exp_log (by norm_num)]
      ring

theorem profiles_card {u v k : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 0 ≤ k) :
    ((profiles u v k).card:ℝ) ≤ 16 * exp ((3*(log 2/u + log 2/v))*k) := by
  rw [profiles,card_product,Nat.cast_mul]
  refine (mul_le_mul (words_exp hu hk) (words_exp hv hk) (Nat.cast_nonneg _)
    (by positivity)).trans_eq ?_
  rw [show 3*(log 2/u + log 2/v)*k = 3*(log 2/u)*k + 3*(log 2/v)*k by ring, exp_add]
  ring

def doubledProfiles (u v k : ℝ) :
    Finset ((List Bool × List Bool) × (List Bool × List Bool)) :=
  profiles u v k ×ˢ profiles u v k

theorem doubledProfiles_card {u v k : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 0 ≤ k) :
    ((doubledProfiles u v k).card:ℝ) ≤ 256 * exp ((6*(log 2/u + log 2/v))*k) := by
  rw [doubledProfiles,card_product,Nat.cast_mul]
  have hh := profiles_card hu hv hk
  refine (mul_le_mul hh hh (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [show 6*(log 2/u + log 2/v)*k =
      3*(log 2/u + log 2/v)*k + 3*(log 2/u + log 2/v)*k by ring, exp_add]
  ring

variable {U : ℕ → ℝ} {u k r : ℝ} {n : ℕ}

/-- Stop on reaching the given drift or at the end of a finite profile. -/
theorem exists_stop (U : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    ∃ j ≤ n, (r ≤ U j ∨ j = n) ∧ ∀ i < j, U i < r := by
  classical
  have ex : ∃ j : ℕ, j ≤ n ∧ (r ≤ U j ∨ j = n) := ⟨n,le_rfl,Or.inr rfl⟩
  obtain ⟨hj,hs⟩ := Nat.find_spec ex
  exact ⟨_,hj,hs,fun i hi => lt_of_not_ge fun h =>
    Nat.find_min ex hi ⟨hi.le.trans hj,Or.inl h⟩⟩

theorem drift_lower (hz : 0 ≤ U 0) (h : ∀ i < n, U i + u ≤ U (i+1))
    {i : ℕ} (hi : i ≤ n) : (i:ℝ)*u ≤ U i := by
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add (ih (by omega)) le_rfl).trans (h i hi)

theorem stop_length (hu : 0 < u) (hk : 0 ≤ k)
    (hz : 0 ≤ U 0) (h : ∀ i < n, U i + u ≤ U (i+1))
    {j : ℕ} (hj : j ≤ n) (hpre : ∀ i < j, U i < 3*k) :
    (j:ℝ) ≤ 3*k/u+1 := by
  cases j with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ j =>
    rw [Nat.cast_succ]
    exact add_le_add ((le_div_iff₀ hu).mpr
      ((drift_lower hz h (Nat.le_of_succ_le hj)).trans
        (hpre j (Nat.lt_succ_self _)).le)) le_rfl

/-- A pair of height lists read to their first drift crossings is on
the finite list, even when the horizon is cut short before a crossing. -/
theorem stops_mem_profiles {V : ℕ → ℝ} {n' : ℕ} {v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hk : 0 ≤ k)
    (hz : 0 ≤ U 0) (h : ∀ i < n, U i + u ≤ U (i+1))
    (hz' : 0 ≤ V 0) (h' : ∀ i < n', V i + v ≤ V (i+1))
    {a b : List Bool} (ha : a.length ≤ n) (hb : b.length ≤ n')
    (hpre : ∀ i < a.length, U i < 3*k) (hpre' : ∀ i < b.length, V i < 3*k) :
    (a,b) ∈ profiles u v k :=
  mem_profiles (stop_length hu hk hz h ha hpre) (stop_length hv hk hz' h' hb hpre')

end

end Erdos1110.Local

end LocalProfileWords

section LocalInterval

/-! Conditional small-ball estimates follow from distinct integral
prefix numerators. A small extra modulus separates all the prefixes
that can fall in one interval. -/
noncomputable section
open Finset Real ZMod Erdos1110.Native
namespace Erdos1110.Local.Digits

variable {Q n K T : ℕ} (A : Digits Q)

theorem value_injective :
    Set.InjOn A.value ((A.word n).outcomes : Set (Fin n → ℕ)) := by
  intro x hx y hy he
  have aux (i : ℕ) (hi : i < n) :
      rawWord x i ≡ rawWord y i [MOD A.P i] → rawWord x i = rawWord y i := by
    rw [rawWord,dite_eq_left hi,rawWord,dite_eq_left hi]
    exact fun h => A.unique i ((A.mem_word.mp hx) ⟨i,hi⟩)
      ((A.mem_word.mp hy) ⟨i,hi⟩) h
  have h := wordValue_peel (fun i _ => Nat.zero_lt_of_lt (A.expands i))
    (fun i _ => A.cop i) aux (congrArg (· % factorN A.P n) he)
  funext i
  simpa only [rawWord,dite_eq_left i.isLt] using h i.val i.isLt

private theorem fold_eq {x y M : ℕ} (h₀ : x%M=y%M) (h₁ : x/M%K=y/M%K) :
    x ≡ y [MOD M*K] := by
  have h : x/M ≡ y/M [MOD K] := h₁
  have he := (h.mul_left' M).add_left (x%M)
  rw [Nat.mod_add_div,h₀,Nat.mod_add_div] at he
  exact he

variable [NeZero Q]

theorem reading_bound {d : Fin n → ℕ} (hd : d ∈ (A.read n).s)
    (ht : ∀ i, ∀ x ∈ (A.D i).outcomes, x ≤ T) :
    |(A.read n).x d| ≤ T := by
  have h₀ : 0 < (factorN A.P n : ℝ) := Nat.cast_pos.mpr (A.factor_pos n)
  have h : A.value d + Q^n*T ≤ factorN A.P n*T := by
    apply wordValue_bound
    intro i hi
    have hex := Nat.mul_le_mul_right T (A.expands i)
    rw [Nat.succ_mul] at hex
    rw [rawWord,dite_eq_left hi]
    have hm := ht _ _ ((A.mem_word.mp hd) ⟨i,hi⟩)
    omega
  rw [read_val,abs_of_nonneg (by positivity),div_le_iff₀ h₀,mul_comm]
  exact_mod_cast (Nat.le_add_right _ _).trans h

theorem label_card (a : ZMod (Q^n)) (c r : ℝ) (hK : 0 < K)
    (hr : 2*r < K*A.scale n) :
    ((A.read n).s.filter (fun d => |(A.read n).x d-c| ≤ r ∧
      (A.value d:ZMod (Q^n)) = a)).card ≤ K := by
  refine (card_le_card_of_injOn (fun d => A.value d / Q^n % K)
    (t:=range K) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hK)) ?_).trans_eq (card_range _)
  intro x hx y hy he
  obtain ⟨sx,hx,ax⟩ := mem_filter.mp hx
  obtain ⟨sy,hy,ay⟩ := mem_filter.mp hy
  refine A.value_injective sx sy ?_
  have hm := (natCast_eq_natCast_iff _ _ _).mp (ax.trans ay.symm)
  apply (fold_eq hm he).eq_of_abs_lt
  have hd : |(A.read n).x y-(A.read n).x x| < K*A.scale n := by
    rw [show (A.read n).x y-(A.read n).x x =
      (A.read n).x y-c-((A.read n).x x-c) by ring]
    exact (abs_sub _ _).trans_lt ((add_le_add hy hx).trans_lt (by linarith))
  have hf : 0 < (factorN A.P n : ℝ) := Nat.cast_pos.mpr (A.factor_pos n)
  rw [read_val,read_val,← sub_div,abs_div,abs_of_pos hf,scale,← mul_div_assoc,
    div_lt_div_iff_of_pos_right hf,mul_comm (K:ℝ)] at hd
  exact_mod_cast hd

theorem label_concentration {r W : ℝ} (hK : 0 < K)
    (hr : 2*r < K*A.scale n) (hW : 0 ≤ W)
    (hwt : ∀ d ∈ (A.word n).outcomes, (((Q^n):ℕ):ℝ)*(A.word n).wt d ≤ W) :
    ∀ a, concentration ((A.read n).conditional a) (A.read n).x r (K*W) := by
  intro a c
  let t := (A.read n).s.filter (fun d => |(A.read n).x d-c| ≤ r ∧
    (A.value d:ZMod (Q^n)) = a)
  calc
    _ = ∑ d ∈ t, (((Q^n):ℕ):ℝ)*(A.word n).wt d := by
      unfold t
      rw [Finset.sum_filter]
      simp only [Reading.conditional,read,GridLaw.fibre]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : |(A.value d : ℝ) / factorN A.P n - c| ≤ r <;> simp [hd]
    _ ≤ ∑ _d ∈ t, W := sum_le_sum fun d hd => hwt d (mem_filter.mp hd).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.label_card a c r hK hr)) hW

omit [NeZero Q] in
theorem word_cap {d u t : ℝ} (hd : 0 ≤ d)
    (hw : ∀ i, ∀ z ∈ (A.D i).outcomes, (Q:ℝ)*(A.D i).wt z ≤ exp (-d*u))
    (ht : t ≤ n*u) (x : Fin n → ℕ) (hx : x ∈ (A.word n).outcomes) :
    (((Q^n):ℕ):ℝ)*(A.word n).wt x ≤ exp (-d*t) := by
  calc
    _ = ∏ i : Fin n, (Q:ℝ)*(A.D i.val).wt (x i) := by
      simp only [word,GridLaw.pi,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        Nat.cast_pow]
    _ ≤ ∏ _i : Fin n, exp (-d*u) := by
      have he := A.mem_word.mp hx
      exact prod_le_prod₀
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) ((A.D _).nonneg _ (he i)))
        (fun i _ => hw _ _ (he i))
    _ ≤ _ := by
      rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,exp_le_exp]
      nlinarith

theorem coarse_concentration {d t r : ℝ} (hd : 0 ≤ d)
    (ht : t ≤ 0) (hK : 0 < K) (a : ZMod (Q^n)) :
    concentration ((A.read n).conditional a) (A.read n).x r (K*exp (-d*t)) := by
  intro c
  let X := (A.read n).conditional a
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  calc
    _ ≤ ∑ i ∈ X.outcomes, X.wt i := by
      refine sum_le_sum fun i hi => ?_
      split
      · exact le_rfl
      exact X.nonneg i hi
    _ = 1 := X.mass
    _ ≤ _ := one_le_mul_of_one_le_of_one_le hK' (one_le_exp_iff.mpr (by nlinarith))

end Erdos1110.Local.Digits
end

/-! A fixed conditional dimension gives a uniform bound for every
interval from the final scale up. The proof stops at the first
prefix crossing the requested drift. -/
noncomputable section
open Finset Real Erdos1110.Native
namespace Erdos1110.Local.Digits

variable {Q n K T : ℕ} (A : Digits Q)

def drift (n : ℕ) : ℝ := ∑ i ∈ range n, log ((A.P i:ℝ) / Q)

@[simp] theorem drift_zero : A.drift 0 = 0 := by simp [drift]

theorem drift_next (i : ℕ) : A.drift (i+1) = A.drift i + log ((A.P i:ℝ) / Q) :=
  sum_range_succ _ _

theorem drift_add (i j : ℕ) : A.drift (i+j) = A.drift i + (A.drop i).drift j :=
  sum_range_add _ _ _

theorem drift_tail {i : ℕ} (hi : i ≤ n) :
    (A.drop i).drift (n-i) = A.drift n - A.drift i := by
  rw [eq_sub_iff_add_eq',← A.drift_add,Nat.add_sub_of_le hi]

variable [NeZero Q]

theorem exp_drift (n : ℕ) : exp (-(A.drift n)) = A.scale n := by
  induction n with
  | zero => simp [scale,factorN]
  | succ n ih =>
    have hQ : 0 < Q := NeZero.pos Q
    have hP := A.expands n
    have hp : 0 < A.P n := by omega
    rw [drift_next,neg_add,exp_add,ih,exp_neg,exp_log (by positivity)]
    unfold scale factorN
    rw [prod_range_succ,Nat.cast_mul,pow_succ,inv_div]
    ring

/-- These hypotheses are uniform over both heights and bits. -/
structure Bounds (T : ℕ) (l u d : ℝ) : Prop where
  lower : ∀ i, l ≤ log ((A.P i:ℝ)/Q)
  upper : ∀ i, log ((A.P i:ℝ)/Q) ≤ u
  digits : ∀ i, ∀ z ∈ (A.D i).outcomes, z ≤ T
  price : ∀ i, ∀ z ∈ (A.D i).outcomes, (Q:ℝ)*(A.D i).wt z ≤ exp (-d*u)

variable {A} {l u d t r : ℝ}

omit [NeZero Q] in
theorem Bounds.drop (h : A.Bounds T l u d) (i : ℕ) : (A.drop i).Bounds T l u d where
  lower j := h.lower (i+j)
  upper j := h.upper (i+j)
  digits j := h.digits (i+j)
  price j := h.price (i+j)

omit [NeZero Q] in
theorem Bounds.steps (h : A.Bounds T l u d) (i : ℕ) :
    A.drift i+l ≤ A.drift (i+1) ∧ A.drift (i+1) ≤ A.drift i+u := by
  rw [drift_next]
  exact ⟨add_le_add le_rfl (h.lower i),add_le_add le_rfl (h.upper i)⟩

omit [NeZero Q] in
theorem Bounds.drift_cap (h : A.Bounds T l u d) (i : ℕ) :
    A.drift i ≤ i*u := by
  unfold drift
  refine (sum_le_sum fun j _ => h.upper j).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]

omit [NeZero Q] in
theorem Bounds.stop (h : A.Bounds T l u d) (ht : 0 < t) (hend : t ≤ A.drift n) :
    ∃ j ≤ n, t ≤ A.drift j ∧ A.drift j ≤ t+u ∧ ∀ i < j, A.drift i < t := by
  obtain ⟨j,hj,hc,hpre⟩ := exists_stop A.drift t n
  have hreach : t ≤ A.drift j := hc.elim id fun he => he.symm ▸ hend
  refine ⟨j,hj,hreach,?_,hpre⟩
  cases j with
  | zero => rw [drift_zero] at hreach; linarith
  | succ j => exact (h.steps j).2.trans (add_le_add (hpre j (Nat.lt_succ_self _)).le le_rfl)

def ballCost (T : ℕ) (u r : ℝ) : ℕ := ⌈2*(r*exp u+T)⌉₊ + 1

theorem Bounds.interval (h : A.Bounds T l u d) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hend : t ≤ A.drift n) :
    ∀ a, concentration ((A.read n).conditional a) (A.read n).x
      (r*exp (-t)) (ballCost T u r * exp (-d*t)) := by
  have hK : 0 < ballCost T u r := Nat.succ_pos _
  rcases le_or_gt t 0 with ht|ht
  · exact A.coarse_concentration hd ht hK
  obtain ⟨j,hj,hj₀,hj₁,_⟩ := h.stop ht hend
  have hfit : 2*(r*exp (-t)+A.scale j*T) < ballCost T u r*A.scale j := by
    have hE : exp (-t) ≤ exp u * A.scale j := by
      rw [← A.exp_drift,← exp_add,exp_le_exp]
      linarith
    have hc : 2*(r*exp u+T) < ballCost T u r := by
      rw [ballCost,Nat.cast_succ]
      exact lt_add_of_le_of_pos (Nat.le_ceil _) one_pos
    linarith [mul_lt_mul_of_pos_right hc (A.scale_pos j),mul_le_mul_of_nonneg_left hE hr]
  refine (A.cutAt hj).concentration ?_
  exact Reading.append_concentration _ _ _ (A.scale_pos j).le
    (fun _ hi => (A.drop j).reading_bound hi (h.drop j).digits)
    (A.label_concentration hK hfit (exp_pos _).le
      (A.word_cap hd h.price (hj₀.trans (h.drift_cap j))))

theorem Bounds.difference (h : A.Bounds T l u d) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hend : t ≤ A.drift n) :
    concentration (A.read n).pairs (A.read n).diff (r*exp (-t))
      (ballCost T u r * exp (-d*t)) :=
  (A.read n).diff_concentration (h.interval hd hr hend)

def octave (d : ℝ) := exp (d*log 2)/2

theorem octave_pos (d : ℝ) : 0 < octave d := by unfold octave; positivity

theorem octave_lt (hd : d < 1) : octave d < 1 := by
  rw [octave,div_lt_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
  have ht := mul_lt_mul_of_pos_right hd (log_pos (by norm_num : (1:ℝ)<2))
  exact (exp_lt_exp.mpr ht).trans_eq (by rw [one_mul,exp_log (by norm_num)])

theorem Bounds.dyadic (h : A.Bounds T l u d) (hd : 0 ≤ d) (hend : t ≤ A.drift n)
    (a : ℕ) :
    concentration (A.read n).pairs (A.read n).diff (2^(a+1)*exp (-t))
      (ballCost T u 2 * exp (-d*t) * (2*octave d)^a) := by
  have hk : t-a*log 2 ≤ A.drift n :=
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))).trans hend
  have hs := h.difference hd (by norm_num : (0:ℝ) ≤ 2) hk
  rw [show -(t-a*log 2) = a*log 2 + (-t) by ring,exp_add,exp_nat_mul,
    exp_log (by norm_num),show -d*(t-a*log 2) = -d*t+a*(d*log 2) by ring,
    exp_add (-d*t),exp_nat_mul] at hs
  rw [octave, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),pow_succ',mul_assoc,mul_assoc]
  exact hs

end Erdos1110.Local.Digits
end

/-! One stopped profile test and its full grid average. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Digits

variable {Q R n m T U : ℕ} [NeZero Q] [NeZero R] (A : Digits Q) (B : Digits R)
variable {l u d v w e k D Pmax : ℝ}

def mesh (k : ℝ) : ℝ := exp (-k) / A.P 0

omit [NeZero Q] in
theorem mesh_pos (k : ℝ) : 0 < A.mesh k :=
  div_pos (exp_pos _) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (A.expands _)))

omit [NeZero Q] in
theorem mesh_eq (k : ℝ) : exp (-k) = A.P 0 * A.mesh k :=
  (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (A.expands _)).ne')).symm

def test (n m : ℕ) (k s : ℝ) :=
  ((A.read n).project (B.read m) s).energy (increment (A.mesh k) (A.P 0))

theorem test_nonneg (n m : ℕ) (k s : ℝ) : 0 ≤ A.test B n m k s :=
  Reading.increment_nonnegative _ (A.mesh_pos k) (Nat.zero_lt_of_lt (A.expands 0))

theorem test_congr {A' : Digits Q} {B' : Digits R} {n' m' : ℕ}
    (hn : n = n') (hm : m = m') (h₀ : A.P 0 = A'.P 0)
    (hP : ∀ i < n, A.P i = A'.P i) (hD : ∀ i < n, A.D i = A'.D i)
    (hQ : ∀ i < m, B.P i = B'.P i) (hE : ∀ i < m, B.D i = B'.D i)
    (k s : ℝ) : A.test B n m k s = A'.test B' n' m' k s := by
  subst n' m'
  unfold test
  rw [((reindex hP hD).project (reindex hQ hE) s).energy_eq]
  simp only [mesh,h₀]

def gridConstant (T U : ℕ) (u w e D Pmax : ℝ) :=
  gridCost (2*ballCost T u (1+D)*ballCost U w 2) (2*U) D (octave e) 1 Pmax

theorem gridConstant_nonnegative (T U : ℕ) (u w : ℝ) (he : e < 1)
    (hD : 0 ≤ D) (hP : 0 ≤ Pmax) : 0 ≤ gridConstant T U u w e D Pmax := by
  unfold gridConstant gridCost
  have := sub_pos.mpr (octave_lt he)
  positivity

theorem diff_bound (h : B.Bounds U v w e) {p} (hp : p ∈ (B.read m).pairs.outcomes) :
    |(B.read m).diff p| ≤ (2:ℝ)*U := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hp).2
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (B.reading_bound h₁ h.digits)
    (B.reading_bound h₂ h.digits))

theorem grid_average {q J : ℕ} (hX : A.Bounds T l u d) (hY : B.Bounds U v w e)
    (hd : 0 ≤ d) (hd' : d < 1) (he : 0 ≤ e) (he' : e < 1)
    (hk : 0 ≤ k) (hq : 0 < q) (hres : exp (4*k) ≤ q)
    (hcap : (A.P 0:ℝ) ≤ Pmax) (hJ : (J:ℝ)+1 ≤ D*q) (hD : 1 ≤ D)
    (hx : k ≤ A.drift n) (hy : k ≤ B.drift m) :
    (∑ j ∈ range (J+1), A.test B n m k ((j:ℝ)/q)) ≤
      q*(gridConstant T U u w e D Pmax * exp (-(d+e-1)*k)) := by
  have hd₀ : 0 < D := by linarith
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt ((2:ℝ)*U/exp (-k)) (show (1:ℝ)<2 by norm_num)

  have hb := concentration_grid (A.read n).pairs (B.read m).pairs
    (A.read n).diff (B.read m).diff hk (by linarith : d+e-1 ≤ 1)
    zero_lt_one hq (by simpa only [one_mul] using hres) (A.mesh_pos k)
    (Nat.zero_lt_of_lt (A.expands 0)) hcap (A.mesh_eq k) hJ hD
    (by positivity : 0 ≤ (2:ℝ)*U) (fun _ hp => B.diff_bound hY hp)
    ((div_lt_iff₀ (exp_pos _)).mp hM).le
    (Nat.cast_nonneg (ballCost T u (1+D))) (Nat.cast_nonneg (ballCost U w 2))
    (octave_pos e).le (octave_lt he') (hX.difference hd (by positivity) hx)
    (hY.dyadic he hy)
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun j _ => ?_
  rw [test,Reading.project_energy]
  refine sum_congr rfl fun p _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]

end Erdos1110.Local.Digits
end

/-! Two exact cuts give the relative step. Truncating each fresh
suffix to a shorter profile then costs only a Lipschitz error. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Digits

variable {Q R n m i j T U : ℕ} [NeZero Q] [NeZero R]
variable (A : Digits Q) (B : Digits R)
variable {l u d v w e k D S S' Pmax : ℝ}

def tailCost (T U : ℕ) (D : ℝ) := (T:ℝ)+D*U
def displacement (T U : ℕ) (D Pmax : ℝ) :=
  moveCost (2*((T:ℝ)+U+D*U)) 1 Pmax

theorem displacement_nonnegative (T U : ℕ) (hD : 0 ≤ D) (Pmax : ℝ) :
    0 ≤ displacement T U D Pmax := by
  unfold displacement moveCost
  positivity

theorem test_move {q : ℕ} (hA : A.Bounds T l u d) (hB : B.Bounds U v w e)
    (hi : i ≤ n) (hj : j ≤ m) (h₁ : 3*k ≤ A.drift i) (h₂ : 3*k ≤ B.drift j)
    (hk : 0 ≤ k) (hγ : d+e-1 ≤ 1) (hq : 0 < q) (hres : exp (4*k) ≤ q)
    (hcap : (A.P 0:ℝ) ≤ Pmax) (hD : 0 ≤ D) (hs : |S| ≤ D) (hs' : |S-S'| ≤ 1/q) :
    A.test B n m k S ≤ A.test B i j k S' +
      displacement T U D Pmax * exp (-(d+e-1)*k) := by

  let X := (A.read i).append ((A.drop i).read (n-i)) (A.shift i (n-i)) (A.scale i)
  let Y := (B.read j).append ((B.drop j).read (m-j)) (B.shift j (m-j)) (B.scale j)
  let X' := (A.read i).append ((A.drop i).read (n-i)) (A.shift i (n-i)) 0
  let Y' := (B.read j).append ((B.drop j).read (m-j)) (B.shift j (m-j)) 0
  let K := increment (A.mesh k) (A.P 0)
  have hfull : A.test B n m k S = (X.project Y S).energy K :=
    ((A.cutAt hi).project (B.cutAt hj) S).energy_eq K
  have hshort : (X'.project Y' S').energy K = A.test B i j k S' := by
    unfold X' Y'
    rw [(Reading.commute _ _ _ _ _ _ (B:=0) (C:=0) (S:=S') (S':=0) (by simp)).energy_eq,
      Reading.append_zero]
    rfl
  rw [hfull,← hshort]
  refine (X.project Y S).energy_move (X'.project Y' S').x hk hγ hq hres (A.mesh_pos k)
    (Nat.zero_lt_of_lt (A.expands _)) hcap (A.mesh_eq k)
    (by positivity : (0:ℝ) ≤ T+U+D*U) ?_
  intro p hp
  obtain ⟨hv,hw⟩ := mem_product.mp hp
  obtain ⟨_,hz⟩ := mem_product.mp hv
  obtain ⟨hy,hw⟩ := mem_product.mp hw
  have ht₁ : |A.scale i| ≤ exp (-(3*k)) := by
    rw [abs_of_pos (A.scale_pos _),← A.exp_drift,exp_le_exp]
    exact neg_le_neg h₁
  have ht₂ : |B.scale j| ≤ exp (-(3*k)) := by
    rw [abs_of_pos (B.scale_pos _),← B.exp_drift,exp_le_exp]
    exact neg_le_neg h₂

  simp only [X,Y,X',Y',Reading.project,Reading.append,zero_mul,add_zero]
  exact Reading.atom_close (Nat.cast_nonneg T) (Nat.cast_nonneg U) hD (exp_pos _).le
    (by positivity) ht₁ ht₂ hs hs' (B.reading_bound hy hB.digits)
    ((A.drop i).reading_bound hz (hA.drop i).digits)
    ((B.drop j).reading_bound hw (hB.drop j).digits)

theorem project_bound (hA : A.Bounds T l u d) (hB : B.Bounds U v w e)
    (hs : |S| ≤ D) (p) (hp : p ∈ ((A.read n).project (B.read m) S).s) :
    |((A.read n).project (B.read m) S).x p| ≤ tailCost T U D := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hD : 0 ≤ D := (abs_nonneg _).trans hs
  refine (abs_add_le _ _).trans (add_le_add (A.reading_bound hx hA.digits) ?_)
  rw [abs_mul]
  exact mul_le_mul hs (B.reading_bound hy hB.digits) (abs_nonneg _) hD

def stepCost (T U : ℕ) (D : ℝ) := 2*(8*tailCost T U D+3)

def energy (n m : ℕ) (S k : ℝ) (i : ℕ) :=
  ((A.read n).project (B.read m) S).energy (triangle (A.scale i * exp (-k)))

theorem energy_zero (n m : ℕ) (S k : ℝ) : A.energy B n m S k 0 ≤ exp k := by
  unfold energy
  exact (Reading.energy_cap _ (by have := A.scale_pos 0; positivity)).trans_eq
    (by rw [← A.exp_drift,drift_zero,neg_zero,exp_zero,one_mul,one_div,exp_neg,inv_inv])

omit [NeZero Q] in
theorem scale_step (i : ℕ) : A.scale (i+1) = Q*A.scale i/A.P i := by
  simp only [scale,Native.factorN,prod_range_succ,Nat.cast_mul,pow_succ]
  ring

theorem step (hA : A.Bounds T l u d) (hB : B.Bounds U v w e)
    (hi : i ≤ n) (hj : j ≤ m) (hk : 0 ≤ k)
    (hs : |S'| ≤ D) (hrel : A.scale i*S'=S*B.scale j) :
    A.energy B n m S k (i+1) ≤
      (1+stepCost T U D * (A.drop i).test (B.drop j) (n-i) (m-j) k S') *
        A.energy B n m S k i := by
  have hfit := (((A.cutAt hi).project (B.cutAt hj) S).trans
    (Reading.commute _ _ _ _ _ _ hrel))
  have hD := (abs_nonneg _).trans hs
  have he : (A.drop i).P 0 = A.P i := by simp [drop,Native.dropN]
  have hp : 0 < (A.drop i).P 0 := Nat.zero_lt_of_lt ((A.drop i).expands _)
  have h₁ : A.scale (i+1)*exp (-k) = Q*(A.scale i*(A.drop i).mesh k) := by
    rw [scale_step,mesh,he]
    ring
  have h₂ : A.scale i*exp (-k) = (A.drop i).P 0 * (A.scale i*(A.drop i).mesh k) := by
    rw [mul_left_comm ((A.drop i).P 0:ℝ),← (A.drop i).mesh_eq]
  unfold energy
  rw [hfit.energy_eq,hfit.energy_eq,h₁,h₂]
  refine Reading.append_step _ _ _ _ (A.scale_pos i) ((A.drop i).mesh_pos k) hp
    (NeZero.pos Q) (by unfold tailCost; positivity)
    ((A.drop i).project_bound (B.drop j) (hA.drop i) (hB.drop j) hs) ?_
  rw [← (A.drop i).mesh_eq, exp_le_one_iff]
  exact neg_nonpos.mpr hk

end Erdos1110.Local.Digits
end

end LocalInterval

section PriceAlphabet

/-!
# Priced grid alphabets

The price covers the tall column even if it is used at every step.
Doubling a digit mass is already charged in the denominator of K/2.
The last inequality leaves room for the joint profile count.
-/

open Real

namespace Erdos1110

namespace GridAlphabet

variable {p q K s : ℕ} {d : ℝ}

noncomputable def u (G : GridAlphabet p q) : ℝ :=
  G.h * log p - G.w * log q

lemma u_eq (G : GridAlphabet p q) :
    G.u = log ((p^G.h:ℕ):ℝ) - log ((q^G.w:ℕ):ℝ) := by
  simp only [u, Nat.cast_pow, Real.log_pow]

lemma u_div (G : GridAlphabet p q) :
    G.u = log (((p^G.h:ℕ):ℝ) / ((q^G.w:ℕ):ℝ)) := by
  have hp : 0 < ((p^G.h:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt G.hp)
  have hq : 0 < ((q^G.w:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  rw [u_eq, Real.log_div hp.ne' hq.ne']

lemma u_pos (G : GridAlphabet p q) : 0 < G.u := by
  rw [u_eq]
  exact sub_pos.mpr (Real.log_lt_log
    (by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt G.hq)) (by exact_mod_cast G.expands))

structure Priced (G : GridAlphabet p q) (K s : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  lt_one : d < 1
  count : 0 < K
  fast : 3*q^G.w ≤ p^G.h
  dvd : G.A ∣ q^s
  period : p^G.step ≡ 1 [MOD G.A]
  balanced : ∃ a ≤ G.A, Menu.Balanced G.A (q^G.w) K (p^G.h*a) G.D
  pair : Menu.ExactPair G.A (q^G.w) G.D
  price : d*(G.u + G.step*log p) ≤ log ((K:ℝ)/2)

variable {G : GridAlphabet p q}

/-- The same price works on every prescribed schedule. -/
lemma Priced.height (hg : G.Priced K s d) (t : Finset ℕ) (i : ℕ) :
    d * (G.height t i * log p - G.w * log q) ≤ log ((K:ℝ)/2) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hg.pos.le) hg.price
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast G.hp.le)
  have ht : (G.height t i : ℝ) ≤ (G.h:ℝ) + G.step := by exact_mod_cast G.large_height t i
  unfold u
  linarith [mul_le_mul_of_nonneg_right ht hl]

end GridAlphabet

def PricedAlphabets (p q r s : ℕ) : Prop :=
  ∃ (G : GridAlphabet p q) (H : GridAlphabet q p) (K L : ℕ) (d e : ℝ),
    G.Priced K s d ∧ H.Priced L r e ∧
      6*(log 2/G.u + log 2/H.u) < d+e-1

end Erdos1110

end PriceAlphabet

section MaskNormalize

/-!
# From physical to normalised masks

Normalising a menu changes each letter by the same shift and dilation.
The complex phase of the shift disappears from absolute values. The
altered squared masks agree even if the two switch pairs were chosen
independently, since the variance increment depends only on their spacing.
-/

namespace Erdos1110.GridLaw

open Finset Mask Menu
noncomputable section

variable {A a P Q : ℕ} {D : Finset ℕ}

theorem uniform_normalize (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) (hD : D.Nonempty)
    (hE : (normalize A a P Q D).Nonempty) (x : ℝ) :
    (uniform (normalize A a P Q D) hE).mask (A * x) =
      (uniform D hD).mask x * phase (shift A a P Q * x) := by
  simp only [mask,uniform,normalize_card ha hP hQ hc]
  rw [Menu.normalize, sum_image (normDigit_injOn ha hP hQ hc), sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have hh : (normDigit A a P Q d : ℝ) * (A*x) =
      d * x + (shift A a P Q : ℝ) * x := by
    rw [← mul_assoc, mul_comm (normDigit A a P Q d : ℝ), ← Nat.cast_mul,
      normDigit_eq ha hP hQ (hc _ hd), Nat.cast_add, add_mul]
  rw [hh,phase_add,mul_assoc]

theorem norm_uniform_normalize (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) (hD : D.Nonempty)
    (hE : (normalize A a P Q D).Nonempty) (x : ℝ) :
    ‖(uniform (normalize A a P Q D) hE).mask (A * x)‖ =
      ‖(uniform D hD).mask x‖ := by
  rw [uniform_normalize ha hP hQ hc hD hE, norm_mul, norm_phase, mul_one]

theorem Switch.star_normalize (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) {hD : D.Nonempty}
    {hE : (normalize A a P Q D).Nonempty}
    (F : Switch (uniform D hD) (A*Q))
    (G : Switch (uniform (normalize A a P Q D) hE) Q) (x : ℝ) :
    G.star (A*x) = F.star x := by
  have h := G.variance (A*x)
  have hw : (uniform (normalize A a P Q D) hE).wt G.d = (uniform D hD).wt F.d := by
    simp only [uniform,normalize_card ha hP hQ hc]
  have eq : (Q : ℝ) * (A * x) = ((A*Q : ℕ) : ℝ) * x := by rw [Nat.cast_mul]; ring
  rw [norm_uniform_normalize ha hP hQ hc hD hE,hw,eq] at h
  linarith only [h,F.variance x]

end
end Erdos1110.GridLaw

namespace Erdos1110.GridLaw
open scoped Real
noncomputable section

theorem mask_sq_lipschitz (P : GridLaw ℕ) {D : ℕ} (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (x y : ℝ) : |‖P.mask x‖^2 - ‖P.mask y‖^2| ≤ 4*π*D*|x-y| := by
  rw [sq_sub_sq, abs_mul]
  have hh : |‖P.mask x‖ + ‖P.mask y‖| ≤ 2 := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖P.mask x‖ + ‖P.mask y‖)]
    linarith only [P.mask_norm_le x,P.mask_norm_le y]
  refine (mul_le_mul hh ((abs_norm_sub_norm_le _ _).trans
    (P.mask_lipschitz hD x y)) (abs_nonneg _) (by norm_num)).trans_eq ?_
  ring

namespace Switch

variable {P : GridLaw ℕ} {Q : ℕ} (F : Switch P Q)

theorem star_period (x : ℝ) (k : ℤ) : F.star (x+k) = F.star x := by
  simp only [star,mask_period]

theorem star_lipschitz {D : ℕ} (hD : ∀ d ∈ P.outcomes, d ≤ D) (x y : ℝ) :
    |F.star x - F.star y| ≤ 4*π*D*|x-y| := by
  have aux (b : Bool) := abs_le.mp ((F.altered b).mask_sq_lipschitz
    (D := D) (by rw [F.altered_outcomes]; exact hD) x y)
  unfold star
  rw [abs_le]
  constructor <;> linarith only [aux true, aux false]

end Switch
end
end Erdos1110.GridLaw

end MaskNormalize

section MaskLabels

/-!
# One normalised alphabet for both heights

For Fourier estimates we may remove the common remainder of the
physical digits modulo A and divide by A. This changes a mask by one
unit phase, keeps the special pair one normalised period apart, and
allows the same nonnegative digits for every profile.
-/

namespace Erdos1110.GridAlphabet
open Finset
noncomputable section

variable {p q K c : ℕ} (G : GridAlphabet p q)

abbrev Flip :=
  GridLaw.Switch (GridLaw.uniform G.D G.nonempty) (G.A * q ^ G.w)

def labels := G.D.image (fun d => d / G.A)

theorem labels_nonempty : G.labels.Nonempty := G.nonempty.image _

private theorem letter_eq (h : Menu.Balanced G.A (q^G.w) K c G.D)
    {d : ℕ} (hd : d ∈ G.D) : G.A * (d / G.A) + c % G.A = d := by
  have hx : d % G.A = c % G.A := h.1 d hd
  rw [← hx,add_comm,Nat.mod_add_div]

theorem div_injOn : Set.InjOn (fun d => d / G.A) (G.D : Set ℕ) := by
  obtain ⟨K,c,h⟩ := G.balanced
  intro x hx y hy he
  change x / G.A = y / G.A at he
  exact (G.letter_eq h hx).symm.trans ((congrArg (fun a => G.A*a + c % G.A) he).trans
    (G.letter_eq h hy))

theorem labels_card : G.labels.card = G.D.card :=
  card_image_of_injOn G.div_injOn

theorem labels_small {d : ℕ} (hd : d ∈ G.labels) : d < p ^ G.h := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  exact (Nat.div_le_self x G.A).trans_lt (G.small x hx)

theorem labels_balanced (h : Menu.Balanced G.A (q^G.w) K c G.D) :
    Menu.Balanced 1 (q^G.w) K 0 G.labels := by
  refine ⟨fun _ _ => Nat.modEq_one,?_⟩
  intro z _
  let y := G.A*z + c % G.A
  have hy : y ≡ c [MOD G.A] := by
    calc
      _ ≡ 0 + c % G.A [MOD G.A] := (dvd_mul_right G.A z).modEq_zero_nat.add_right _
      _ ≡ c [MOD G.A] := by simp [Nat.ModEq]
  have he (d : ℕ) (hd : d ∈ G.D) :
      d / G.A ≡ z [MOD q^G.w] ↔ d ≡ y [MOD G.A * q^G.w] := by
    constructor
    · intro hh
      have h' := (hh.mul_left' G.A).add_right (c % G.A)
      rw [G.letter_eq h hd] at h'
      exact h'
    · intro hh
      apply Nat.ModEq.mul_left_cancel' G.posA.ne'
      apply Nat.ModEq.add_right_cancel' (c % G.A)
      rw [G.letter_eq h hd]
      exact hh
  rw [one_mul, labels, filter_image, filter_congr he, card_image_of_injOn, h.2 y hy]
  exact G.div_injOn.mono (filter_subset _ _)

def normal := GridLaw.uniform G.labels G.labels_nonempty

theorem normal_balanced : G.normal.Balanced 1 (q^G.w) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt G.hq).ne'⟩
  obtain ⟨K,c,h⟩ := G.balanced
  exact GridLaw.balanced_of_menu G.labels_nonempty (G.labels_balanced h)

def labelFlip (F : G.Flip) : GridLaw.Switch G.normal (q ^ G.w) where
  d := F.d / G.A
  left := mem_image_of_mem _ F.left
  right := mem_image.mpr ⟨F.d + G.A * q^G.w,F.right,Nat.add_mul_div_left _ _ G.posA⟩
  eq := rfl

def flipAs (F : G.Flip) {Q : ℕ} (h : Q = q^G.w) : GridLaw.Switch G.normal Q :=
  h.symm ▸ G.labelFlip F

@[simp] theorem star_flipAs (F : G.Flip) {Q : ℕ} (h : Q = q^G.w) (x : ℝ) :
    (G.flipAs F h).star x = (G.labelFlip F).star x := by
  subst Q
  rfl

theorem label_mask (h : Menu.Balanced G.A (q^G.w) K c G.D) (x : ℝ) :
    (GridLaw.uniform G.D G.nonempty).mask x =
      G.normal.mask (G.A*x) * Mask.phase ((c % G.A:ℕ) * x) := by
  simp only [GridLaw.mask,normal,GridLaw.uniform,G.labels_card]
  rw [labels,sum_image G.div_injOn,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have he : (d : ℝ) * x =
      ((d / G.A : ℕ):ℝ)*(G.A*x) + ((c % G.A : ℕ):ℝ)*x := by
    have hh := congrArg (fun n : ℕ => (n:ℝ)*x) (G.letter_eq h hd)
    simp only [Nat.cast_add,Nat.cast_mul] at hh
    rw [← hh]
    ring
  rw [he,Mask.phase_add,mul_assoc]

theorem normal_norm (x : ℝ) :
    ‖(GridLaw.uniform G.D G.nonempty).mask x‖ = ‖G.normal.mask (G.A*x)‖ := by
  obtain ⟨K,c,h⟩ := G.balanced
  rw [G.label_mask h,norm_mul,Mask.norm_phase,mul_one]

theorem normal_star (F : G.Flip) (x : ℝ) :
    F.star x = (G.labelFlip F).star (G.A*x) := by
  have h := F.variance x
  have hw : (GridLaw.uniform G.D G.nonempty).wt F.d = G.normal.wt (G.labelFlip F).d := by
    simp only [normal,GridLaw.uniform,G.labels_card]
  have he : ((G.A*q^G.w:ℕ):ℝ)*x = ((q^G.w:ℕ):ℝ)*(G.A*x) := by
    rw [Nat.cast_mul]
    ring
  rw [G.normal_norm,hw,he] at h
  linarith only [h,(G.labelFlip F).variance (G.A*x)]

theorem normal_digit_bound (d : ℕ) (hd : d ∈ G.normal.outcomes) : d ≤ p^G.h :=
  (G.labels_small hd).le

theorem normal_cap (F : G.Flip) (b : Bool) {d : ℕ}
    (hd : d ∈ ((G.labelFlip F).altered b).outcomes) :
    ((G.labelFlip F).altered b).wt d ≤ 2 * (G.D.card : ℝ)⁻¹ := by
  rw [GridLaw.Switch.altered_outcomes] at hd
  refine (G.labelFlip F).altered_cap (fun x _ => ?_) b d hd
  simp only [normal,GridLaw.uniform,G.labels_card,le_refl]

end
end Erdos1110.GridAlphabet

end MaskLabels

section PriceLabels

/-! A fixed bit changes the probabilities without changing the list
of possible labels. Both heights have the same upper mass bound. -/

open Real

namespace Erdos1110.GridAlphabet
noncomputable section

variable {p q K s : ℕ} {d : ℝ}

def uMax (G : GridAlphabet p q) : ℝ := G.u + G.step * log p

abbrev bitLaw (G : GridAlphabet p q) (F : G.Flip) (b : Bool) : GridLaw ℕ :=
  (G.labelFlip F).altered b

theorem bit_labels (G : GridAlphabet p q) (F : G.Flip) (b : Bool) :
    (G.bitLaw F b).outcomes = G.labels :=
  (G.labelFlip F).altered_outcomes b

theorem bit_balanced (G : GridAlphabet p q) (F : G.Flip) (b : Bool) :
    (G.bitLaw F b).Balanced 1 (q^G.w) :=
  (G.labelFlip F).altered_balanced_one G.normal_balanced b

theorem bit_small (G : GridAlphabet p q) (F : G.Flip) (b : Bool) (x : ℕ)
    (hx : x ∈ (G.bitLaw F b).outcomes) : x ≤ p^G.h := by
  rw [bit_labels] at hx
  exact (G.labels_small hx).le

theorem bit_inj (G : GridAlphabet p q) (F : G.Flip) (b : Bool) {h : ℕ}
    (hh : G.h ≤ h) : Set.InjOn (fun z => z % p^h) ((G.bitLaw F b).outcomes : Set ℕ) := by
  rw [bit_labels]
  intro x hx y hy he
  have hle := Nat.pow_le_pow_right (Nat.zero_lt_of_lt G.hp) hh
  exact Nat.ModEq.eq_of_lt_of_lt he ((G.labels_small hx).trans_le hle)
    ((G.labels_small hy).trans_le hle)

namespace Priced
variable {G : GridAlphabet p q}

theorem flip (hg : G.Priced K s d) : Nonempty G.Flip :=
  GridLaw.switch_of_menu G.nonempty hg.pair

theorem card (hg : G.Priced K s d) : G.D.card = q^G.w*K := by
  obtain ⟨_,_,h⟩ := hg.balanced
  exact h.card G.posA (Nat.pow_pos (Nat.zero_lt_of_lt G.hq))

theorem bit_weight (hg : G.Priced K s d) (F : G.Flip) (b : Bool) (x : ℕ)
    (hx : x ∈ (G.bitLaw F b).outcomes) :
    ((q^G.w:ℕ):ℝ) * (G.bitLaw F b).wt x ≤ exp (-d*G.uMax) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hg.count
  have hq : 0 < ((q^G.w:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  have h := Real.exp_le_exp.mpr (neg_le_neg hg.price)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h
  calc
    _ ≤ ((q^G.w:ℕ):ℝ) * (2 * (G.D.card:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (G.normal_cap F b hx) hq.le
    _ = ((K:ℝ)/2)⁻¹ := by
      rw [hg.card, Nat.cast_mul]
      field_simp
    _ ≤ _ := by rw [neg_mul]; exact h

end Priced

end
end Erdos1110.GridAlphabet

end PriceLabels

section PriceDigits

/-! The concrete laws for a fixed schedule and any fixed binary choices.
One list of labels works at every admissible height. -/

open Real

namespace Erdos1110.GridAlphabet
noncomputable section

variable {p q K s : ℕ} {d : ℝ}

theorem short_pos (G : GridAlphabet p q) : 0 < G.h := by
  by_contra! he
  have h := G.expands
  rw [Nat.eq_zero_of_le_zero he, pow_zero] at h
  exact (not_le.mpr h) (Nat.pow_pos (Nat.zero_lt_of_lt G.hq))

theorem uMax_pos (G : GridAlphabet p q) : 0 < G.uMax :=
  add_pos_of_pos_of_nonneg G.u_pos
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast G.hp.le)))

theorem log_bounds (G : GridAlphabet p q) {h : ℕ} (h₀ : G.h ≤ h) (h₁ : h ≤ G.h + G.step) :
    G.u ≤ log (((p^h:ℕ):ℝ) / ((q^G.w:ℕ):ℝ)) ∧
      log (((p^h:ℕ):ℝ) / ((q^G.w:ℕ):ℝ)) ≤ G.uMax := by
  have hp : 0 < ((p^h:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt G.hp)
  have hq : 0 < ((q^G.w:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt G.hq)
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast G.hp.le)
  have hlo : (G.h:ℝ) ≤ h := by exact_mod_cast h₀
  have hhi : (h:ℝ) ≤ (G.h:ℝ)+G.step := by exact_mod_cast h₁
  rw [Real.log_div hp.ne' hq.ne']
  simp only [Nat.cast_pow, Real.log_pow, uMax, u]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hlo hl]
  · linarith [mul_le_mul_of_nonneg_right hhi hl]

section
variable (G : GridAlphabet p q) (hc : Nat.Coprime p q) (F : G.Flip)
  (H : ℕ → ℕ) (hh : ∀ i, G.h ≤ H i) (bits : ℕ → Bool)

def bitDigits : Local.Digits (q^G.w) where
  P i := p^(H i)
  D i := G.bitLaw F (bits i)
  expands i := G.expands.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt G.hp) (hh i))
  cop i := hc.pow (H i) G.w
  balanced i := G.bit_balanced F (bits i)
  unique i := G.bit_inj F (bits i) (hh i)

@[simp] theorem bitDigits_P (i : ℕ) :
    (G.bitDigits hc F H hh bits).P i = p^(H i) := rfl

@[simp] theorem bitDigits_D (i : ℕ) :
    (G.bitDigits hc F H hh bits).D i = G.bitLaw F (bits i) := rfl

theorem bitDigits_small (i z : ℕ) (hz : z ∈ ((G.bitDigits hc F H hh bits).D i).outcomes) :
    z ≤ p^G.h :=
  G.bit_small F (bits i) z hz

end

namespace Priced
variable {G : GridAlphabet p q} (hg : G.Priced K s d) (hc : Nat.Coprime p q)
  (F : G.Flip) (H : ℕ → ℕ) (hh : ∀ i, G.h ≤ H i) (bits : ℕ → Bool)

include hg in
theorem bitDigits_weight (i z : ℕ)
    (hz : z ∈ ((G.bitDigits hc F H hh bits).D i).outcomes) :
    ((q^G.w:ℕ):ℝ) * ((G.bitDigits hc F H hh bits).D i).wt z ≤ exp (-d*G.uMax) :=
  hg.bit_weight F (bits i) z hz

include hg in
theorem bitDigits_fast (i : ℕ) :
    3*q^G.w ≤ (G.bitDigits hc F H hh bits).P i :=
  hg.fast.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt G.hp) (hh i))

end Priced

end
end Erdos1110.GridAlphabet

end PriceDigits

section LocalProfileConcrete

/-! The multiplicative scale of a digit law is the exponential of its
negative scheduling drift on every prefix where the columns agree. -/

open Real

namespace Erdos1110.Local.Digits

variable {p q Q n : ℕ} (A : Digits Q) (L : Rise p q)

theorem drift_U (hp : 0 < p) (hq : 0 < q) (hr : L.row = Q)
    (hc : ∀ i < n, A.P i = L.column i) : A.drift n = L.U n := by
  induction n with
  | zero => rw [drift_zero,Rise.U_zero]
  | succ n ih =>
    rw [drift_next,L.U_step hp hq,hr,hc n (Nat.lt_succ_self _),ih (fun i hi => hc i (by omega))]

theorem scale_U [NeZero Q] (hp : 0 < p) (hq : 0 < q) (hr : L.row = Q)
    (hc : ∀ i < n, A.P i = L.column i) : A.scale n = exp (-L.U n) := by
  rw [← A.exp_drift,A.drift_U L hp hq hr hc]

theorem Bounds.steps_U {T : ℕ} {l u d : ℝ} {A : Digits Q} {L : Rise p q}
    (h : A.Bounds T l u d) (hp : 0 < p) (hq : 0 < q) (hr : L.row = Q)
    (hc : ∀ i < n, A.P i = L.column i) :
    ∀ i < n, L.U i + l ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + u := by
  intro i hi
  rw [L.U_step hp hq,hr,← hc i hi]
  exact ⟨add_le_add le_rfl (h.lower i),add_le_add le_rfl (h.upper i)⟩

end Erdos1110.Local.Digits

/-!
Inside a physical block, the heights and bits are both read backwards.
The reversed digit law has the same price and expansion bounds at every
position. All choices after the end of the block are immaterial.
-/

open Real Finset

namespace Erdos1110.GridAlphabet

noncomputable section

open Local

variable {p q n t K r : ℕ} {d : ℝ} (G : GridAlphabet p q)
  (hc : Nat.Coprime p q) (F : G.Flip) {s : Finset ℕ} {P : ℕ → ℕ}

def scheduleBit (bits : Fin n → Bool) (i : ℕ) : Bool :=
  if hi : i < n then bits (Fin.rev ⟨i,hi⟩) else false

@[simp] theorem scheduleBit_fin (bits : Fin n → Bool) (i : Fin n) :
    scheduleBit bits i.val = bits i.rev := by
  rw [scheduleBit,dite_eq_left i.isLt]

section Binary

variable (L : Rise p q) (hbin : ∀ i, L.h i = G.h ∨ L.h i = G.h+G.step)

include hbin in
theorem rise_heights (i : ℕ) : G.h ≤ L.h i ∧ L.h i ≤ G.h+G.step := by
  have := hbin i
  omega

def riseDigits (bits : Fin n → Bool) : Digits (q^G.w) :=
  G.bitDigits hc F L.h (fun i => (G.rise_heights L hbin i).1) (scheduleBit bits)

@[simp] theorem rise_column (bits : Fin n → Bool) (i : ℕ) :
    (G.riseDigits hc F L hbin bits).P i = L.column i := rfl

def rise_labels (bits : Fin n → Bool) : (G.riseDigits hc F L hbin bits).Labels where
  height i := decide (L.h i = G.h)
  bit := scheduleBit bits
  determine i j hh hb := by
    have he : L.h i = L.h j := by
      change decide (L.h i = G.h) = decide (L.h j = G.h) at hh
      by_cases hi : L.h i = G.h
      · have hj : L.h j = G.h := by simpa [hi] using hh.symm
        exact hi.trans hj.symm
      · have hj : L.h j ≠ G.h := by simpa [hi] using hh.symm
        exact ((hbin i).resolve_left hi).trans ((hbin j).resolve_left hj).symm
    exact ⟨congrArg (fun a => p^a) he,congrArg (G.bitLaw F) hb⟩

theorem rise_reversal (bits : Fin n → Bool) (h : L.Reverses P (q^G.w) n) :
    (G.riseDigits hc F L hbin bits).Reversal P (fun i => G.bitLaw F (bits i)) where
  column i := h.column_eq _ i.isLt
  law i := by rw [riseDigits,bitDigits_D,scheduleBit_fin]

theorem rise_drift (bits : Fin n → Bool) (hw : L.w = G.w) (j : ℕ) :
    (G.riseDigits hc F L hbin bits).drift j = L.U j :=
  Digits.drift_U _ _ (Nat.zero_lt_of_lt G.hp) (Nat.zero_lt_of_lt G.hq)
    (congrArg (fun i => q^i) hw) (fun _ _ => rfl)

include hbin in
theorem rise_steps (hw : L.w = G.w) (i : ℕ) :
    L.U i + G.u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + G.uMax := by
  obtain ⟨hl,hu⟩ := G.rise_heights L hbin i
  have h := G.log_bounds hl hu
  rw [L.U_step (Nat.zero_lt_of_lt G.hp) (Nat.zero_lt_of_lt G.hq),Rise.row,hw]
  exact ⟨add_le_add le_rfl h.1,add_le_add le_rfl h.2⟩

namespace Priced
variable {G} (hg : G.Priced K r d)

include hg in
theorem rise_bounds (bits : Fin n → Bool) :
    (G.riseDigits hc F L hbin bits).Bounds (p^G.h) G.u G.uMax d where
  lower i := (G.log_bounds (G.rise_heights L hbin i).1 (G.rise_heights L hbin i).2).1
  upper i := (G.log_bounds (G.rise_heights L hbin i).1 (G.rise_heights L hbin i).2).2
  digits i z hz := G.bit_small F (scheduleBit bits i) z hz
  price i z hz := hg.bit_weight F (scheduleBit bits i) z hz

include hg in
theorem rise_fast (bits : Fin n → Bool) (i : ℕ) :
    3*q^G.w ≤ (G.riseDigits hc F L hbin bits).P i :=
  hg.fast.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt G.hp)
    (G.rise_heights L hbin i).1)

end Priced
end Binary

abbrev scheduleDigits (s : Finset ℕ) (t : ℕ) (bits : Fin n → Bool) : Digits (q^G.w) :=
  G.riseDigits hc F (G.scheduleRise s t n) (G.schedule_binary s t n) bits

theorem schedule_reversal (bits : Fin n → Bool)
    (hs : ∀ i < n, P i = p ^ G.height s (t+i)) :
    (G.scheduleDigits hc F s t bits).Reversal P (fun i => G.bitLaw F (bits i)) :=
  G.rise_reversal hc F _ (G.schedule_binary s t n) bits (G.schedule_reverses hs)

theorem schedule_steps (s : Finset ℕ) (t n i : ℕ) :
    (G.scheduleRise s t n).U i + G.u ≤ (G.scheduleRise s t n).U (i+1) ∧
    (G.scheduleRise s t n).U (i+1) ≤ (G.scheduleRise s t n).U i + G.uMax :=
  G.rise_steps _ (G.schedule_binary s t n) rfl i

namespace Priced

variable {G} (hg : G.Priced K r d)

include hg in
theorem schedule_bounds (s : Finset ℕ) (t : ℕ) (bits : Fin n → Bool) :
    (G.scheduleDigits hc F s t bits).Bounds (p^G.h) G.u G.uMax d :=
  hg.rise_bounds hc F _ (G.schedule_binary s t n) bits

end Priced

end
end Erdos1110.GridAlphabet

end LocalProfileConcrete
