module

public import Erdos1110.Irrationality
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section TwoStartTrace

/-!
Centred lifts for a finite block. All thresholds at intermediate times lie
on a single lattice of mesh 1/(2 R_n), where R_n is the column product.
This observation allows simultaneous crossings and rational endpoints.
-/

namespace Erdos1110.TwoStart

def cols (P : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => P n * cols P n

/-- The aggregated correction. -/
def agg (P : ℕ → ℕ) (Q : ℕ) (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (P n : ℤ) * agg P Q b n + (Q : ℤ)^n * b n

structure Trace (P : ℕ → ℕ) (Q n : ℕ) where
  z : ℕ → ℝ
  b : ℕ → ℤ
  cent : ∀ j ≤ n, -1 ≤ 2*z j ∧ 2*z j < 1
  step : ∀ j < n, (P j : ℝ) * z j - (Q : ℝ) * z (j+1) = b j

variable {P : ℕ → ℕ} {Q n j : ℕ} {b b' : ℕ → ℤ}

theorem cols_pos (hp : ∀ i < n, 0 < P i) : 0 < cols P n := by
  induction n with
  | zero => simp [cols]
  | succ n ih =>
    exact Nat.mul_pos (hp n (by omega)) (ih (fun i hi => hp i (by omega)))

theorem cols_dvd (P : ℕ → ℕ) (hj : j ≤ n) : cols P j ∣ cols P n := by
  induction n, hj using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih => exact dvd_mul_of_dvd_right ih (P k)

theorem cols_concat (P : ℕ → ℕ) (i j : ℕ) :
    cols P (i+j) = cols (fun k => P (i+k)) j * cols P i := by
  induction j with
  | zero => simp [cols]
  | succ j ih =>
    rw [← Nat.add_assoc,cols,cols,ih,mul_assoc]

theorem agg_congr (he : ∀ i < n, b i = b' i) : agg P Q b n = agg P Q b' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [agg,agg,ih (fun i hi => he i (by omega)),he n (by omega)]

theorem Trace.expand (v : Trace P Q n) (hj : j ≤ n) :
    (cols P j : ℝ)*v.z 0 - (Q:ℝ)^j*v.z j = (agg P Q v.b j : ℝ) := by
  induction j with
  | zero => simp [cols,agg]
  | succ j ih =>
    rw [cols, agg, pow_succ]
    push_cast
    rw [← ih (by omega), ← v.step j hj]
    ring

theorem agg_dvd_step (hc : Nat.Coprime Q (P n))
    (h : (Q:ℤ)^(n+1) ∣ agg P Q b (n+1) - agg P Q b' (n+1)) :
    (Q:ℤ)^n ∣ agg P Q b n - agg P Q b' n := by
  have hd : (Q:ℤ)^n ∣ agg P Q b (n+1) - agg P Q b' (n+1) :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
  have hm : (Q:ℤ)^n ∣ (P n:ℤ) * (agg P Q b n - agg P Q b' n) := by
    convert dvd_sub hd (dvd_mul_right ((Q:ℤ)^n) (b n - b' n)) using 1
    simp only [agg]
    ring
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast, Int.natAbs_natCast] at hm
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact (hc.pow_left n).dvd_of_dvd_mul_left hm

theorem agg_dvd_prefix (hc : ∀ i < n, Nat.Coprime Q (P i))
    (h : (Q:ℤ)^n ∣ agg P Q b n - agg P Q b' n) (hj : j ≤ n) :
    (Q:ℤ)^j ∣ agg P Q b j - agg P Q b' j := by
  induction n, hj using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    exact ih (fun i hi => hc i (by omega)) (agg_dvd_step (hc k (by omega)) h)

noncomputable def Trace.cell (v : Trace P Q n) : ℤ := ⌊2 * (cols P n : ℝ) * v.z 0⌋

/-- One parity bit resolves all changes of representative in a short interval. -/
noncomputable def Trace.tag (v : Trace P Q n) : Fin 2 :=
  ⟨(v.cell % 2).toNat, by omega⟩

theorem Trace.cell_eq (v w : Trace P Q n) (htag : v.tag = w.tag)
    (hclose : |(cols P n:ℝ) * (v.z 0 - w.z 0)| < 1/2) : v.cell = w.cell := by
  have he : (v.cell % 2).toNat = (w.cell % 2).toNat := congrArg Fin.val htag
  have hv : (v.cell:ℝ) ≤ 2 * (cols P n : ℝ) * v.z 0 ∧
      2 * (cols P n : ℝ) * v.z 0 < (v.cell:ℝ)+1 := Int.floor_eq_iff.mp rfl
  have hw : (w.cell:ℝ) ≤ 2 * (cols P n : ℝ) * w.z 0 ∧
      2 * (cols P n : ℝ) * w.z 0 < (w.cell:ℝ)+1 := Int.floor_eq_iff.mp rfl
  rw [abs_lt] at hclose
  have h₁ : v.cell < w.cell + 2 := by
    have hr : (v.cell:ℝ) < w.cell + 2 := by linarith
    exact_mod_cast hr
  have h₂ : w.cell < v.cell + 2 := by
    have hr : (w.cell:ℝ) < v.cell + 2 := by linarith
    exact_mod_cast hr
  omega

/-- Each prefix aggregate specifies a half-open interval of cells. -/
private theorem Trace.cell_bounds (v : Trace P Q n) (hq : 0 < Q)
    (hj : j ≤ n) {u : ℕ} (hu : 0 < u) (he : cols P n = cols P j*u) :
    (u:ℤ)*(2*agg P Q v.b j - (Q:ℤ)^j) ≤ v.cell ∧
    v.cell < (u:ℤ)*(2*agg P Q v.b j + (Q:ℤ)^j) := by
  have hz := v.cent j hj
  have h₁ := mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ (Q:ℝ)^j by positivity)
  have h₂ := mul_lt_mul_of_pos_left hz.2 (show 0 < (Q:ℝ)^j by positivity)
  rw [cell,he,Int.le_floor,Int.floor_lt]
  push_cast
  rw [← v.expand hj]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ u by positivity)]
  · linarith only [mul_lt_mul_of_pos_left h₂ (show (0:ℝ) < u by positivity)]

/-- Two prefixes in the same residue class with a common cell coincide. -/
private theorem Trace.decode (v : Trace P Q n)
    (hq : 0 < Q) (hp : ∀ i < n, 0 < P i) (hc : ∀ i < n, Nat.Coprime Q (P i))
    (hroot : (Q:ℤ)^n ∣ agg P Q b n - agg P Q v.b n)
    (hcell : ∀ j ≤ n, ∀ u : ℕ, 0 < u → cols P n = cols P j*u →
      (u:ℤ)*(2*agg P Q b j - (Q:ℤ)^j) ≤ v.cell ∧
      v.cell < (u:ℤ)*(2*agg P Q b j + (Q:ℤ)^j)) :
    ∀ i < n, v.b i = b i := by
  have hh (j : ℕ) (hj : j ≤ n) : agg P Q v.b j = agg P Q b j := by
    obtain ⟨u,he⟩ := cols_dvd P hj
    have hu : 0 < u := Nat.pos_of_ne_zero fun hz => (cols_pos hp).ne' (he.trans (by simp [hz]))
    have hv := v.cell_bounds hq hj hu he
    have hw := hcell j hj u hu he
    have hd := agg_dvd_prefix hc hroot hj
    rcases lt_trichotomy (agg P Q v.b j) (agg P Q b j) with h|h|h
    · linarith only [hv.2,hw.1,mul_le_mul_of_nonneg_left
        (Int.le_of_dvd (sub_pos.mpr h) hd) (Nat.cast_nonneg u)]
    · exact h
    · rw [← neg_sub] at hd
      linarith only [hv.1,hw.2,mul_le_mul_of_nonneg_left
        (Int.le_of_dvd (sub_pos.mpr h) (dvd_neg.mp hd)) (Nat.cast_nonneg u)]
  intro i hi
  have hx := hh (i+1) hi
  simp only [agg,hh i hi.le] at hx
  exact mul_left_cancel₀ (show (Q:ℤ)^i ≠ 0 by positivity) (add_left_cancel hx)

/-- If the terminal root labels agree and the starting states are close, then
the parity tag determines every correction. No irrational endpoints are needed. -/
theorem Trace.code_eq (v w : Trace P Q n) (hq : 0 < Q) (hp : ∀ i < n, 0 < P i)
    (hc : ∀ i < n, Nat.Coprime Q (P i))
    (hroot : (Q:ℤ)^n ∣ agg P Q w.b n - agg P Q v.b n)
    (hclose : |(cols P n:ℝ) * (v.z 0 - w.z 0)| < 1/2)
    (htag : v.tag = w.tag) :
    ∀ i < n, v.b i = w.b i := by
  apply v.decode hq hp hc hroot
  rw [v.cell_eq w htag hclose]
  exact fun _ hj _ hu he => w.cell_bounds hq hj hu he

theorem agg_zero (hz : ∀ i < n, b i = 0) : agg P Q b n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [agg,hz n (by omega),ih (fun i hi => hz i (by omega))]

/-- With one quiet continuation there cannot be a nontrivial zero aggregate.
Only the numerator of the continuing state has to be small. -/
theorem Trace.no_jump (v : Trace P Q n) (hq : 0 < Q) (hp : ∀ i < n, 0 < P i)
    (hc : ∀ i < n, Nat.Coprime Q (P i)) (hagg : agg P Q v.b n = 0)
    (hsmall : |(Q:ℝ)^n * v.z n| < 1/2) :
    ∀ i < n, v.b i = 0 := by
  have hx : |(cols P n:ℝ)*v.z 0| < 1/2 := by
    have h := v.expand (le_refl n)
    rw [hagg, Int.cast_zero, sub_eq_zero] at h
    rw [h]
    exact hsmall
  have hz (k : ℕ) : agg P Q (fun _ => 0) k = 0 := agg_zero (fun _ _ => rfl)
  apply v.decode (b:=fun _ => 0) hq hp hc (by rw [hagg,hz,sub_self]; exact dvd_zero _)
  intro j _ u hu _
  have hu' : (1:ℤ) ≤ (u:ℤ)*(Q:ℤ)^j := by exact_mod_cast Nat.mul_pos hu (Nat.pow_pos hq)
  have h : -1 ≤ v.cell ∧ v.cell < 1 := by
    rw [cell,Int.le_floor,Int.floor_lt]
    push_cast
    rw [abs_lt] at hx
    constructor <;> linarith
  rw [hz,mul_zero,zero_add,zero_sub,mul_neg]
  omega

end Erdos1110.TwoStart

end TwoStartTrace

section TwoStartTest

/-!
Two-start exclusion for finite realised paths. Fixed profiles are shared
by all paths at a start. Different starts can carry unrelated families.
The size parameters are logarithmic height caps on products of column
and row moduli, with a margin for the bounded drift overshoots.
-/

namespace Erdos1110.TwoStart

open Real

structure Wing (Ω : Type*) (h : ℝ) where
  P : ℕ → ℕ
  Q : ℕ
  n : ℕ
  hp : ∀ i < n, 0 < P i
  hq : 0 < Q
  hc : ∀ i < n, Nat.Coprime Q (P i)
  cap : (cols P n:ℝ) + (Q:ℝ)^n ≤ exp h
  path : Ω → Trace P Q n

structure Block (Ω : Type*) (h σ : ℝ) where
  left : Wing Ω h
  right : Wing Ω h
  low : exp (-h) ≤ σ
  high : 1+σ ≤ exp h

variable {Ω : Type*} {h s σ : ℝ}

namespace Wing

variable (w : Wing Ω h)

def num (a b : Ω) : ℤ := agg w.P w.Q (w.path a).b w.n - agg w.P w.Q (w.path b).b w.n

noncomputable def dif (a b : Ω) (i : ℕ) : ℝ := (w.path a).z i - (w.path b).z i

def Tail (s : ℝ) (a b : Ω) : Prop :=
  |(w.Q:ℝ)^w.n * w.dif a b w.n| ≤ exp (h-s)

def Match (a b : Ω) : Prop := ∀ i < w.n, (w.path a).b i = (w.path b).b i

theorem exact_num (a b : Ω) :
    (cols w.P w.n:ℝ) * w.dif a b 0 - (w.num a b : ℝ) = (w.Q:ℝ)^w.n * w.dif a b w.n := by
  unfold num dif
  rw [Int.cast_sub, ← (w.path a).expand (le_refl _), ← (w.path b).expand (le_refl _)]
  ring

theorem num_le (a b : Ω) : |(w.num a b:ℝ)| ≤ exp h := by
  have hm (i : ℕ) (hi : i ≤ w.n) : |w.dif a b i| ≤ 1 := by
    unfold dif
    rw [abs_sub_le_iff]
    constructor <;> linarith [(w.path a).cent i hi, (w.path b).cent i hi]
  have h₁ : (w.num a b:ℝ) = (cols w.P w.n:ℝ) * w.dif a b 0 - (w.Q:ℝ)^w.n * w.dif a b w.n :=
    by linarith [w.exact_num a b]
  rw [h₁]
  refine (abs_sub _ _).trans (le_trans ?_ w.cap)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (cols w.P w.n:ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (w.Q:ℝ)^w.n by positivity)]
  exact add_le_add
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (hm 0 (Nat.zero_le _)))
    (mul_le_of_le_one_right (by positivity) (hm w.n le_rfl))

theorem cols_le : (cols w.P w.n:ℝ) ≤ exp h :=
  (le_add_of_nonneg_right (show 0 ≤ (w.Q:ℝ)^w.n by positivity)).trans w.cap

def SameRoot (a b : Ω) : Prop := (w.Q:ℤ)^w.n ∣ w.num b a

theorem same_code {a b : Ω} (hr : w.SameRoot a b)
    (hc : |(cols w.P w.n:ℝ) * w.dif a b 0| < 1/2)
    (ht : (w.path a).tag = (w.path b).tag) : w.Match a b :=
  (w.path a).code_eq (w.path b) w.hq w.hp w.hc hr hc ht

theorem match_of_tag {a b : Ω} (hh : 1 ≤ h) (hs : 4*h < s)
    (h0 : w.num a b = 0) (ht : w.Tail s a b)
    (he : (w.path a).tag = (w.path b).tag) : w.Match a b := by
  refine w.same_code ?_ ?_ he
  · unfold num at h0
    unfold SameRoot num
    rw [sub_eq_zero.mp h0,sub_self]
    exact dvd_zero _
  have hq := w.exact_num a b
  rw [h0,Int.cast_zero,sub_zero] at hq
  rw [hq]
  exact lt_of_le_of_lt ht (exp_small hh hs)

def Quiet (s : ℝ) (a b : Ω) : Prop :=
  (∀ i < w.n, (w.path b).b i = 0) ∧
  |(w.Q:ℝ)^w.n * (w.path a).z w.n| ≤ exp (h-s)

theorem match_of_quiet {a b : Ω} (hh : 1 ≤ h) (hs : 4*h < s)
    (h0 : w.num a b = 0) (ht : w.Quiet s a b) : w.Match a b := by
  unfold num at h0
  rw [agg_zero ht.1,sub_zero] at h0
  have hz := (w.path a).no_jump w.hq w.hp w.hc h0 (lt_of_le_of_lt ht.2 (exp_small hh hs))
  exact fun i hi => (hz i hi).trans (ht.1 i hi).symm

end Wing

namespace Block

variable (v : Block Ω h σ)

def Linked (s : ℝ) (a b : Ω) : Prop :=
  v.right.dif a b 0 = σ * v.left.dif a b 0 ∧
  v.left.Tail s a b ∧ v.right.Tail s a b

def Match (a b : Ω) : Prop := v.left.Match a b ∧ v.right.Match a b

noncomputable def tag (a : Ω) : Fin 2 × Fin 2 :=
  ((v.left.path a).tag, (v.right.path a).tag)

def QuietAlternative (s : ℝ) (a b : Ω) : Prop :=
  v.Linked s a b ∧ v.left.Quiet s a b ∧ v.right.Quiet s a b ∧ ¬v.Match a b

end Block

end Erdos1110.TwoStart

end TwoStartTest

section TwoStartExtras

/-!
A single schedule supplies all two-start windows, including the quiet
tests after long waits. The slot boundaries may be irregular. All
lookahead bounds here are derived from the deterministic drift and the
ordinary recurrence of the two centred phase sequences.
-/

open Real Finset

namespace Erdos1110.TwoStart

variable {Ω : Type*} {P : ℕ → ℕ} {n N Q : ℕ}

def Trace.zero (P : ℕ → ℕ) (Q n : ℕ) : Trace P Q n where
  z := fun _ => 0
  b := fun _ => 0
  cent := by simp
  step := by simp

/-- Cutting a path resets the local transition number to zero. -/
def Trace.cut (v : Trace P Q N) (i n : ℕ) (hi : i+n ≤ N) :
    Trace (fun u => P (i+u)) Q n where
  z := fun u => v.z (i+u)
  b := fun u => v.b (i+u)
  cent := fun u hu => v.cent (i+u) (by omega)
  step := fun u hu => by simpa [Nat.add_assoc] using v.step (i+u) (by omega)

/-- Identical corrections transport the state difference exactly. -/
theorem Trace.transport (a b : Trace P Q n) (he : ∀ j < n, a.b j = b.b j) :
    (cols P n : ℝ)*(a.z 0 - b.z 0) = (Q:ℝ)^n * (a.z n - b.z n) := by
  have ha := a.expand (le_refl n)
  rw [agg_congr he] at ha
  linarith [b.expand (le_refl n)]

theorem Trace.contract (a b : Trace P Q n) (hp : ∀ i < n, 0 < P i)
    (he : ∀ j < n, a.b j = b.b j) :
    |a.z 0 - b.z 0| ≤ (Q:ℝ)^n / cols P n := by
  have hc : 0 < (cols P n:ℝ) := by exact_mod_cast cols_pos hp
  have hz : |a.z n - b.z n| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [a.cent n le_rfl,b.cent n le_rfl]
  rw [le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← abs_mul,a.transport b he,
    abs_mul,abs_of_nonneg (show 0 ≤ (Q:ℝ)^n by positivity)]
  exact mul_le_of_le_one_right (by positivity) hz

/-- Static schedule data, with cut indices measured at slot boundaries. -/
structure Tape where
  P : ℕ → ℕ
  Q : ℕ
  cut : ℕ → ℕ
  hp : ∀ i, 0 < P i
  hq : 0 < Q
  hc : ∀ i, Nat.Coprime Q (P i)
  start : cut 0 = 0
  mono : Monotone cut

variable {T t l s : ℕ} {B : ℝ}

namespace Tape

variable (v : Tape)

def run (t l : ℕ) : ℕ := v.cut (t+l) - v.cut t
def shift (t i : ℕ) : ℕ := v.P (v.cut t + i)

theorem end_run (t l : ℕ) : v.cut t + v.run t l = v.cut (t+l) :=
  Nat.add_sub_of_le (v.mono (Nat.le_add_right _ _))

/-- Bounds on the local heights and the net contraction read backwards. -/
structure Admissible (T : ℕ) (B : ℝ) : Prop where
  cap : ∀ t l, t+l ≤ T →
    (cols (v.shift t) (v.run t l):ℝ) + (v.Q:ℝ)^v.run t l ≤ exp (height B l)
  row : ∀ t l, t+l ≤ T → (v.Q:ℝ)^v.run t l ≤ exp (B*(l:ℝ))
  drift : ∀ t l, t+l ≤ T →
    (v.Q:ℝ)^v.run t l / cols (v.shift t) (v.run t l) ≤ exp (B-(l:ℝ))

abbrev Path (T : ℕ) := Trace v.P v.Q (v.cut T)

def slice (a : v.Path T) (t l : ℕ) (ht : t+l ≤ T) :
    Trace (v.shift t) v.Q (v.run t l) :=
  a.cut (v.cut t) (v.run t l) (by rw [v.end_run]; exact v.mono ht)

def segment (a : Ω → v.Path T) (h : v.Admissible T B) (t l : ℕ) (ht : t+l ≤ T) :
    Wing Ω (height B l) where
  P := v.shift t
  Q := v.Q
  n := v.run t l
  hp := fun _ _ => v.hp _
  hq := v.hq
  hc := fun _ _ => v.hc _
  cap := h.cap t l ht
  path := fun x => v.slice (a x) t l ht

def Same (a b : v.Path T) (t u : ℕ) : Prop :=
  ∀ j ∈ Ico (v.cut t) (v.cut u), a.b j = b.b j

def ZeroAt (a : v.Path T) (t : ℕ) : Prop :=
  v.Same a (Trace.zero _ _ _) t (t+1)

theorem same_slots {a b : v.Path T} (htu : t ≤ s)
    (h : ∀ j ∈ Ico t s, v.Same a b j (j+1)) : v.Same a b t s := by
  induction s, htu using Nat.le_induction with
  | base => simp [Same]
  | succ k th ih =>
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    by_cases hk : j < v.cut k
    · exact ih (fun i hi => h i (mem_Ico.mpr
        ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩))
        j (mem_Ico.mpr ⟨h₁,hk⟩)
    · exact h k (mem_Ico.mpr ⟨th,Nat.lt_succ_self _⟩) j
        (mem_Ico.mpr ⟨le_of_not_gt hk,h₂⟩)

theorem match_iff {a : Ω → v.Path T} {h : v.Admissible T B}
    {ht : t+l ≤ T} {x y : Ω} :
    (v.segment a h t l ht).Match x y ↔ v.Same (a x) (a y) t (t+l) := by
  change (∀ i < v.run t l, (a x).b (v.cut t+i) = (a y).b (v.cut t+i)) ↔ _
  have he := v.end_run t l
  constructor
  · intro H j hj
    rw [mem_Ico] at hj
    have e := H (j-v.cut t) (by omega)
    rwa [Nat.add_sub_of_le hj.1] at e
  · intro H i hi
    exact H _ (mem_Ico.mpr ⟨by omega,by omega⟩)

theorem contract {a b : v.Path T} (h : v.Admissible T B) (ht : t+l ≤ T)
    (hs : v.Same a b t (t+l)) :
    |a.z (v.cut t) - b.z (v.cut t)| ≤ exp (B-(l:ℝ)) := by
  have he := v.end_run t l
  have hi (i : ℕ) (hh : i < v.run t l) :
      (v.slice a t l ht).b i = (v.slice b t l ht).b i :=
    hs (v.cut t+i) (mem_Ico.mpr ⟨by omega,by omega⟩)
  exact ((v.slice a t l ht).contract (v.slice b t l ht) (fun _ _ => v.hp _) hi).trans
    (h.drift t l ht)

theorem tail_bound (h : v.Admissible T B) (ht : t+l ≤ T) {z : ℝ}
    (hz : |z| ≤ exp (B-(s:ℝ))) :
    |(v.Q:ℝ)^v.run t l*z| ≤ exp (height B l-(s:ℝ)) := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (v.Q:ℝ)^v.run t l by positivity)]
  refine (mul_le_mul (h.row t l ht) hz (abs_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,height]
  ring_nf

theorem tail (a : Ω → v.Path T) (h : v.Admissible T B)
    (ht : t+l ≤ T) (hs : t+l+s ≤ T) {x y : Ω}
    (he : ∀ j ∈ Ico (t+l) (t+l+s), v.Same (a x) (a y) j (j+1)) :
    (v.segment a h t l ht).Tail s x y := by
  change |(v.Q:ℝ)^v.run t l * ((a x).z (v.cut t+v.run t l) - (a y).z (v.cut t+v.run t l))| ≤ _
  rw [v.end_run]
  exact v.tail_bound h ht (v.contract h hs (v.same_slots (by omega) he))

theorem quiet (a : Ω → v.Path T) (h : v.Admissible T B)
    (ht : t+l ≤ T) (hs : t+l+s ≤ T) {x y : Ω}
    (hx : ∀ j ∈ Ico (t+l) (t+l+s), v.ZeroAt (a x) j)
    (hy : ∀ j ∈ Ico t (t+l), v.ZeroAt (a y) j) :
    (v.segment a h t l ht).Quiet s x y := by
  constructor
  · intro i hi
    change i < v.run t l at hi
    have he := v.end_run t l
    exact v.same_slots (a:=a y) (b:=Trace.zero _ _ _)
      (Nat.le_add_right t l) hy (v.cut t+i) (mem_Ico.mpr ⟨by omega,by omega⟩)
  · have hq := v.contract (a:=a x) (b:=Trace.zero _ _ _) h hs
      (v.same_slots (by omega) hx)
    change |(a x).z (v.cut (t+l)) - 0| ≤ _ at hq
    rw [sub_zero] at hq
    change |(v.Q:ℝ)^v.run t l * (a x).z (v.cut t+v.run t l)| ≤ _
    rw [v.end_run]
    exact v.tail_bound h ht hq

noncomputable def mult (t : ℕ) : ℝ := (cols v.P (v.cut t):ℝ) / (v.Q:ℝ)^(v.cut t)

theorem from_start {a b : v.Path T} (ht : t ≤ T)
    (he : ∀ j ∈ Ico 0 t, v.Same a b j (j+1)) :
    a.z (v.cut t) - b.z (v.cut t) = v.mult t * (a.z 0 - b.z 0) := by
  have hs := v.same_slots (Nat.zero_le t) he
  unfold Same at hs
  rw [v.start] at hs
  have he : agg v.P v.Q a.b (v.cut t) = agg v.P v.Q b.b (v.cut t) :=
    agg_congr (fun j hj => hs j (mem_Ico.mpr ⟨Nat.zero_le _,hj⟩))
  have ha := a.expand (v.mono ht)
  rw [he] at ha
  have hq : 0 < v.Q := v.hq
  unfold mult
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linarith [b.expand (v.mono ht)]

end Tape

/-- Lift of a root of the initial phase through a profile. -/
noncomputable def phase (P : ℕ → ℕ) (Q : ℕ) (z : ℝ) (a j : ℕ) : ℝ :=
  ((z+(a:ℝ))*(cols P j:ℝ)) / (Q:ℝ)^(j+1)

/-- Uniform integer bounds for a single tape. -/
structure Tape.Budget (v : Tape) (T p A d : ℕ) : Prop where
  steps : ∀ t < T, v.cut (t+1) ≤ v.cut t + d
  power : ∀ j < v.cut T, ∃ r ≤ A, v.P j = p^r
  bound : ∀ j < v.cut T, v.P j + v.Q ≤ A

end Erdos1110.TwoStart

end TwoStartExtras

section TwoStartSlotModel

/-!
Matching the full slot alphabet with the two phase sequences. A single
pair of schedules and a fixed initial displacement law work for all
tests, arbitrary subfamilies and all permitted horizons.
-/

open Real Finset Erdos1110.LongWait

namespace Erdos1110.TwoStart

variable {Ω Α : Type*} [Zero Α]

/-- Each slot reports the two lists of integer corrections. -/
structure SlotModel (W : Finset Ω) (C : Ω → ℕ → Α) (T : ℕ) (B : ℝ) (slope : ℕ → ℝ) where
  L : Tape
  R : Tape
  left : Ω → L.Path T
  right : Ω → R.Path T
  left_ok : L.Admissible T B
  right_ok : R.Admissible T B
  hB : 1 ≤ B
  bounded : ∀ t ≤ T, exp (-B) ≤ slope t ∧ 1+slope t ≤ exp B
  base : ∀ a ∈ W, ∀ b ∈ W,
    (right a).z 0 - (right b).z 0 = slope 0 * ((left a).z 0 - (left b).z 0)
  transported : ∀ t ≤ T, R.mult t * slope 0 = slope t * L.mult t
  reports : ∀ a ∈ W, ∀ b ∈ W, ∀ t < T,
    C a t = C b t ↔ L.Same (left a) (left b) t (t+1) ∧ R.Same (right a) (right b) t (t+1)
  quiet : ∀ a ∈ W, ∀ t < T,
    C a t = 0 ↔ L.ZeroAt (left a) t ∧ R.ZeroAt (right a) t

namespace SlotModel

variable {W V : Finset Ω} {C : Ω → ℕ → Α} {T t l s : ℕ} {B : ℝ} {slope : ℕ → ℝ}
  (m : SlotModel W C T B slope)

def restrict (hV : V ⊆ W) : SlotModel V C T B slope where
  L := m.L
  R := m.R
  left := m.left
  right := m.right
  left_ok := m.left_ok
  right_ok := m.right_ok
  hB := m.hB
  bounded := m.bounded
  base := fun a ha b hb => m.base a (hV ha) b (hV hb)
  transported := m.transported
  reports := fun a ha b hb => m.reports a (hV ha) b (hV hb)
  quiet := fun a ha => m.quiet a (hV ha)

theorem moved {a b : Ω} (ha : a ∈ W) (hb : b ∈ W) (ht : t ≤ T)
    (hpre : ∀ j < t, C a j = C b j) :
    (m.right a).z (m.R.cut t) - (m.right b).z (m.R.cut t) =
      slope t * ((m.left a).z (m.L.cut t) - (m.left b).z (m.L.cut t)) := by
  have h j (hj : j ∈ Ico 0 t) :=
    (m.reports a ha b hb j ((mem_Ico.mp hj).2.trans_le ht)).mp (hpre j (mem_Ico.mp hj).2)
  rw [m.L.from_start ht (fun j hj => (h j hj).1),
    m.R.from_start ht (fun j hj => (h j hj).2),m.base a ha b hb,
    ← mul_assoc, m.transported t ht, mul_assoc]

def block (t l : ℕ) (ht : t+l ≤ T) : Block Ω (height B l) (slope t) where
  left := m.L.segment m.left m.left_ok t l ht
  right := m.R.segment m.right m.right_ok t l ht
  low := by
    have h : B ≤ height B l := by
      unfold height
      exact le_mul_of_one_le_right (by linarith [m.hB]) (by simp)
    exact (exp_le_exp.mpr (neg_le_neg h)).trans (m.bounded t (by omega)).1
  high := (m.bounded t (by omega)).2.trans (exp_le_exp.mpr
    (le_mul_of_one_le_right (by linarith [m.hB]) (by simp)))

theorem linked {a b : Ω} (ha : a ∈ W) (hb : b ∈ W) (ht : t+l ≤ T)
    (hs : t+l+s ≤ T) (hpre : ∀ j < t, C a j = C b j)
    (hpost : ∀ j ∈ Ico (t+l) (t+l+s), C a j = C b j) :
    (m.block t l ht).Linked s a b := by
  have h j (hj : j ∈ Ico (t+l) (t+l+s)) :=
    (m.reports a ha b hb j ((mem_Ico.mp hj).2.trans_le hs)).mp (hpost j hj)
  exact ⟨m.moved ha hb (by omega) hpre,
    m.L.tail m.left m.left_ok ht hs (fun j hj => (h j hj).1),
    m.R.tail m.right m.right_ok ht hs (fun j hj => (h j hj).2)⟩

theorem read {a b : Ω} (ha : a ∈ W) (hb : b ∈ W) {ht : t+l ≤ T}
    (he : (m.block t l ht).Match a b) (hj : j ∈ Ico t (t+l)) :
    C a j = C b j := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  apply (m.reports a ha b hb j (h₂.trans_le ht)).mpr
  obtain ⟨hl,hr⟩ := he
  have hL := (m.L.match_iff (a:=m.left) (h:=m.left_ok) (ht:=ht) (x:=a) (y:=b)).mp hl
  have hR := (m.R.match_iff (a:=m.right) (h:=m.right_ok) (ht:=ht) (x:=a) (y:=b)).mp hr
  constructor
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu
    exact hL u (mem_Ico.mpr ⟨(m.L.mono h₁).trans hu₁,hu₂.trans_le (m.L.mono h₂)⟩)
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu
    exact hR u (mem_Ico.mpr ⟨(m.R.mono h₁).trans hu₁,hu₂.trans_le (m.R.mono h₂)⟩)

theorem witness (hl : 1 ≤ l) (hw : SlotAlternative W C T t l s) (ht : t+l ≤ T) :
    ∃ a b, (m.block t l ht).QuietAlternative s a b := by
  obtain ⟨hs,a,ha,b,hb,hpre,hne,ha₀,hb₀⟩ := hw
  have hpost (j : ℕ) (hj : j ∈ Ico (t+l) (t+l+s)) : C a j = C b j := by
    rw [ha₀ j hj,hb₀ j (mem_Ico.mpr ⟨(Nat.le_add_right _ _).trans (mem_Ico.mp hj).1,
      (mem_Ico.mp hj).2⟩)]
  have ha' j (hj : j ∈ Ico (t+l) (t+l+s)) :=
    (m.quiet a ha j ((mem_Ico.mp hj).2.trans_le hs)).mp (ha₀ j hj)
  have hb' j (hj : j ∈ Ico t (t+l)) :=
    (m.quiet b hb j ((mem_Ico.mp hj).2.trans_le ht)).mp
      (hb₀ j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,
        (mem_Ico.mp hj).2.trans_le (Nat.le_add_right _ _)⟩))
  refine ⟨a,b,m.linked ha hb ht hs hpre hpost,?_,?_,?_⟩
  · exact m.L.quiet m.left m.left_ok ht hs (x:=a) (y:=b)
      (fun j hj => (ha' j hj).1) (fun j hj => (hb' j hj).1)
  · exact m.R.quiet m.right m.right_ok ht hs (x:=a) (y:=b)
      (fun j hj => (ha' j hj).2) (fun j hj => (hb' j hj).2)
  · intro he
    have h := m.read ha hb (ht:=ht) he (show t ∈ Ico t (t+l) from mem_Ico.mpr ⟨le_rfl,by omega⟩)
    exact hne (h.trans (hb₀ t (mem_Ico.mpr ⟨le_rfl,by omega⟩)))

end SlotModel

end Erdos1110.TwoStart

end TwoStartSlotModel

section TwoStartDeterminant

/-! # A shared integer determinant test

Multiplying the two corrections by the opposite column products gives
integer vectors close to lines of known slopes. When the slopes differ
by a rational factor of controlled height, the two vectors match exactly
after that factor is cleared. The island test uses the factor one.
-/

open Real

namespace Erdos1110.TwoStart

variable {Ω : Type*} {h σ s : ℝ} {a b c d : Ω}

theorem int_eq_zero_of_small {z : ℤ} (hz : |(z:ℝ)| < 1) : z = 0 := by
  have h : |z| < 1 := by exact_mod_cast hz
  rw [abs_lt] at h
  omega

namespace Block

variable (v : Block Ω h σ)

/-- Integer coordinates scaled by the opposite column products. -/
def X (a b : Ω) : ℤ := (cols v.right.P v.right.n:ℤ) * v.left.num a b
def Y (a b : Ω) : ℤ := (cols v.left.P v.left.n:ℤ) * v.right.num a b

theorem X_ne (hne : v.left.num a b ≠ 0) : v.X a b ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (cols_pos v.right.hp).ne') hne

theorem Y_ne (hne : v.right.num a b ≠ 0) : v.Y a b ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (cols_pos v.left.hp).ne') hne

theorem X_le (a b : Ω) : |(v.X a b:ℝ)| ≤ exp (2*h) := by
  rw [X,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_exp_twice (abs_nonneg _) v.right.cols_le (v.left.num_le a b)

theorem Y_le (a b : Ω) : |(v.Y a b:ℝ)| ≤ exp (2*h) := by
  rw [Y,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_exp_twice (abs_nonneg _) v.left.cols_le (v.right.num_le a b)

theorem line_error (hl : v.Linked s a b) :
    |(v.Y a b:ℝ) - σ*v.X a b| ≤ exp (3*h-s) := by
  have hσ := (exp_pos _).trans_le v.low
  let x := (v.left.Q:ℝ)^v.left.n * v.left.dif a b v.left.n
  let y := (v.right.Q:ℝ)^v.right.n * v.right.dif a b v.right.n
  let L := (cols v.left.P v.left.n:ℝ)
  let R := (cols v.right.P v.right.n:ℝ)
  have he : (v.Y a b:ℝ) - σ*v.X a b = σ*R*x - L*y := by
    unfold X Y x y L R
    push_cast
    rw [← v.left.exact_num,← v.right.exact_num,hl.1]
    ring
  rw [he]
  calc
    _ ≤ |σ*R*x| + |L*y| := abs_sub _ _
    _ ≤ σ*exp h*exp (h-s) + exp h*exp (h-s) := by
      have hR : 0 ≤ R := Nat.cast_nonneg _
      have hL : 0 ≤ L := Nat.cast_nonneg _
      rw [abs_mul,abs_mul L,abs_of_nonneg hL,abs_of_nonneg (mul_nonneg hσ.le hR)]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left v.right.cols_le hσ.le) hl.2.1
          (abs_nonneg _) (by positivity))
        (mul_le_mul v.left.cols_le hl.2.2 (abs_nonneg _) (exp_pos _).le)
    _ = (1+σ)*exp h*exp (h-s) := by ring
    _ ≤ exp h*exp h*exp (h-s) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right v.high (exp_pos _).le) (exp_pos _).le
    _ = _ := by rw [← exp_add,← exp_add]; ring_nf

/-- Neither axis can contain a nonzero vector this close to the line. -/
theorem both_nonzero (hh : 1 ≤ h) (hs : 4*h < s) (hl : v.Linked s a b)
    (hne : v.left.num a b ≠ 0 ∨ v.right.num a b ≠ 0) :
    v.left.num a b ≠ 0 ∧ v.right.num a b ≠ 0 := by
  have he := (v.line_error hl).trans_lt (exp_lt_exp.mpr (show 3*h-s < -h by linarith))
  constructor
  · intro hz
    have hx : v.X a b = 0 := by rw [X,hz,mul_zero]
    rw [hx,Int.cast_zero,mul_zero,sub_zero] at he
    exact v.Y_ne (hne.resolve_left (not_not.mpr hz))
      (int_eq_zero_of_small (he.trans_le (exp_le_one_iff.mpr (by linarith))))
  · intro hz
    have hy : v.Y a b = 0 := by rw [Y,hz,mul_zero]
    have hσ := (exp_pos _).trans_le v.low
    rw [hy,Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hσ] at he
    apply v.X_ne (hne.resolve_right (not_not.mpr hz))
    apply int_eq_zero_of_small
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact he.trans_le v.low) hσ.le

/-- Clear the integer ratio of the slopes before comparing the two lines. -/
theorem cross {σ' H : ℝ} {P Q : ℕ} (w : Block Ω h σ')
    (hh : 1 ≤ h) (hs : 7*h+H < s)
    (hP : (P:ℝ) ≤ exp H) (hQ : (Q:ℝ) ≤ exp H)
    (hσ : (P:ℝ)*σ = (Q:ℝ)*σ')
    (hv : v.Linked s a b) (hw : w.Linked s c d) :
    (P:ℤ)*(v.Y a b * w.X c d) = (Q:ℤ)*(w.Y c d * v.X a b) := by
  have small {A : ℕ} {x y : ℝ} (hA : (A:ℝ) ≤ exp H)
      (hx : |x| ≤ exp (2*h)) (hy : |y| ≤ exp (3*h-s)) : |(A:ℝ)*x*y| < 1/2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (mul_le_mul hA hx (abs_nonneg _) (exp_pos _).le) hy
      (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [← exp_add,← exp_add]
    refine (exp_lt_exp.mpr (show H+2*h+(3*h-s) < -1 by linarith)).trans_le ?_
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  apply sub_eq_zero.mp
  apply int_eq_zero_of_small
  push_cast
  have he : (P:ℝ)*(v.Y a b * (w.X c d:ℝ)) - (Q:ℝ)*(w.Y c d * (v.X a b:ℝ)) =
      P*(w.X c d:ℝ)*((v.Y a b:ℝ) - σ*v.X a b) -
        Q*(v.X a b:ℝ)*((w.Y c d:ℝ) - σ'*w.X c d) := by
    linarith only [congrArg (fun z : ℝ => z*(v.X a b:ℝ)*w.X c d) hσ]
  rw [he]
  exact (abs_sub _ _).trans_lt ((add_lt_add
    (small hP (w.X_le c d) (v.line_error hv))
    (small hQ (v.X_le a b) (w.line_error hw))).trans_eq (by norm_num))

/-- For pairs on the same island the column products cancel. -/
theorem determinant (hh : 1 ≤ h) (hs : 7*h < s)
    (h₁ : v.Linked s a b) (h₂ : v.Linked s c d) :
    v.left.num a b * v.right.num c d = v.left.num c d * v.right.num a b := by
  have he := v.cross (H:=0) (P:=1) (Q:=1) v hh (by linarith)
    (by simp) (by simp) rfl h₁ h₂
  simp only [X,Y,Nat.cast_one,one_mul] at he
  have hL := cols_pos v.left.hp
  have hR := cols_pos v.right.hp
  apply mul_left_cancel₀ (show (cols v.left.P v.left.n:ℤ)*cols v.right.P v.right.n ≠ 0 by
    positivity)
  linarith only [he]

end Block

end Erdos1110.TwoStart

end TwoStartDeterminant

section TwoStartIntervals

/-! Endpoint forms of products and integer numerators, useful for
concatenating pieces of an island. -/

namespace Erdos1110.TwoStart

open Real Finset

namespace Tape

variable (v : Tape) {a b c t l T p A d : ℕ} {B : ℝ}

/-- Column and row products between the two specified cuts. -/
def R (a b : ℕ) := cols (v.shift a) (v.cut b - v.cut a)
def S (a b : ℕ) := v.Q^(v.cut b - v.cut a)

/-- Aggregate difference between the two specified cuts. -/
def U (u w : v.Path T) (a b : ℕ) : ℤ :=
  agg (v.shift a) v.Q (fun i => u.b (v.cut a + i)) (v.cut b - v.cut a) -
  agg (v.shift a) v.Q (fun i => w.b (v.cut a + i)) (v.cut b - v.cut a)

theorem R_pos (a b : ℕ) : 0 < v.R a b := cols_pos (fun _ _ => v.hp _)
theorem S_pos (a b : ℕ) : 0 < v.S a b := Nat.pow_pos v.hq

theorem R_concat (hab : a ≤ b) (hbc : b ≤ c) :
    v.R a c = v.R b c * v.R a b := by
  have hi := v.mono hab
  have hj := v.mono hbc
  have he : v.cut c - v.cut a = (v.cut b-v.cut a)+(v.cut c-v.cut b) := by omega
  have hh : (fun k => v.shift a (v.cut b - v.cut a + k)) = v.shift b := by
    funext k
    simp only [shift,← Nat.add_assoc,Nat.add_sub_of_le hi]
  unfold R
  rw [he,cols_concat,hh]

theorem S_concat (hab : a ≤ b) (hbc : b ≤ c) :
    v.S a c = v.S a b * v.S b c := by
  have hi := v.mono hab
  have hj := v.mono hbc
  unfold S
  rw [← pow_add,show (v.cut b-v.cut a)+(v.cut c-v.cut b) = v.cut c - v.cut a by omega]

theorem U_zero {u w : v.Path T} (hs : v.Same u w a b) : v.U u w a b = 0 := by
  apply sub_eq_zero.mpr
  exact agg_congr (fun i hi => hs (v.cut a+i) (mem_Ico.mpr ⟨by omega,by omega⟩))

theorem U_real (u w : v.Path T) (hab : a ≤ b) (hb : b ≤ T) :
    (v.U u w a b:ℝ) =
      (v.R a b:ℝ)*(u.z (v.cut a) - w.z (v.cut a)) -
      (v.S a b:ℝ)*(u.z (v.cut b) - w.z (v.cut b)) := by
  have h : v.cut a + (v.cut b - v.cut a) ≤ v.cut T := by
    rw [Nat.add_sub_of_le (v.mono hab)]
    exact v.mono hb
  have HE (x : v.Path T) :
      (v.R a b:ℝ)*x.z (v.cut a) - (v.S a b:ℝ)*x.z (v.cut b) =
      (agg (v.shift a) v.Q (fun i => x.b (v.cut a+i)) (v.cut b - v.cut a):ℝ) := by
    have he := (x.cut _ _ h).expand (le_refl _)
    simp only [Trace.cut,Nat.add_zero,Nat.add_sub_of_le (v.mono hab)] at he
    rw [S,Nat.cast_pow]
    exact he
  rw [U,Int.cast_sub,← HE u,← HE w]
  ring

theorem U_concat (u w : v.Path T) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) :
    v.U u w a c = (v.R b c:ℤ)*v.U u w a b + (v.S a b:ℤ)*v.U u w b c := by
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [v.U_real _ _ (hab.trans hbc) hc,v.U_real _ _ hab (hbc.trans hc),
    v.U_real _ _ hbc hc, v.R_concat hab hbc,v.S_concat hab hbc]
  push_cast
  ring

theorem shift_power (hv : v.Budget T p A d)
    (hn : v.cut a + b ≤ v.cut T) :
    ∃ i ≤ A*b, cols (v.shift a) b = p^i := by
  induction b with
  | zero => exact ⟨0,Nat.zero_le _,by simp [cols]⟩
  | succ b ih =>
    obtain ⟨i,hi,he⟩ := ih (by omega)
    obtain ⟨j,hj,hj'⟩ := hv.power (v.cut a+b) (by omega)
    refine ⟨j+i,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    rw [cols,he,pow_add]
    exact congrArg (fun z => z*p^i) hj'

theorem R_power (hv : v.Budget T p A d) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ i, v.R a b = p^i := by
  have h : v.cut a + (v.cut b - v.cut a) ≤ v.cut T := by
    rw [Nat.add_sub_of_le (v.mono hab)]
    exact v.mono hb
  obtain ⟨i,_,he⟩ := v.shift_power hv h
  exact ⟨i,he⟩

theorem S_power (hq : ∃ r : ℕ, 0 < r ∧ v.Q = p^r) (a b : ℕ) :
    ∃ i, v.S a b = p^i := by
  obtain ⟨r,_,he⟩ := hq
  exact ⟨r*(v.cut b-v.cut a),by rw [S,he,pow_mul]⟩

theorem log_cols (hv : v.Budget T p A d)
    (hn : v.cut a + b ≤ v.cut T) :
    log (cols (v.shift a) b:ℝ) ≤ (A:ℝ)*b := by
  induction b with
  | zero => simp [cols]
  | succ b ih =>
    have hx : 0 < v.shift a b := v.hp _
    have hq : 0 < cols (v.shift a) b := cols_pos (fun _ _ => v.hp _)
    have hy : v.shift a b ≤ A := (Nat.le_add_right _ v.Q).trans
      (hv.bound (v.cut a+b) (by omega))
    have hr : (v.shift a b:ℝ) ≤ A := by exact_mod_cast hy
    rw [cols,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    linarith [ih (by omega),log_le_sub_one_of_pos (show 0 < (v.shift a b:ℝ) by positivity)]

theorem log_R_min (hv : v.Admissible T B) (ht : t+l ≤ T) :
    (l:ℝ)-B ≤ log (v.R t (t+l):ℝ) := by
  have hR : 0 < (v.R t (t+l):ℝ) := by exact_mod_cast v.R_pos _ _
  have hS : (1:ℝ) ≤ v.S t (t+l) := by
    exact_mod_cast (show 1 ≤ v.S t (t+l) from v.S_pos _ _)
  have hd : (v.S t (t+l):ℝ)/(v.R t (t+l):ℝ) ≤ exp (B-(l:ℝ)) := by
    rw [S,Nat.cast_pow]
    exact hv.drift t l ht
  rw [div_le_iff₀ hR] at hd
  have hl := log_nonneg (hS.trans hd)
  rw [log_mul (exp_pos _).ne' hR.ne',log_exp] at hl
  linarith

theorem log_S_min (hv : v.Admissible T B) (hb : v.Budget T p A d)
    (hq : 1 < v.Q) (ht : t+l ≤ T) :
    ((l:ℝ)-B)*log 2 ≤ (A:ℝ) * log (v.S t (t+l):ℝ) := by
  have hh : v.cut t + (v.cut (t+l)-v.cut t) ≤ v.cut T := by
    rw [Nat.add_sub_of_le (v.mono (Nat.le_add_right _ _))]
    exact v.mono ht
  have hlog : log 2 ≤ log (v.Q:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ v.Q from hq))
  have hmin := (v.log_R_min hv ht).trans (v.log_cols hb hh)
  rw [S,Nat.cast_pow,log_pow]
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  apply (mul_le_mul_of_nonneg_right hmin h₂).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end Tape

section Gaps

variable {B : ℝ} {G A l D t T p d : ℕ}

/-- One constant handles the cluster and island gaps. -/
def GapSize (B : ℝ) (A G : ℕ) : Prop :=
  14*B < (G:ℝ) ∧ 4*(A:ℝ)*B < ((G:ℝ)-B)*log 2

theorem gap_size (B : ℝ) (A : ℕ) : ∃ G, GapSize B A G := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨G,hG⟩ := exists_nat_gt (max (14*B) (4*(A:ℝ)*B/log 2 + B))
  obtain ⟨hG₁,hG₂⟩ := max_lt_iff.mp hG
  exact ⟨G,hG₁,(div_lt_iff₀ h₂).mp (by linarith)⟩

theorem GapSize.height_lt (h : GapSize B A G) (hB : 1 ≤ B) (hl : 0 < l)
    (hD : G*l ≤ D) : 7*height B l < (D:ℝ) := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from hl)
  have h₁ : (G:ℝ)*l ≤ D := by exact_mod_cast hD
  unfold height
  linarith [mul_lt_mul_of_pos_right h.1 (show 0 < (l:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hl' (show 0 ≤ B by linarith)]

theorem Tape.R_gap (v : Tape) (hv : v.Admissible T B) (h : GapSize B A G)
    (hB : 1 ≤ B) (hl : 0 < l) (hD : G*l ≤ D) (ht : t+D ≤ T) :
    exp (2*height B l) < (v.R t (t+D):ℝ) := by
  apply (lt_log_iff_exp_lt (by exact_mod_cast v.R_pos _ _)).mp
  refine lt_of_lt_of_le ?_ (v.log_R_min hv ht)
  have hh : B ≤ height B l :=
    le_mul_of_one_le_right (by linarith) (by simp)
  linarith [h.height_lt hB hl hD]

theorem Tape.S_gap (v : Tape) (hv : v.Admissible T B) (hb : v.Budget T p A d)
    (hq : 1 < v.Q) (h : GapSize B A G) (hB : 1 ≤ B)
    (hl : 0 < l) (hD : G*l ≤ D) (ht : t+D ≤ T) :
    exp (2*height B l) < (v.S t (t+D):ℝ) := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from hl)
  have h₁ : (G:ℝ)*l ≤ D := by exact_mod_cast hD
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ := mul_lt_mul_of_pos_right h.2 (show 0 < (l:ℝ) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ B by linarith)
  apply (lt_log_iff_exp_lt (by exact_mod_cast v.S_pos _ _)).mp
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) A)
  refine lt_of_lt_of_le ?_ (v.log_S_min hv hb hq ht)
  unfold height
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) A),
    mul_le_mul_of_nonneg_right h₄ h₂.le,mul_le_mul_of_nonneg_right h₁ h₂.le]

end Gaps

/-! Reduce the two endpoint aggregates modulo the power contributed by
the adjacent gap. This keeps the modulus independent of the island length. -/

namespace Tape

variable (v : Tape) {a b c f g l D T : ℕ} {u w : v.Path T}

theorem erase_before (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (he : v.Same u w a b) :
    v.U u w a c = (v.S a b:ℤ)*v.U u w b c := by
  rw [v.U_concat u w hab hbc hc,v.U_zero he,mul_zero,zero_add]

theorem erase_after (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (he : v.Same u w b c) :
    v.U u w a c = (v.R b c:ℤ)*v.U u w a b := by
  rw [v.U_concat u w hab hbc hc,v.U_zero he,mul_zero,add_zero]

theorem first_congr (hfb : f+l+D ≤ b) (hb : b ≤ T)
    (he : v.Same u w (f+l) (f+l+D)) :
    (v.S f (f+l+D):ℤ) ∣ v.U u w f b - (v.R (f+l) b:ℤ)*v.U u w f (f+l) := by
  rw [v.U_concat u w (show f ≤ f+l+D by omega) hfb hb,
    v.erase_after (show f ≤ f+l by omega) (by omega) (hfb.trans hb) he,
    ← mul_assoc,← Nat.cast_mul,← v.R_concat (show f+l ≤ f+l+D by omega) hfb,
    add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem last_congr (hag : a ≤ g-D) (hgb : g+l ≤ T)
    (he : v.Same u w (g-D) g) :
    (v.R (g-D) (g+l):ℤ) ∣ v.U u w a (g+l) - (v.S a g:ℤ)*v.U u w g (g+l) := by
  rw [v.U_concat u w hag (show g-D ≤ g+l by omega) hgb,
    v.erase_before (show g-D ≤ g by omega) (by omega) hgb he,
    ← mul_assoc,← Nat.cast_mul,← v.S_concat hag (show g-D ≤ g by omega),
    add_sub_cancel_right]
  exact dvd_mul_right _ _

end Tape

section Divisibility

variable {p a b c d M m n X₀ Y₀ : ℕ} {x y x' y' U V : ℤ} {h : ℝ}

/-- Cancel the common extremal factors. Only the extra row power
associated with moving the first difference is needed. -/
theorem extra_dvd (ha : 0 < a) (hb : 0 < b)
    (he : ((a:ℤ)*x)*((b:ℤ)*y') =
      (((a*c:ℕ):ℤ)*x')*(((b*d:ℕ):ℤ)*y)) : (c:ℤ) ∣ x*y' := by
  use (d:ℤ)*x'*y
  apply mul_left_cancel₀ (show (a:ℤ)*b ≠ 0 by positivity)
  push_cast at he
  linarith only [he]

/-- The smaller of any two powers is a common divisor even when the
base is composite. -/
theorem common_power {v : ℝ} (hm : ∃ i, m = p^i) (hn : ∃ i, n = p^i)
    (hm' : v < m) (hn' : v < n) :
    ∃ i : ℕ, v < (p:ℝ)^i ∧ p^i ∣ m ∧ p^i ∣ n := by
  obtain ⟨i,rfl⟩ := hm
  obtain ⟨j,rfl⟩ := hn
  rcases le_total i j with h|h
  · exact ⟨i,by exact_mod_cast hm',dvd_refl _,pow_dvd_pow _ h⟩
  · exact ⟨j,by exact_mod_cast hn',pow_dvd_pow _ h,dvd_refl _⟩

/-- Reducing a vanishing determinant modulo the common power leaves
the product of two nonzero, small numerators. -/
theorem exclude_product (hM : exp (2*h) < (M:ℝ))
    (hU : U ≠ 0) (hV : V ≠ 0) (hu : |(U:ℝ)| ≤ exp h) (hv : |(V:ℝ)| ≤ exp h)
    (hX : Nat.Coprime M X₀) (hY : Nat.Coprime M Y₀)
    (h₁ : (M:ℤ) ∣ x - (X₀:ℤ)*U) (h₂ : (M:ℤ) ∣ y - (Y₀:ℤ)*V)
    (hxy : (M:ℤ) ∣ x*y) : False := by
  have hd : (M:ℤ) ∣ (X₀:ℤ)*Y₀*(U*V) := by
    convert dvd_sub (dvd_sub hxy (dvd_mul_of_dvd_left h₁ y))
      (dvd_mul_of_dvd_right h₂ ((X₀:ℤ)*U)) using 1
    ring
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast] at hd
  have hle : M ≤ (U*V).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hU hV))
    ((hX.mul_right hY).dvd_of_dvd_mul_left hd)
  have hl : (M:ℝ) ≤ ((U*V).natAbs:ℝ) := by exact_mod_cast hle
  simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,abs_mul] at hl
  exact hM.not_ge (hl.trans (mul_exp_twice (abs_nonneg _) hu hv))

end Divisibility

/-!
The first and last discrepancies in an island are oppositely ordered.
Only the last discrepancy in the right wing is needed.
-/

namespace SlotModel

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C : Ω → ℕ → Α}
    {T a b f g f' g' l D G A d p q : ℕ} {B : ℝ} {slope : ℕ → ℝ}
    {x y x' y' : Ω}

structure Contrast (m : SlotModel W C T B slope) (x y : Ω) (a b f g l D : ℕ) : Prop where
  start : a ≤ f
  order : f ≤ g
  stop : g+l ≤ b
  earlier : m.L.Same (m.left x) (m.left y) a f
  later : m.R.Same (m.right x) (m.right y) (g+l) b
  following : m.L.Same (m.left x) (m.left y) (f+l) (f+l+D)
  preceding : a+D ≤ g → m.R.Same (m.right x) (m.right y) (g-D) g
  first : m.L.U (m.left x) (m.left y) f (f+l) ≠ 0
  last : m.R.U (m.right x) (m.right y) g (g+l) ≠ 0

variable (m : SlotModel W C T B slope)

theorem nested (hp : 1 < p) (hc : Nat.Coprime p q)
    (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (hQ₁ : ∃ r : ℕ, 0 < r ∧ m.L.Q = p^r)
    (hQ₂ : ∃ r : ℕ, 0 < r ∧ m.R.Q = q^r)
    (hgap : GapSize B A G) (hl : 0 < l) (hD : G*l ≤ D) (hb : b ≤ T)
    (hu : m.Contrast x y a b f g l D) (hv : m.Contrast x' y' a b f' g' l D)
    (hd : m.L.U (m.left x) (m.left y) a b * m.R.U (m.right x') (m.right y') a b =
      m.L.U (m.left x') (m.left y') a b * m.R.U (m.right x) (m.right y) a b)
    (hf : f+l+D ≤ f') : g' < g := by
  by_contra! hg
  have h₁ := hu.start
  have h₂ := hu.order
  have h₃ := hu.stop
  have h₄ := hv.start
  have h₅ := hv.order
  have h₆ := hv.stop
  have hq : 1 < m.L.Q := by
    obtain ⟨r,hr,he⟩ := hQ₁
    rw [he]
    exact one_lt_pow₀ hp hr.ne'
  have hx := m.L.S_gap m.left_ok hL hq hgap m.hB hl
    (D:=l+D) (hD.trans (by omega)) (t:=f) (by omega)
  have hy := m.R.R_gap m.right_ok hgap m.hB hl
    (D:=D+l) (hD.trans (by omega)) (t:=g'-D) (by omega)
  rw [← Nat.add_assoc] at hx
  rw [← Nat.add_assoc,Nat.sub_add_cancel (by omega : D ≤ g')] at hy
  obtain ⟨i,hM,hMx,hMy⟩ := common_power
    (m.L.S_power hQ₁ f (f+l+D)) (m.R.R_power hR (show g'-D ≤ g'+l by omega) (by omega)) hx hy
  have hM' : p^i ∣ m.L.S f f' := by
    rw [m.L.S_concat (show f ≤ f+l+D by omega) hf]
    exact dvd_mul_of_dvd_left hMx _
  have hU := m.L.first_congr (l:=l) (D:=D) (by omega : f+l+D ≤ b) hb hu.following
  have hV := m.R.last_congr (l:=l) (D:=D) (by omega : a ≤ g'-D) (by omega)
    (hv.preceding (by omega))
  have hx₀ : Nat.Coprime (p^i) (m.L.R (f+l) b) := by
    obtain ⟨j,he⟩ := m.L.R_power hL (by omega : f+l ≤ b) hb
    rw [he]
    exact (hc.pow_left i).pow_right j
  have hy₀ : Nat.Coprime (p^i) (m.R.S a g') := by
    obtain ⟨j,he⟩ := m.R.S_power hQ₂ a g'
    rw [he]
    exact (hc.pow_left i).pow_right j
  have hu' : |(m.L.U (m.left x) (m.left y) f (f+l):ℝ)| ≤ exp (height B l) :=
    (m.L.segment m.left m.left_ok f l (by omega)).num_le x y
  have hv' : |(m.R.U (m.right x') (m.right y') g' (g'+l):ℝ)| ≤ exp (height B l) :=
    (m.R.segment m.right m.right_ok g' l (by omega)).num_le x' y'
  have hm : exp (2*height B l) < ((p^i:ℕ):ℝ) := by rwa [Nat.cast_pow]
  apply exclude_product hm hu.first hv.last hu' hv' hx₀ hy₀
    (dvd_trans (Int.natCast_dvd_natCast.mpr hMx) hU)
    (dvd_trans (Int.natCast_dvd_natCast.mpr hMy) hV)
  rw [m.L.erase_before h₁ (by omega : f ≤ b) hb hu.earlier,
    m.L.erase_before h₄ (by omega : f' ≤ b) hb hv.earlier,
    m.R.erase_after (by omega : a ≤ g+l) h₃ hb hu.later,
    m.R.erase_after (by omega : a ≤ g'+l) h₆ hb hv.later,
    m.L.S_concat h₁ (by omega : f ≤ f'),
    m.R.R_concat (by omega : g+l ≤ g'+l) h₆] at hd
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hM')
    (extra_dvd (m.L.S_pos a f) (m.R.R_pos (g'+l) b) hd)

end SlotModel

end Erdos1110.TwoStart

end TwoStartIntervals

section TwoStartFrame

/-!
From physical slot disagreements to rank disagreements. A separated
cluster decomposition has one leader per cluster.
-/

open Finset Erdos1110.Packing Erdos1110.Island Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

variable {Ω Α : Type*} {W V : Finset Ω} {C c : Ω → ℕ → Α}
    {x : ℕ → ℕ} {m a b i j l L N : ℕ} {η : ℝ} {S : Finset ℕ} {u v : Ω}

/-- Code reports only candidate slots. The first clause records the
sampling convention. Every other slot before an observed rank is fixed. -/
structure Sampled (W : Finset Ω) (C c : Ω → ℕ → Α) (x : ℕ → ℕ) (m : ℕ) : Prop where
  report : ∀ u ∈ W, ∀ i < m, c u i = C u (x i)
  locate : ∀ u ∈ W, ∀ v ∈ W, ∀ j < m, ∀ t < x j, C u t ≠ C v t →
    ∃ i < j, x i = t ∧ c u i ≠ c v i

theorem sampled_frame {C : Ω → ℕ → Option Α} {lo T : ℕ} (hf : Framed W C S lo T) :
    Sampled W C (candidateCode C S) (sortedPositions S) S.card := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro u hu v hv j hj t ht hne
  have htS : t ∈ S := by
    by_contra hn
    by_cases hh : t < lo
    · exact hne (hf.past u hu v hv t (mem_Ico.mpr ⟨Nat.zero_le _,hh⟩))
    have ht' : t ∈ Ico lo (sortedPositions S j+1) := mem_Ico.mpr ⟨by omega,by omega⟩
    exact hne ((hf.quiet u hu _ (sortedPositions_mem hj) _ ht' hn).trans
      (hf.quiet v hv _ (sortedPositions_mem hj) _ ht' hn).symm)
  obtain ⟨i,_,rfl⟩ := exists_sortedPositions htS
  exact ⟨i,(sortedPositions_strictMono S).lt_iff_lt.mp ht,rfl,hne⟩

theorem Sampled.past (hs : Sampled W C c x m) (hu : u ∈ W) (hv : v ∈ W) (hi : i < m)
    (he : Agrees c 0 i u v) : ∀ t < x i, C u t = C v t := by
  intro t ht
  by_contra hn
  obtain ⟨r,hr,_,hne⟩ := hs.locate u hu v hv i hi t ht hn
  exact hne (he r (mem_Ico.mpr ⟨Nat.zero_le _,hr⟩))

theorem Sampled.shift (hs : Sampled W C c x m) (hb : b ≤ m) (hV : V ⊆ W)
    (he : ∀ u ∈ V, ∀ v ∈ V, Agrees c 0 a u v) :
    Sampled V C (fun u i => c u (a+i)) (fun i => x (a+i)) (b-a) := by
  refine ⟨fun u hu i hi => hs.report u (hV hu) (a+i) (by omega),?_⟩
  intro u hu v hv j hj t ht hne
  obtain ⟨i,hi,hit,hd⟩ := hs.locate u (hV hu) v (hV hv) (a+j) (by omega) t ht hne
  have hi' : a ≤ i := by
    by_contra! h
    exact hd (he u hu v hv i (mem_Ico.mpr ⟨Nat.zero_le _,h⟩))
  refine ⟨i-a,by omega,?_,?_⟩
  · rwa [Nat.add_sub_of_le hi']
  · rwa [Nat.add_sub_of_le hi']

theorem leader_cover (hN : 1 ≤ N) (hf : Frame x m a b N l L η S) (hi : i ∈ S) :
    ∃ j ∈ leaders x S l, i ∈ members x S l j := by
  let F := S.filter fun j => j ≤ i ∧ x i < x j+l
  have hF : F.Nonempty := ⟨i,mem_filter.mpr ⟨hi,le_rfl,Nat.lt_add_of_pos_right hf.pos⟩⟩
  let j := F.min' hF
  obtain ⟨hj,hji,hij⟩ := mem_filter.mp (show j ∈ F from min'_mem _ _)
  refine ⟨j,mem_filter.mpr ⟨hj,?_⟩,mem_filter.mpr ⟨hi,hji,hij⟩⟩
  intro k hk hkj
  by_contra! h
  have hki := hkj.le.trans hji
  have hsmall : x i < x k+l := by
    rcases hf.gap k hk i hi hki with h'|h'
    · exact h'
    rw [add_mul,one_mul] at h'
    have hL := Nat.le_mul_of_pos_left l hN
    omega
  exact hkj.not_ge (min'_le F k (mem_filter.mpr ⟨hk,hki,hsmall⟩))

theorem leader_gap (hf : Frame x m a b N l L η S)
    (hi : i ∈ leaders x S l) (hj : j ∈ leaders x S l) (hij : i < j) :
    x i + (N+1)*l ≤ x j := by
  obtain ⟨hi,_⟩ := mem_filter.mp hi
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  exact (hf.gap i hi j hj hij.le).resolve_left (not_lt.mpr (h i hi hij))

/-- All disagreements before the sentinel b lie at a good rank.
They therefore lie in a unique cluster. -/
structure Supported (C c : Ω → ℕ → Α) (x : ℕ → ℕ) (b : ℕ) (S : Finset ℕ)
    (u v : Ω) : Prop where
  rank : ∀ t < x b, C u t ≠ C v t → ∃ i ∈ S, x i = t ∧ c u i ≠ c v i

theorem Sampled.supported (hs : Sampled W C c x m) (hu : u ∈ W) (hv : v ∈ W)
    (hpre : Agrees c 0 a u v) (hb : b < m)
    (hex : ∀ r ∈ Ico a b \ S, c u r = c v r) : Supported C c x b S u v := by
  constructor
  intro t ht hne
  obtain ⟨r,hr,hit,hd⟩ := hs.locate u hu v hv b hb t ht hne
  refine ⟨r,?_,hit,hd⟩
  by_contra hn
  by_cases h : a ≤ r
  · exact hd (hex r (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨h,hr⟩,hn⟩))
  exact hd (hpre r (mem_Ico.mpr ⟨Nat.zero_le _,lt_of_not_ge h⟩))

namespace Supported

variable {t : ℕ} (hs : Supported C c x b S u v)
    (hx : StrictMono x) (hf : Frame x m a b N l L η S)
include hs hx hf

theorem cluster (hN : 1 ≤ N) (ht : t < x b) (hne : C u t ≠ C v t) :
    ∃ i ∈ leaders x S l, t ∈ Ico (x i) (x i+l) := by
  obtain ⟨r,hr,rfl,_⟩ := hs.rank t ht hne
  obtain ⟨j,hj,h⟩ := leader_cover hN hf hr
  obtain ⟨_,hji,hl⟩ := mem_filter.mp h
  exact ⟨j,hj,mem_Ico.mpr ⟨hx.monotone hji,hl⟩⟩

omit hf in
theorem changed (ht : t < x b) (hne : C u t ≠ C v t) (hl : t ∈ Ico (x i) (x i+l)) :
    ∃ r ∈ members x S l i, c u r ≠ c v r := by
  obtain ⟨r,hr,rfl,hd⟩ := hs.rank t ht hne
  obtain ⟨hri,hh⟩ := mem_Ico.mp hl
  exact ⟨r,mem_filter.mpr ⟨hr,hx.le_iff_le.mp hri,hh⟩,hd⟩

theorem following (hi : i ∈ S) (ht : t < x b)
    (h₁ : x i+l ≤ t) (h₂ : t < x i + (N+1)*l) : C u t = C v t := by
  by_contra hn
  obtain ⟨r,hr,rfl,_⟩ := hs.rank t ht hn
  have hir : i ≤ r := by
    by_contra! h
    exact (hx h).not_ge (by omega)
  exact h₂.not_ge ((hf.gap i hi r hr hir).resolve_left (not_lt.mpr h₁))

theorem preceding (hi : i ∈ leaders x S l) (ht : t < x b)
    (h₁ : x i-N*l ≤ t) (h₂ : t < x i) : C u t = C v t := by
  by_contra hn
  obtain ⟨r,hr,rfl,_⟩ := hs.rank t ht hn
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hri := hx.lt_iff_lt.mp h₂
  have hsep := (hf.gap r hr i hi hri.le).resolve_left (not_lt.mpr (he r hr hri))
  rw [add_mul,one_mul] at hsep
  have := hf.pos
  omega

omit hx in
theorem tail (ht : t < x b) (h₁ : x a+L ≤ t) : C u t = C v t := by
  by_contra hn
  obtain ⟨r,hr,rfl,_⟩ := hs.rank t ht hn
  exact (hf.short r hr).not_ge h₁

end Supported

end Erdos1110.TwoStart

end TwoStartFrame

section TwoStartIsland

/-!
Locating the first discrepancy and the final right-wing discrepancy.
The local parity tags force both wings to participate at the first
cluster. No agreement between the last clusters of the two wings is used.
-/

open Finset Real Erdos1110.Island Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

variable {n a b i j N G A l L T t s : ℕ} {η B : ℝ} {x : ℕ → ℕ} {S : Finset ℕ}

/-- A rank frame with sufficient physical spacing and a sentinel. -/
structure Zone (x : ℕ → ℕ) (n a b N l L G T : ℕ) (η : ℝ) (S : Finset ℕ) : Prop where
  frame : Frame x n a b N l L η S
  strict : StrictMono x
  spacing : 2*G+1 ≤ N
  end_le : x b ≤ T

namespace Zone

variable (z : Zone x n a b N l L G T η S)
include z

theorem big : 1 ≤ N := by have := z.spacing; omega
theorem pos : 0 < L := (Nat.mul_pos (Nat.succ_pos _) z.frame.pos).trans_le z.frame.scale

theorem range_ends : x a + 2*L + G*(2*L) ≤ x b := by
  have h := Nat.mul_le_mul_right L (Nat.succ_le_succ z.spacing)
  calc
    _ = x a+(2*G+1+1)*L := by ring
    _ ≤ x a+(N+1)*L := Nat.add_le_add_left h _
    _ ≤ _ := z.frame.tail

theorem ends : x a + 2*L ≤ x b := by have := z.range_ends; omega

theorem leader_bounds (hi : i ∈ leaders x S l) :
    x a ≤ x i ∧ x i+l+N*l ≤ x a+2*L := by
  have h := (mem_filter.mp hi).1
  have hs := z.frame.short i h
  have hL := z.frame.scale
  rw [add_mul,one_mul] at hL
  exact ⟨z.strict.monotone (mem_Ico.mp (z.frame.inside h)).1,by omega⟩

theorem leader_end (hi : i ∈ leaders x S l) : x i+l ≤ x b :=
  (Nat.le_add_right _ _).trans ((z.leader_bounds hi).2.trans z.ends)

theorem spaced (hi : i ∈ leaders x S l) (hj : j ∈ leaders x S l) (hij : i < j) :
    x i+l+N*l ≤ x j := by
  have h := leader_gap z.frame hi hj hij
  rw [add_mul,one_mul] at h
  omega

end Zone

variable {Ω Α : Type*} [Zero Α] {W : Finset Ω} {C c : Ω → ℕ → Α} {slope : ℕ → ℝ}
    {u v : Ω}

noncomputable def Tape.bit (p : Tape) (r : p.Path T) (t l : ℕ) : Fin 2 :=
  ⟨(⌊2*(p.R t (t+l):ℝ) * r.z (p.cut t)⌋ % 2).toNat,by omega⟩

namespace SlotModel

variable (m : SlotModel W C T B slope)

noncomputable def bits (u : Ω) (t l : ℕ) : Fin 2 × Fin 2 :=
  (m.L.bit (m.left u) t l,m.R.bit (m.right u) t l)

theorem same_of_equal (hu : u ∈ W) (hv : v ∈ W) (hts : t ≤ s) (hs : s ≤ T)
    (he : ∀ j ∈ Ico t s, C u j = C v j) :
    m.R.Same (m.right u) (m.right v) t s := by
  exact m.R.same_slots hts (fun j hj =>
    ((m.reports u hu v hv j ((mem_Ico.mp hj).2.trans_le hs)).mp (he j hj)).2)

theorem left_of_equal (hu : u ∈ W) (hv : v ∈ W) (hts : t ≤ s) (hs : s ≤ T)
    (he : ∀ j ∈ Ico t s, C u j = C v j) :
    m.L.Same (m.left u) (m.left v) t s := by
  exact m.L.same_slots hts (fun j hj =>
    ((m.reports u hu v hv j ((mem_Ico.mp hj).2.trans_le hs)).mp (he j hj)).1)

theorem right_change (hu : u ∈ W) (hv : v ∈ W) (hts : t ≤ s) (hs : s ≤ T)
    (hne : ¬m.R.Same (m.right u) (m.right v) t s) :
    ∃ j ∈ Ico t s, C u j ≠ C v j := by
  by_contra! h
  exact hne (m.same_of_equal hu hv hts hs h)

theorem right_ne (hu : u ∈ W) (hv : v ∈ W) (ht : t+l ≤ T) (hs : t+l+s ≤ T)
    (hlen : 4*height B l < (s:ℝ))
    (hpost : ∀ j ∈ Ico (t+l) (t+l+s), C u j = C v j)
    (htag : m.bits u t l = m.bits v t l)
    (hne : ¬m.R.Same (m.right u) (m.right v) t (t+l)) :
    m.R.U (m.right u) (m.right v) t (t+l) ≠ 0 := by
  intro h0
  have h j (hj : j ∈ Ico (t+l) (t+l+s)) :=
    (m.reports u hu v hv j ((mem_Ico.mp hj).2.trans_le hs)).mp (hpost j hj)
  apply hne
  apply (m.R.match_iff (a:=m.right) (h:=m.right_ok) (ht:=ht) (x:=u) (y:=v)).mp
  exact (m.block t l ht).right.match_of_tag (height_ge_one m.hB l) hlen h0
    (m.R.tail m.right m.right_ok ht hs (fun j hj => (h j hj).2))
    (congrArg Prod.snd htag)

theorem first_both (hu : u ∈ W) (hv : v ∈ W) (ht : t+l ≤ T) (hs : t+l+s ≤ T)
    (hlen : 4*height B l < (s:ℝ))
    (hpre : ∀ j < t, C u j = C v j)
    (hpost : ∀ j ∈ Ico (t+l) (t+l+s), C u j = C v j)
    (htag : m.bits u t l = m.bits v t l)
    (hne : ∃ j ∈ Ico t (t+l), C u j ≠ C v j) :
    m.L.U (m.left u) (m.left v) t (t+l) ≠ 0 ∧
      m.R.U (m.right u) (m.right v) t (t+l) ≠ 0 := by
  have hlink := m.linked hu hv ht hs hpre hpost
  have hh := height_ge_one m.hB l
  apply (m.block t l ht).both_nonzero hh hlen hlink
  by_contra! h
  have he : (m.block t l ht).Match u v :=
    ⟨(m.block t l ht).left.match_of_tag hh hlen h.1 hlink.2.1 (congrArg Prod.fst htag),
      (m.block t l ht).right.match_of_tag hh hlen h.2 hlink.2.2 (congrArg Prod.snd htag)⟩
  obtain ⟨j,hj,hn⟩ := hne
  exact hn (m.read hu hv he hj)

end SlotModel

/-- A pair after prescribing all noncluster symbols and both bits on
each cluster. -/
structure FixedPair (m : SlotModel W C T B slope) (c : Ω → ℕ → Α)
    (x : ℕ → ℕ) (b l : ℕ) (S : Finset ℕ) (u v : Ω) : Prop where
  fst : u ∈ W
  snd : v ∈ W
  support : Supported C c x b S u v
  bits : ∀ i ∈ leaders x S l, m.bits u (x i) l = m.bits v (x i) l

/-- A first and a final witness, together with the prescribed data. -/
structure Tagged (m : SlotModel W C T B slope) (c : Ω → ℕ → Α)
    (x : ℕ → ℕ) (a b l L N : ℕ) (S : Finset ℕ) (u v : Ω) (f g : ℕ) : Prop where
  fixed : FixedPair m c x b l S u v
  first : f ∈ leaders x S l
  last : g ∈ leaders x S l
  diff : m.Contrast u v (x a) (x a+2*L) (x f) (x g) l (N*l)

namespace FixedPair

variable {m : SlotModel W C T B slope}
    (h : FixedPair m c x b l S u v)
    (z : Zone x n a b N l L G T η S)

include h z

theorem following (hi : i ∈ leaders x S l) :
    ∀ t ∈ Ico (x i+l) (x i+l+N*l), C u t = C v t := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
  exact h.support.following z.strict z.frame (mem_filter.mp hi).1
    (h₂.trans_le ((z.leader_bounds hi).2.trans z.ends)) h₁ (by rw [add_mul,one_mul]; omega)

theorem linked :
    (m.block (x a) (2*L) (z.ends.trans z.end_le)).Linked ((G*(2*L):ℕ):ℝ) u v := by
  apply m.linked h.fst h.snd (z.ends.trans z.end_le) (z.range_ends.trans z.end_le)
  · intro t ht
    by_contra hn
    obtain ⟨r,hr,rfl,_⟩ := h.support.rank t
      (ht.trans_le ((Nat.le_add_right _ _).trans z.ends)) hn
    exact ht.not_ge (z.strict.monotone (mem_Ico.mp (z.frame.inside hr)).1)
  intro t ht
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp ht
  exact h.support.tail z.frame (h₁.trans_le z.range_ends) (by omega)

theorem locate (hgap : GapSize B A G)
    (hne : ∃ t < x b, C u t ≠ C v t) :
    ∃ f ∈ leaders x S l, ∃ g ∈ leaders x S l, f ≤ g ∧
      (∃ i ∈ members x S l f, c u i ≠ c v i) ∧
      (∃ i ∈ members x S l g, c u i ≠ c v i) ∧ Tagged m c x a b l L N S u v f g := by
  let J := leaders x S l
  let F := J.filter fun i => ∃ t ∈ Ico (x i) (x i+l), C u t ≠ C v t
  have hF : F.Nonempty := by
    obtain ⟨t,ht,hne'⟩ := hne
    obtain ⟨i,hi,hj⟩ := h.support.cluster z.strict z.frame z.big ht hne'
    exact ⟨i,mem_filter.mpr ⟨hi,t,hj,hne'⟩⟩
  let f := F.min' hF
  obtain ⟨hf,hfc⟩ := mem_filter.mp (show f ∈ F from min'_mem F hF)
  have hpre : ∀ t < x f, C u t = C v t := by
    intro t ht
    by_contra hn
    have ht' := ht.trans_le ((Nat.le_add_right _ _).trans (z.leader_end hf))
    obtain ⟨r,hr,ht''⟩ := h.support.cluster z.strict z.frame z.big ht' hn
    have hfr : f ≤ r := min'_le F r (mem_filter.mpr ⟨hr,t,ht'',hn⟩)
    exact ht.not_ge ((z.strict.monotone hfr).trans (mem_Ico.mp ht'').1)
  have hlen : 4*height B l < ((N*l:ℕ):ℝ) := by
    have hd : G*l ≤ N*l := Nat.mul_le_mul_right l (by have := z.spacing; omega)
    linarith [hgap.height_lt m.hB z.frame.pos hd,height_ge_one m.hB l]
  have hin (i : ℕ) (hi : i ∈ J) : x i+l ≤ T := (z.leader_end hi).trans z.end_le
  have hpost (i : ℕ) (hi : i ∈ J) : x i+l+N*l ≤ T :=
    ((z.leader_bounds hi).2.trans z.ends).trans z.end_le
  obtain ⟨hl,hr⟩ := m.first_both h.fst h.snd (hin f hf) (hpost f hf) hlen
    hpre (h.following z hf) (h.bits f hf) hfc
  let R := J.filter fun i => ¬m.R.Same (m.right u) (m.right v) (x i) (x i+l)
  have hfR : f ∈ R := mem_filter.mpr ⟨hf,fun hs => hr (m.R.U_zero hs)⟩
  let g := R.max' ⟨f,hfR⟩
  obtain ⟨hg,hgc⟩ := mem_filter.mp (show g ∈ R from max'_mem R ⟨f,hfR⟩)
  have hfg : f ≤ g := le_max' R f hfR
  have hlast := m.right_ne h.fst h.snd (hin g hg) (hpost g hg) hlen
    (h.following z hg) (h.bits g hg) hgc
  refine ⟨f,hf,g,hg,hfg,?_,?_,h,hf,hg,(z.leader_bounds hf).1,z.strict.monotone hfg,
    ?_,?_,?_,?_,?_,hl,hlast⟩
  · obtain ⟨t,ht,hd⟩ := hfc
    exact h.support.changed z.strict ((mem_Ico.mp ht).2.trans_le (z.leader_end hf)) hd ht
  · obtain ⟨t,ht,hd⟩ := m.right_change h.fst h.snd (Nat.le_add_right _ _) (hin g hg) hgc
    exact h.support.changed z.strict ((mem_Ico.mp ht).2.trans_le (z.leader_end hg)) hd ht
  · exact (Nat.le_add_right _ _).trans (z.leader_bounds hg).2
  · exact m.left_of_equal h.fst h.snd (z.leader_bounds hf).1
      ((Nat.le_add_right _ _).trans (hin f hf)) (fun t ht => hpre t (mem_Ico.mp ht).2)
  · apply m.R.same_slots ((Nat.le_add_right _ _).trans (z.leader_bounds hg).2)
    intro t ht
    obtain ⟨ht₀,ht₁⟩ := mem_Ico.mp ht
    by_cases he : C u t = C v t
    · exact ((m.reports u h.fst v h.snd t (ht₁.trans_le (z.ends.trans z.end_le))).mp he).2
    obtain ⟨i,hi,hit⟩ := h.support.cluster z.strict z.frame z.big (ht₁.trans_le z.ends) he
    obtain ⟨hi₀,hi₁⟩ := mem_Ico.mp hit
    have hgi : g < i := z.strict.lt_iff_lt.mp (by omega)
    have hsame : m.R.Same (m.right u) (m.right v) (x i) (x i+l) := by
      by_contra hn
      exact hgi.not_ge (le_max' R i (mem_filter.mpr ⟨hi,hn⟩))
    intro r hr
    obtain ⟨hr₀,hr₁⟩ := mem_Ico.mp hr
    exact hsame r (mem_Ico.mpr
      ⟨(m.R.mono hi₀).trans hr₀,hr₁.trans_le (m.R.mono hi₁)⟩)
  · exact m.left_of_equal h.fst h.snd (Nat.le_add_right _ _) (hpost f hf) (h.following z hf)
  · intro _
    refine m.same_of_equal h.fst h.snd (Nat.sub_le _ _)
      ((Nat.le_add_right _ _).trans (hin g hg)) ?_
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
    exact h.support.preceding z.strict z.frame hg
      (h₂.trans_le ((Nat.le_add_right _ _).trans (z.leader_end hg))) h₁ h₂

end FixedPair

variable {m : SlotModel W C T B slope} {u' v' : Ω} {f g f' g' p q d : ℕ}

theorem Tagged.nested (z : Zone x n a b N l L G T η S)
    (hp : 1 < p) (hc : Nat.Coprime p q)
    (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (hQ₁ : ∃ r : ℕ, 0 < r ∧ m.L.Q = p^r)
    (hQ₂ : ∃ r : ℕ, 0 < r ∧ m.R.Q = q^r)
    (hgap : GapSize B A G)
    (h : Tagged m c x a b l L N S u v f g)
    (h' : Tagged m c x a b l L N S u' v' f' g')
    (hf : f < f') : g' < g := by
  have hd : G*l ≤ N*l := Nat.mul_le_mul_right l (by have := z.spacing; omega)
  apply z.strict.lt_iff_lt.mp
  apply m.nested hp hc hL hR hQ₁ hQ₂ hgap z.frame.pos hd (z.ends.trans z.end_le)
    h.diff h'.diff _ (z.spaced h.first h'.first hf)
  exact (m.block (x a) (2*L) (z.ends.trans z.end_le)).determinant
    (height_ge_one m.hB _) (hgap.height_lt m.hB (Nat.mul_pos (by decide) z.pos) le_rfl)
    (h.fixed.linked z) (h'.fixed.linked z)

end Erdos1110.TwoStart

end TwoStartIsland

section IslandCuts

/-!
If the first and last differences of two words nest strictly across
distinct pairs, both projections through the last possible first
difference are injective. The overlap is one cluster plus any
exceptional ranks between its members.
-/

open Finset Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.Island

variable {Ω Α : Type*} {U : Finset Ω} {c : Ω → ℕ → Α}
variable {x : ℕ → ℕ} {S : Finset ℕ} {m a b N l L f : ℕ} {η δ : ℝ}

private theorem cut_after (frame : Frame x m a b N l L η S)
    (hx : StrictMono x) (hδ : 2*η ≤ δ) (hf : f ∈ leaders x S l) :
    ∃ v : ℕ, f ≤ v ∧ v ≤ b ∧ ((v-f : ℕ) : ℝ) ≤ δ * ((b-a : ℕ) : ℝ) ∧
      ∀ i ≤ f, ∀ j ∈ members x S l i, j < v := by
  have hfS := (mem_filter.mp hf).1
  have haf := (mem_Ico.mp (frame.inside hfS)).1
  let M := members x S l f
  have hfm : f ∈ M := mem_filter.mpr
    ⟨hfS, le_rfl, Nat.lt_add_of_pos_right frame.pos⟩
  let k := M.max' ⟨f, hfm⟩
  have hk : k ∈ M := M.max'_mem ⟨f, hfm⟩
  have hfk : f ≤ k := M.le_max' f hfm
  have hkb := (mem_Ico.mp (frame.inside (mem_filter.mp hk).1)).2
  refine ⟨k+1, by omega, hkb, ?_, ?_⟩
  · have hsub : Ico f (k+1) ⊆ M ∪ (Ico a b \ S) := by
      intro i hi
      obtain ⟨hfi, hik⟩ := mem_Ico.mp hi
      by_cases hiS : i ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hiS, hfi,
          lt_of_le_of_lt (hx.monotone (Nat.le_of_lt_succ hik)) (mem_filter.mp hk).2.2⟩)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_Ico.mpr ⟨haf.trans hfi, hik.trans_le hkb⟩, hiS⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset frame.inside, Nat.card_Ico, Nat.card_Ico] at hcard
    have hc : ((k+1-f : ℕ) : ℝ) ≤ M.card + ((b-a-S.card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hm : (M.card : ℝ) ≤ η * ((b-a : ℕ) : ℝ) := frame.small f hfS
    have hδ' := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) (b-a))
    linarith only [hc, hm, hδ', frame.exceptions]
  intro i hif j hj
  by_cases hfj : f ≤ j
  · have hjm : j ∈ M := mem_filter.mpr ⟨(mem_filter.mp hj).1, hfj,
      lt_of_lt_of_le (mem_filter.mp hj).2.2 (Nat.add_le_add_right (hx.monotone hif) l)⟩
    exact Nat.lt_succ_of_le (M.le_max' j hjm)
  omega

/-- Take the rightmost first difference among all pairs in U. A pair
starting earlier must differ again to the right of that cluster. -/
theorem cuts_of_nested (frame : Frame x m a b N l L η S)
    (hx : StrictMono x) (hη : 0 ≤ η) (hδ : 2*η ≤ δ) (_hN : 1 ≤ N)
    (P : Ω → Ω → ℕ → ℕ → Prop)
    (witness : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ∃ f ∈ leaders x S l, ∃ g ∈ leaders x S l, f ≤ g ∧
        (∃ i ∈ members x S l f, c u i ≠ c v i) ∧
        (∃ i ∈ members x S l g, c u i ≠ c v i) ∧ P u v f g)
    (nested : ∀ u v f g u' v' f' g', P u v f g → P u' v' f' g' → f < f' → g' < g) :
    Cuts U c a b δ := by
  let A := (leaders x S l).filter (fun f => ∃ u v g, f ≤ g ∧ P u v f g)
  have see {u v : Ω} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
      ∃ f ∈ A, ∃ g : ℕ, f ≤ g ∧
        (∃ i ∈ members x S l f, c u i ≠ c v i) ∧
        (∃ i ∈ members x S l g, c u i ≠ c v i) ∧ P u v f g := by
    obtain ⟨f, hf, g, _, hfg, fst, lst, hp⟩ := witness u hu v hv hne
    exact ⟨f, mem_filter.mpr ⟨hf, u, v, g, hfg, hp⟩, g, hfg, fst, lst, hp⟩
  rcases A.eq_empty_or_nonempty with he|hne
  · have eq (u : Ω) (hu : u ∈ U) (v : Ω) (hv : v ∈ U) : u = v := by
      by_contra h
      obtain ⟨f, hf, _⟩ := see hu hv h
      simp [he] at hf
    have hab : a < b := (mem_Ico.mp (frame.inside frame.first)).2
    have hδ0 : 0 ≤ δ := by linarith
    refine ⟨a, a, le_rfl, le_rfl, hab.le, ?_,
      fun u hu v hv _ => eq u hu v hv, fun u hu v hv _ => eq u hu v hv⟩
    rw [Nat.sub_self, Nat.cast_zero]
    exact mul_nonneg hδ0 (Nat.cast_nonneg _)
  obtain ⟨f, hf, hmax⟩ := exists_max_image A id hne
  obtain ⟨hfL, y, z, g, hfg, hp⟩ := mem_filter.mp hf
  have haf := (mem_Ico.mp (frame.inside (mem_filter.mp hfL).1)).1
  obtain ⟨k, hfk, hkb, short, right⟩ := cut_after frame hx hδ hfL
  refine ⟨f, k, haf, hfk, hkb, short, ?_, ?_⟩
  · intro u hu v hv same
    by_contra ne
    obtain ⟨i, hi, _, _, ⟨j, hj, diff⟩, _⟩ := see hu hv ne
    have haj := (mem_Ico.mp (frame.inside (mem_filter.mp hj).1)).1
    exact diff (same j (mem_Ico.mpr ⟨haj, right i (hmax i hi) j hj⟩))
  intro u hu v hv same
  by_contra ne
  obtain ⟨i, _, j, hij, _, ⟨k, hk, diff⟩, hp'⟩ := see hu hv ne
  have hfj : f ≤ j := by
    by_cases hi : i < f
    · exact hfg.trans (nested u v i j y z f g hp' hp hi).le
    exact (le_of_not_gt hi).trans hij
  have hkb := (mem_Ico.mp (frame.inside (mem_filter.mp hk).1)).2
  exact diff (same k (mem_Ico.mpr ⟨hfj.trans (mem_filter.mp hk).2.1, hkb⟩))

end Erdos1110.Island

end IslandCuts

section TwoStartSplit

/-!
The two parity tags per cluster and the exceptional ranks suffice for
the hypothesis in the finite weighted bootstrap.
-/

open Finset Real Erdos1110.Island Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.TwoStart

abbrev FrameTags (Α : Type*) (x : ℕ → ℕ) (S : Finset ℕ) (a b l : ℕ) :=
  (↥(Ico a b \ S) → Α) × (↥(leaders x S l) → Fin 2 × Fin 2)

variable {Ω Α : Type*} {W : Finset Ω} {C c : Ω → ℕ → Α}
  {x : ℕ → ℕ} {S : Finset ℕ} {n a b N l L G T p q A d : ℕ}
  {η B δ : ℝ} {slope : ℕ → ℝ}

theorem tags_bound [Fintype Α] [Nonempty Α]
    (hf : Frame x n a b N l L η S)
    (hδη : ((Fintype.card Α:ℝ)+4)*η ≤ δ) :
    (Fintype.card (FrameTags Α x S a b l):ℝ) ≤ exp (δ*((b-a:ℕ):ℝ)) := by
  have hA : (0:ℝ) < Fintype.card Α := by exact_mod_cast Fintype.card_pos
  simp only [FrameTags,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,card_sdiff_of_subset hf.inside,Nat.card_Ico]
  push_cast
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  have h₁ : log (Fintype.card Α) ≤ (Fintype.card Α:ℝ) :=
    (log_le_sub_one_of_pos hA).trans (by linarith)
  have h₂ : log 4 ≤ 4 :=
    (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have ha := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (b-a-S.card))
  have hb := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (leaders x S l).card)
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hf.exceptions hA.le,hf.few,
    mul_le_mul_of_nonneg_right hδη (Nat.cast_nonneg (α:=ℝ) (b-a))]

variable [Zero Α]

namespace SlotModel

variable (m : SlotModel W C T B slope)

noncomputable def key (c : Ω → ℕ → Α) (x : ℕ → ℕ) (S : Finset ℕ)
    (a b l : ℕ) (u : Ω) : FrameTags Α x S a b l :=
  (fun i => c u i,fun i => m.bits u (x i) l)

theorem fixed_of_key {u v : Ω} (h : Sampled W C c x n)
    (hu : u ∈ W) (hv : v ∈ W) (hb : b < n) (hpre : Agrees c 0 a u v)
    (he : m.key c x S a b l u = m.key c x S a b l v) :
    FixedPair m c x b l S u v := by
  refine ⟨hu,hv,h.supported hu hv hpre hb ?_,?_⟩
  · intro i hi
    exact congrFun (congrArg Prod.fst he) ⟨i,hi⟩
  intro i hi
  exact congrFun (congrArg Prod.snd he) ⟨i,hi⟩

theorem split [Fintype Α] [Nonempty Α]
    (hp : 1 < p) (hc : Nat.Coprime p q)
    (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (hQ₁ : ∃ r : ℕ, 0 < r ∧ m.L.Q = p^r)
    (hQ₂ : ∃ r : ℕ, 0 < r ∧ m.R.Q = q^r)
    (hgap : GapSize B A G) (hη : 0 ≤ η) (hδ : ((Fintype.card Α:ℝ)+4)*η ≤ δ)
    (hs : Sampled W C c x n) (z : Zone x n a b N l L G T η S) :
    Split W c a b δ := by
  have he : 2*η ≤ δ := le_trans (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card Α)] :
      (2:ℝ) ≤ Fintype.card Α+4) hη) hδ
  apply split_of_tag (τ:=FrameTags Α x S a b l)
  intro V hV _ hpre hsep
  refine ⟨m.key c x S a b l,?_,?_⟩
  · exact (Nat.cast_le.mpr (card_le_univ _)).trans (tags_bound z.frame hδ)
  intro U hU _ htag
  apply cuts_of_nested z.frame z.strict hη he z.big (Tagged m c x a b l L N S)
  · intro u hu v hv hne
    have hu' := hV (hU hu)
    have hv' := hV (hU hv)
    have hfix := m.fixed_of_key hs hu' hv' z.frame.end_lt (hpre u (hU hu) v (hU hv))
      (htag u hu v hv)
    apply hfix.locate z hgap
    by_contra! h
    apply hne
    apply hsep u (hU hu) v (hU hv)
    intro i hi
    have hib := (mem_Ico.mp hi).2
    have him := hib.trans z.frame.end_lt
    rw [hs.report u hu' i him,hs.report v hv' i him]
    exact h _ (z.strict hib)
  intro u v f g u' v' f' g' h h' hf
  exact Tagged.nested z hp hc hL hR hQ₁ hQ₂ hgap h h' hf

theorem framed [Fintype Α] [Nonempty Α]
    (hp : 1 < p) (hc : Nat.Coprime p q)
    (hL : m.L.Budget T q A d) (hR : m.R.Budget T p A d)
    (hQ₁ : ∃ r : ℕ, 0 < r ∧ m.L.Q = p^r)
    (hQ₂ : ∃ r : ℕ, 0 < r ∧ m.R.Q = q^r)
    (hgap : GapSize B A G) (hN : 2*G+1 ≤ N)
    (hη : 0 ≤ η) (hδ : ((Fintype.card Α:ℝ)+4)*η ≤ δ)
    (hx : StrictMono x) (ht : ∀ i < n, x i ≤ T) (hs : Sampled W C c x n) :
    Erdos1110.Island.Framed W c x n N η δ := by
  intro a b l L S hf
  exact m.split hp hc hL hR hQ₁ hQ₂ hgap hη hδ hs
    (a:=a) (b:=b) (l:=l) (L:=L) (N:=N) (S:=S) ⟨hf,hx,hN,ht _ hf.end_lt⟩

end SlotModel

theorem frame_parameters (B : ℝ) (A : ℕ) (Α : Type*) [Fintype Α] (hδ : 0 < δ) :
    ∃ (G N : ℕ) (η : ℝ), GapSize B A G ∧ 2*G+1 ≤ N ∧ 2 ≤ N ∧ 0 < η ∧
      ((Fintype.card Α:ℝ)+4)*η ≤ δ := by
  obtain ⟨G,hG⟩ := gap_size B A
  refine ⟨G,2*G+2,δ/((Fintype.card Α:ℝ)+4),hG,by omega,by omega,by positivity,?_⟩
  exact le_of_eq (mul_div_cancel₀ δ (by positivity))

end Erdos1110.TwoStart

end TwoStartSplit

section IslandBootstrap

/-!
Improving a uniform pressure bound on all rank intervals by a fixed
amount. The prefix estimate retains every weight up to the cut. The
suffix estimate counts possible letters and drops all weights. A small
overlap forces one of these estimates to improve the current rate.
-/

open Finset Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.Island

variable {Ω Α : Type*} {W V : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
variable {g : ℕ → ℝ} {a b m i j N L : ℕ} {H t r δ ρ z C θ K : ℝ}
variable {family : Finset (ℕ × ℕ)}

private theorem gap_mono (hg : ∀ i < m, 0 ≤ g i) (hb : b ≤ m)
    (h : j ≤ b) (a : ℕ) : (∑ i ∈ Ico a j, g i) ≤ ∑ i ∈ Ico a b, g i :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans_le h⟩)
    (fun i hi _ => hg i ((mem_Ico.mp hi).2.trans_le hb))

private theorem gap_pos (hg : ∀ i < m, 0 ≤ g i) (hb : b ≤ m) (a : ℕ) :
    0 ≤ ∑ i ∈ Ico a b, g i :=
  sum_nonneg fun i hi => hg i ((mem_Ico.mp hi).2.trans_le hb)

private theorem sum_le_size (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1)
    (hs : V ⊆ W) (hb : b ≤ m) (a : ℕ) :
    (∑ x ∈ V, ∏ i ∈ Ico a b, w x i) ≤ (V.card : ℝ) := by
  calc
    _ ≤ ∑ _x ∈ V, (1 : ℝ) := sum_le_sum fun x hx => prod_le_one₀
      (fun i hi => (hw x (hs hx) i ((mem_Ico.mp hi).2.trans_le hb)).1.le)
      (fun i hi => (hw x (hs hx) i ((mem_Ico.mp hi).2.trans_le hb)).2)
    _ = _ := by simp

private theorem card_cap [Fintype Α] [Nonempty Α]
    (hA : Real.log (Fintype.card Α) ≤ H) (hs : Separated c a b V) :
    (V.card : ℝ) ≤ Real.exp (H * ((b-a : ℕ) : ℝ)) := by
  let f : Ω → (↥(Ico a b) → Α) := fun x i => c x i
  have hinj : Set.InjOn f (↑V : Set Ω) := fun x hx y hy he =>
    hs x hx y hy (fun i hi => congrFun he ⟨i, hi⟩)
  have hc := card_le_univ (V.image f)
  rw [card_image_of_injOn hinj, Fintype.card_fun,
    Fintype.card_coe, Nat.card_Ico] at hc
  apply (Nat.cast_le.mpr hc : (V.card : ℝ) ≤ ↑(Fintype.card Α ^ (b-a))).trans
  rw [Nat.cast_pow]
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- Bounds fixed before the first step. The rate may decrease to t. -/
private structure Small (H t θ δ : ℝ) : Prop where
  height : 0 < H
  floor : 0 < t
  pos : 0 < δ
  overlap : δ ≤ θ
  save : 2*δ ≤ θ*t
  short : 2*θ*H ≤ t - 2*δ

private theorem small_exists (hH : 0 < H) (ht : 0 < t) :
    ∃ θ δ : ℝ, Small H t θ δ := by
  let θ := t / (4*H)
  have hθ : 0 < θ := by unfold θ; positivity
  let δ := min θ (min (θ*t/2) (t/4))
  have h : δ ≤ θ ∧ δ ≤ θ*t/2 ∧ δ ≤ t/4 :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨θ, δ, hH, ht, by unfold δ; positivity, h.1, by linarith [h.2.1], ?_⟩
  have he : θ * (4*H) = t := div_mul_cancel₀ _ (by positivity)
  linarith [h.2.2]

private theorem Small.two (s : Small H t θ δ) : 2*δ ≤ t := by
  have hθ := s.pos.trans_le s.overlap
  have hh := s.height
  linarith [s.short, show 0 ≤ 2*θ*H by positivity]

private theorem Small.dichotomy (s : Small H t θ δ) (hr : t ≤ r)
    {p q n : ℝ} (hn : 0 ≤ n) (overlap : p+q ≤ n + δ*n) :
    r*p ≤ (r-2*δ)*n ∨ H*q ≤ (r-2*δ)*n := by
  by_cases hs : θ*n ≤ n-p
  · left
    have hp := mul_le_mul_of_nonneg_right s.save hn
    have hq := mul_le_mul_of_nonneg_left hs (s.floor.le.trans hr)
    have ht := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (s.pos.le.trans s.overlap) hn)
    linarith
  right
  have hq : q ≤ 2*θ*n := by linarith [mul_le_mul_of_nonneg_right s.overlap hn]
  have hh := mul_le_mul_of_nonneg_left hq s.height.le
  have ht := mul_le_mul_of_nonneg_right s.short hn
  linarith [mul_le_mul_of_nonneg_right hr hn]

private theorem cut_bound [Fintype Α] [Nonempty Α]
    (hA : Real.log (Fintype.card Α) ≤ H) (s : Small H t θ δ) (hr : t ≤ r)
    (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1) (hg : ∀ i < m, 0 ≤ g i)
    (flat : Flat W c w m g r z C) (hb : b ≤ m)
    (hs : V ⊆ W) (past : ∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y)
    (cuts : Cuts V c a b δ) :
    (∑ x ∈ V, ∏ i ∈ Ico a b, w x i) ≤
      Real.exp (C + (r-2*δ) * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i) := by
  obtain ⟨u, v, hau, huv, hvb, overlap, first, last⟩ := cuts
  have hav := hau.trans huv
  have he : ((v-a : ℕ) : ℝ) + ((b-u : ℕ) : ℝ) =
      ((b-a : ℕ) : ℝ) + ((v-u : ℕ) : ℝ) := by
    exact_mod_cast (show v-a + (b-u) = b-a + (v-u) by omega)
  rcases s.dichotomy hr (Nat.cast_nonneg (b-a))
    (he.le.trans (add_le_add le_rfl overlap)) with hfirst|hlast
  · refine le_trans ?_ ((flat a v hav (hvb.trans hb) V hs past first).trans ?_)
    · refine sum_le_sum fun x hx => ?_
      rw [← prod_Ico_consecutive _ hav hvb]
      exact mul_le_of_le_one_right
        (prod_nonneg fun i hi => (hw x (hs hx) i ((mem_Ico.mp hi).2.trans_le
          (hvb.trans hb))).1.le)
        (prod_le_one₀ (fun i hi => (hw x (hs hx) i ((mem_Ico.mp hi).2.trans_le hb)).1.le)
          (fun i hi => (hw x (hs hx) i ((mem_Ico.mp hi).2.trans_le hb)).2))
    exact Real.exp_le_exp.mpr (add_le_add (add_le_add le_rfl hfirst)
      (mul_le_mul_of_nonneg_left (gap_mono hg hb hvb a) hz))
  · exact (sum_le_size hw hs hb a).trans ((card_cap hA last).trans (Real.exp_le_exp.mpr
      (hlast.trans ((le_add_of_nonneg_left hC).trans
        (le_add_of_nonneg_right (mul_nonneg hz (gap_pos hg hb a)))))))

private theorem island_bound [Fintype Α] [Nonempty Α]
    (hA : Real.log (Fintype.card Α) ≤ H) (s : Small H t θ δ) (hr : t ≤ r)
    (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1) (hg : ∀ i < m, 0 ≤ g i)
    (flat : Flat W c w m g r z C) (hb : b ≤ m)
    (h : Dense W c w a b δ ∨ Split W c a b δ) :
    LocalBound W c w a b
      (Real.exp (C + (r-δ) * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i)) := by
  intro V hs past sep
  rcases h with dense|splitter
  · apply (dense V hs past sep).trans
    have hδ : δ ≤ r-δ := by linarith [s.two]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans
      ((le_add_of_nonneg_left hC).trans
        (le_add_of_nonneg_right (mul_nonneg hz (gap_pos hg hb a)))))
  rcases V.eq_empty_or_nonempty with he|hv
  · rw [he, sum_empty]
    exact (Real.exp_pos _).le
  obtain ⟨tag, size, cut⟩ := splitter V hs hv past sep
  let B := C + (r-2*δ) * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i
  have hf (k : ℕ) (hk : k ∈ V.image tag) :
      (∑ x ∈ V with tag x = k, ∏ i ∈ Ico a b, w x i) ≤ Real.exp B := by
    have hsub : V.filter (fun x => tag x = k) ⊆ V := filter_subset _ _
    exact cut_bound hA s hr hz hC hw hg flat hb (hsub.trans hs)
      (fun x hx y hy => past x (hsub hx) y (hsub hy)) (cut k hk)
  rw [← sum_fiberwise_of_maps_to
    (show ∀ x ∈ V, tag x ∈ V.image tag from fun x hx => mem_image_of_mem _ hx)]
  apply (sum_le_sum hf).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right size (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (le_of_eq (by unfold B; ring))

/-- Between disjoint good intervals the original bound is used. The
fixed losses at the two ends of each good interval cost at most half
its gain once the minimum length is large enough. -/
private theorem join_aux (h : ℕ → ℝ)
    (family : Finset (ℕ × ℕ))
    (inside : ∀ I ∈ family, a ≤ I.1 ∧ I.2 ≤ b)
    (disj : (family : Set (ℕ × ℕ)).PairwiseDisjoint (fun I => Ico I.1 I.2))
    (basic : ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b → (∑ k ∈ Ico i j, h k) ≤ C)
    (good : ∀ I ∈ family, I.1 < I.2 ∧ 4*C ≤ δ * ((I.2-I.1 : ℕ) : ℝ) ∧
      (∑ k ∈ Ico I.1 I.2, h k) ≤ C - δ * ((I.2-I.1 : ℕ) : ℝ))
    (hab : a ≤ b) :
    (∑ k ∈ Ico a b, h k) ≤ C - (δ/2) * ∑ I ∈ family, ((I.2-I.1 : ℕ) : ℝ) := by
  induction family using Finset.strongInductionOn generalizing b with
  | _ family ih =>
    rcases family.eq_empty_or_nonempty with he|hne
    · simpa [he] using basic a b le_rfl hab le_rfl
    obtain ⟨I, hI, hmax⟩ := exists_max_image family Prod.fst hne
    obtain ⟨hai, hib⟩ := inside I hI
    obtain ⟨hii, pay, gain⟩ := good I hI
    have hs : family.erase I ⊆ family := erase_subset _ _
    have before : ∀ J ∈ family.erase I, a ≤ J.1 ∧ J.2 ≤ I.1 := by
      intro J hJ
      obtain ⟨hne, hj⟩ := mem_erase.mp hJ
      refine ⟨(inside J hj).1, le_of_not_gt ?_⟩
      intro hlt
      exact disjoint_left.mp (disj hj hI hne)
        (mem_Ico.mpr ⟨hmax J hj, hlt⟩) (mem_Ico.mpr ⟨le_rfl, hii⟩)

    have prior := ih (family.erase I) (erase_ssubset hI) (b := I.1) before
      (fun _ hx _ hy => disj (hs hx) (hs hy))
      (fun i j hi hij hj => basic i j hi hij (hj.trans (hii.le.trans hib)))
      (fun J hJ => good J (hs hJ)) hai
    have tail := basic I.2 b (hai.trans hii.le) hib le_rfl
    rw [← sum_Ico_consecutive h (hai.trans hii.le) hib,
      ← sum_Ico_consecutive h hai hii.le, ← sum_erase_add family _ hI]
    linarith only [prior, tail, pay, gain]

private theorem join (h : ℕ → ℝ) (hδ : 0 < δ)
    (hL : 0 < L) (hpay : 4*C ≤ δ * L) (cover : Cover family a b L ρ)
    (basic : ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b → (∑ k ∈ Ico i j, h k) ≤ C)
    (good : ∀ I ∈ family, I.1 < I.2 →
      (∑ k ∈ Ico I.1 I.2, h k) ≤ C - δ * ((I.2-I.1 : ℕ) : ℝ))
    (hab : a ≤ b) :
    (∑ k ∈ Ico a b, h k) ≤ C - (δ/2 * ρ) * ((b-a : ℕ) : ℝ) := by
  refine (join_aux (δ := δ) h family cover.inside cover.disjoint basic ?_ hab).trans ?_
  · intro I hI
    have hlen := cover.length I hI
    have hlt : I.1 < I.2 := by omega
    exact ⟨hlt, hpay.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) hδ.le),
      good I hI hlt⟩
  rw [mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left cover.total (by positivity)) C

/-- Before a fixed rank all weights can be set to one. The resulting
log increments over the interval describe the local sum itself. -/
noncomputable def reset (w : Ω → ℕ → ℝ) (a : ℕ) (x : Ω) (i : ℕ) : ℝ :=
  if i < a then 1 else w x i

private theorem reset_valid (a : ℕ) {x : Ω}
    (h : 0 < w x i ∧ w x i ≤ 1) :
    0 < reset w a x i ∧ reset w a x i ≤ 1 := by
  by_cases hi : i < a
  · simp [reset, hi]
  simpa [reset, hi] using h

private theorem reset_prod (w : Ω → ℕ → ℝ) (x : Ω) (ha : a ≤ i) (j : ℕ) :
    (∏ k ∈ Ico i j, reset w a x k) = ∏ k ∈ Ico i j, w x k :=
  prod_congr rfl fun _ hk => ite_eq_right (not_lt_of_ge (ha.trans (mem_Ico.mp hk).1))

private theorem local_marks {X : ℝ}
    (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1)
    (hs : V ⊆ W) (hv : V.Nonempty) (hai : a ≤ i) (hij : i ≤ j) (hjm : j ≤ m)
    (bound : LocalBound W c w i j (Real.exp X)) :
    ∑ k ∈ Ico i j, mark V c (reset w a) k ≤ X := by
  apply mark_le_of_weight hv
    (fun x hx k hk => reset_valid a (hw x (hs hx) k (hk.trans_le hjm))) hij
  intro U hu past sep
  exact (le_of_eq (sum_congr rfl (fun x _ => reset_prod w x hai j))).trans
    (bound U (hu.trans hs) past sep)

private theorem local_of_marks {X : ℝ}
    (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1)
    (hab : a ≤ b) (hb : b ≤ m)
    (bound : ∀ V : Finset Ω, V ⊆ W → V.Nonempty →
      (∑ i ∈ Ico a b, mark V c (reset w a) i) ≤ X) :
    LocalBound W c w a b (Real.exp X) := by
  intro V hs past sep
  rcases V.eq_empty_or_nonempty with he|hv
  · rw [he, sum_empty]
    exact (Real.exp_pos _).le
  have ones (x : Ω) : (∏ i ∈ range a, reset w a x i) = 1 :=
    prod_eq_one fun _ hi => ite_eq_left (mem_range.mp hi)
  have small : partition V c (reset w a) a ≤ 1 := by
    apply partition_le
    intro U hu hsep
    have hcard : U.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      hsep x hx y hy (past x (hu hx) y (hu hy))
    simpa [ones] using (show (U.card : ℝ) ≤ 1 from by exact_mod_cast hcard)

  have pos (i : ℕ) (hi : i ≤ m) : 0 < partition V c (reset w a) i :=
    partition_pos c hv fun x hx j hj =>
      (reset_valid a (hw x (hs hx) j (hj.trans_le hi))).1
  have hsep : Separated c 0 b V := fun x hx y hy h =>
    sep x hx y hy fun i hi => h i (mem_Ico.mpr ⟨i.zero_le, (mem_Ico.mp hi).2⟩)
  have costs (x : Ω) : (∏ i ∈ range b, reset w a x i) =
      ∏ i ∈ Ico a b, w x i := by
    rw [← prod_range_mul_prod_Ico _ hab, ones, one_mul, reset_prod w x le_rfl]
  simp_rw [← costs]
  apply (le_partition Subset.rfl hsep _).trans
  have h := bound V hs hv
  rw [sum_mark _ _ _ hab] at h
  exact (Real.log_le_iff_le_exp (pos b hb)).mp
    (by linarith [Real.log_nonpos (pos a (hab.trans hb)).le small])

private theorem debit_sum (h g : ℕ → ℝ) (r z : ℝ) (a b : ℕ) :
    (∑ i ∈ Ico a b, (h i - r - z * g i)) =
      (∑ i ∈ Ico a b, h i) - r * ((b-a : ℕ) : ℝ) - z * ∑ i ∈ Ico a b, g i := by
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
    mul_comm _ r, mul_sum]

private theorem improve_large [Fintype Α] [Nonempty Α]
    (hA : Real.log (Fintype.card Α) ≤ H) (s : Small H t θ δ) (hr : t ≤ r)
    (hz : 0 ≤ z) (hC : 0 ≤ C) (hL : 0 < L) (hpay : 4*C ≤ δ * L)
    (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1) (hg : ∀ i < m, 0 ≤ g i)
    (flat : Flat W c w m g r z C) (hab : a ≤ b) (hb : b ≤ m)
    (cover : Cover family a b L ρ)
    (hgood : ∀ I ∈ family, Dense W c w I.1 I.2 δ ∨ Split W c I.1 I.2 δ) :
    LocalBound W c w a b
      (Real.exp (C + (r-δ/2*ρ) * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i)) := by
  apply local_of_marks hw hab hb
  intro V hs hv
  let h := mark V c (reset w a)
  let f := fun k => h k - r - z * g k
  have basic (i j : ℕ) (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) :
      (∑ k ∈ Ico i j, f k) ≤ C := by
    have hm := local_marks hw hs hv hai hij (hjb.trans hb)
      (flat i j hij (hjb.trans hb))
    unfold f h
    rw [debit_sum]
    linarith
  have good (I : ℕ × ℕ) (hI : I ∈ family) (hlt : I.1 < I.2) :
      (∑ k ∈ Ico I.1 I.2, f k) ≤ C - δ * ((I.2-I.1 : ℕ) : ℝ) := by
    obtain ⟨hai, hjb⟩ := cover.inside I hI
    have hm := local_marks hw hs hv hai hlt.le (hjb.trans hb)
      (island_bound hA s hr hz hC hw hg flat (hjb.trans hb) (hgood I hI))
    unfold f h
    rw [debit_sum]
    linarith
  have total := join f s.pos hL hpay cover basic good hab
  unfold f h at total
  rw [debit_sum] at total
  linarith

private theorem improve [Fintype Α] [Nonempty Α] {d : ℝ}
    (hA : Real.log (Fintype.card Α) ≤ H) (s : Small H t θ δ) (hr : t ≤ r)
    (hd : d ≤ t) (hd' : d ≤ δ/2*ρ)
    (hz : 0 < z) (hC : 0 ≤ C) (hL : 0 < L) (hpay : 4*C ≤ δ * L)
    (hw : ∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1) (hg : ∀ i < m, 0 ≤ g i)
    (flat : Flat W c w m g r z C) (decomp : Decomposes W c w m g δ (H/z) ρ L N) :
    Flat W c w m g (r-d) z (C + H*N) := by
  intro a b hab hb
  have hH := s.height
  have hn : 0 ≤ ((b-a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr' := sub_nonneg.mpr (hd.trans hr)
  have hbasic (bound : H * ((b-a : ℕ) : ℝ) ≤
      C + H*N + (r-d) * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i) :
      LocalBound W c w a b
        (Real.exp (C + H*N + (r-d) * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i)) := by
    intro V hs _ sep
    exact (sum_le_size hw hs hb a).trans
      ((card_cap hA sep).trans (Real.exp_le_exp.mpr bound))
  by_cases hsize : N ≤ b-a
  · by_cases budget : (∑ i ∈ Ico a b, g i) ≤ H/z * ((b-a : ℕ) : ℝ)
    · obtain ⟨family, cover, good⟩ := decomp a b hab hb hsize budget
      intro V hs past sep
      apply (improve_large hA s hr hz.le hC hL hpay hw hg flat hab hb cover good
        V hs past sep).trans
      exact Real.exp_le_exp.mpr (add_le_add (add_le_add
        (le_add_of_nonneg_right (by positivity))
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hd' r) hn)) le_rfl)
    · apply hbasic
      have hv := le_of_not_ge budget
      rw [div_mul_eq_mul_div, div_le_iff₀ hz, mul_comm _ z] at hv
      exact hv.trans (le_add_of_nonneg_left (by positivity))
  · apply hbasic
    have hsmall : ((b-a : ℕ) : ℝ) ≤ N := by exact_mod_cast le_of_not_ge hsize
    have hg' := gap_pos hg hb a
    exact (mul_le_mul_of_nonneg_left hsmall hH.le).trans
      ((le_add_of_nonneg_left hC).trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))))

private theorem iteration (Α : Type*) [Fintype Α] [Nonempty Α] {d : ℝ}
    (hA : Real.log (Fintype.card Α) ≤ H) (s : Small H t θ δ)
    (hd0 : 0 ≤ d) (hd : d ≤ t) (hd' : d ≤ δ/2*ρ)
    (hz : 0 < z) (N : ℕ → ℕ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
        {m : ℕ} {g : ℕ → ℝ},
        (∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1) → (∀ i < m, 0 ≤ g i) →
        (∀ L : ℕ, 0 < L → Decomposes W c w m g δ (H/z) ρ L (N L)) →
        Flat W c w m g (max t (H-k*d)) z C := by
  have hH := s.height
  have hδ := s.pos
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro Ω W c w m g hw hg _ a b _ hb V hs _ sep
    apply (sum_le_size hw hs hb a).trans
    apply (card_cap hA sep).trans
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg hz.le (gap_pos hg hb a))))
  | succ k ih =>
    obtain ⟨C, hC, est⟩ := ih
    obtain ⟨L, hL'⟩ := exists_nat_gt (4*C/δ)
    have hL : 0 < L := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hL')
    have pay : 4*C ≤ δ*L := by
      rw [mul_comm δ]
      exact ((div_lt_iff₀ hδ).mp hL').le
    refine ⟨C + H * (N L), by positivity, ?_⟩
    intro Ω W c w m g hw hg dec a b hab hb V hs past sep
    have hh := improve hA s (le_max_left t (H-k*d)) hd hd' hz hC hL pay hw hg
      (est hw hg dec) (dec L hL)
    apply (hh a b hab hb V hs past sep).trans
    apply Real.exp_le_exp.mpr
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _))) le_rfl
    rw [sub_le_iff_le_add, max_le_iff, Nat.cast_succ]
    constructor
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right hd0)
    · have he : H-k*d = H-(k+1)*d + d := by ring
      exact he.le.trans (add_le_add (le_max_right _ _) le_rfl)

/-- Uniform subexponential growth at any fixed mean gap budget. The
covering proportion can be arbitrarily small but is chosen before the
minimum lengths used in the finite iteration. -/
theorem partition_bound (Α : Type*) [Fintype Α] [Nonempty Α] {ε G : ℝ}
    (hε : 0 < ε) (hG : 0 ≤ G) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ ρ : ℝ, 0 < ρ → ∀ N : ℕ → ℕ,
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {Ω : Type*} (W : Finset Ω) (c : Ω → ℕ → Α)
        (w : Ω → ℕ → ℝ) (g : ℕ → ℝ),
        (∀ x ∈ W, ∀ i < m, 0 < w x i ∧ w x i ≤ 1) → (∀ i < m, 0 ≤ g i) →
        (∑ i ∈ range m, g i) ≤ G*m →
        (∀ L : ℕ, 0 < L → Decomposes W c w m g δ K ρ L (N L)) →
        partition W c w m ≤ Real.exp (ε*m) := by
  let H := 1 + Real.log (Fintype.card Α)
  let t := ε/4
  let z := t/(G+1)
  have hH : 0 < H := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_natCast_nonneg _)
  have hA : Real.log (Fintype.card Α) ≤ H := le_add_of_nonneg_left zero_le_one
  have ht : 0 < t := by unfold t; positivity
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨θ, δ, small⟩ := small_exists hH ht
  have hδ := small.pos
  refine ⟨δ, H/z, hδ, by positivity, ?_⟩
  intro ρ hρ N
  let d := min t (δ/2*ρ)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (H/d)
  have hrate : max t (H-k*d) = t := max_eq_left (by linarith [(div_lt_iff₀ hd).mp hk])
  obtain ⟨C, hC, uniform⟩ := iteration Α hA small hd.le (min_le_left _ _)
    (min_le_right _ _) hz N k
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C/t)
  refine ⟨m₀, ?_⟩
  intro m hm Ω W c w g hw hg budget dec
  have flat := uniform hw hg dec
  rw [hrate] at flat
  apply partition_le
  intro V hs sep
  have est := flat 0 m (Nat.zero_le m) le_rfl V hs
    (fun _ _ _ _ => by simp [Agrees]) sep
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at est
  apply est.trans
  apply Real.exp_le_exp.mpr
  have hc : C ≤ t*m := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp (hm₀.le.trans (Nat.cast_le.mpr hm))
  have hzG : z*G ≤ t := by
    have h : z * (G+1) = t := div_mul_cancel₀ _ (by positivity)
    linarith
  have hcost := mul_le_mul_of_nonneg_left budget hz.le
  have hpay := mul_le_mul_of_nonneg_right hzG (Nat.cast_nonneg (α := ℝ) m)
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have htm : t * (m : ℝ) = ε*m/4 := by unfold t; ring
  linarith only [hc, hcost, hpay, htm, mul_nonneg hε.le hm0]

end Erdos1110.Island

end IslandBootstrap
