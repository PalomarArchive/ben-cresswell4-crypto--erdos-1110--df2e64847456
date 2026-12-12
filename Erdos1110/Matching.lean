module

public import Erdos1110.Profiles
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

section CentresDrift

/-!
# One transition per wing per slot

Use the common horizon `T = ⌈log m⌉₊`. The terminal scales lie in
`[T-C,T]`, so the last slots can simply be empty. The menus have at
least one unit of elapsed drift per step. Slots are right-closed.
-/

namespace Erdos1110

open Finset
noncomputable section

/-- Real drift times with a common bounded terminal padding. -/
structure Drift (n T C : ℕ) where
  time : ℕ → ℝ
  initial : time 0 = 0
  lower : ∀ j < n, time j + 1 ≤ time (j + 1)
  upper : ∀ j < n, time (j + 1) ≤ time j + C
  terminal : time n ≤ T
  padding : (T : ℝ) ≤ time n + C

namespace Drift

variable {n T C i j t : ℕ} (u : Drift n T C)

def slot (j : ℕ) : ℕ := ⌈u.time (j + 1)⌉₊ - 1

/-- The number of transitions completed by time t. -/
def cut (t : ℕ) : ℕ := ((range n).filter fun j => u.slot j < t).card

theorem mono (h : i ≤ j) (hj : j ≤ n) : u.time i ≤ u.time j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (by linarith [u.lower j hj])

theorem step_pos (hj : j < n) : 0 < u.time (j + 1) := by
  have h := u.mono (Nat.zero_le j) hj.le
  rw [u.initial] at h
  linarith [u.lower j hj]

theorem ceil_eq (hj : j < n) : ⌈u.time (j + 1)⌉₊ = u.slot j + 1 := by
  have h : 0 < ⌈u.time (j + 1)⌉₊ := Nat.ceil_pos.mpr (u.step_pos hj)
  unfold slot
  omega

theorem slot_interval (hj : j < n) :
    (u.slot j : ℝ) < u.time (j + 1) ∧ u.time (j + 1) ≤ u.slot j + 1 := by
  constructor
  · rw [← Nat.lt_ceil, u.ceil_eq hj]
    exact Nat.lt_succ_self _
  · have h := Nat.le_ceil (u.time (j + 1))
    rw [u.ceil_eq hj, Nat.cast_add, Nat.cast_one] at h
    exact h

theorem slot_lt_iff (hj : j < n) : u.slot j < t ↔ u.time (j + 1) ≤ t := by
  rw [← Nat.ceil_le, u.ceil_eq hj]
  exact Iff.rfl

theorem slot_lt (hj : j < n) : u.slot j < T :=
  (u.slot_lt_iff hj).mpr ((u.mono hj le_rfl).trans u.terminal)

theorem slot_strict (h : i < j) (hj : j < n) : u.slot i < u.slot j := by
  have hh := (u.slot_interval (h.trans hj)).1
  have hi := u.mono h hj.le
  have he := (u.slot_interval hj).2
  exact_mod_cast (show (u.slot i : ℝ) < u.slot j by linarith [u.lower j hj])

theorem slot_injective (hi : i < n) (hj : j < n) (h : u.slot i = u.slot j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact ((u.slot_strict h' hj).ne h).elim
  · exact h'
  · exact ((u.slot_strict h' hi).ne h.symm).elim

theorem capacity (t : ℕ) : ((range n).filter fun j => u.slot j = t).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  exact u.slot_injective (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem cut_le (t : ℕ) : u.cut t ≤ n := by
  simpa [cut] using (card_filter_le (range n) (fun j => u.slot j < t))

theorem lt_cut_iff (hi : i < n) : i < u.cut t ↔ u.slot i < t := by
  constructor
  · intro h
    by_contra! h'
    have hsub : (range n).filter (fun j => u.slot j < t) ⊆ range i := by
      intro j hj
      obtain ⟨hj, ht⟩ := mem_filter.mp hj
      rw [mem_range] at hj ⊢
      by_contra! hij
      rcases hij.eq_or_lt with rfl | hij
      · exact h'.not_gt ht
      · exact h'.not_gt ((u.slot_strict hij hj).trans ht)
    exact h.not_ge ((card_le_card hsub).trans_eq (card_range i))
  · intro h
    have hsub : range (i + 1) ⊆ (range n).filter (fun j => u.slot j < t) := by
      intro j hj
      have hji := Nat.le_of_lt_succ (mem_range.mp hj)
      refine mem_filter.mpr ⟨mem_range.mpr (hji.trans_lt hi), ?_⟩
      rcases hji.eq_or_lt with rfl | hj'
      · exact h
      · exact (u.slot_strict hj' hi).trans h
    exact (card_range _).symm.trans_le (card_le_card hsub)

theorem cut_mono : Monotone u.cut := by
  intro i j hij
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, ((mem_filter.mp ha).2).trans_le hij⟩

@[simp] theorem cut_zero : u.cut 0 = 0 := by simp [cut]

@[simp] theorem cut_top : u.cut T = n := by
  unfold cut
  rw [filter_true_of_mem (fun _ h => u.slot_lt (mem_range.mp h)), card_range]

theorem cut_interval (ht : t ≤ T) :
    u.time (u.cut t) ≤ t ∧ (t : ℝ) ≤ u.time (u.cut t) + C := by
  have hn := u.cut_le t
  constructor
  · cases hc : u.cut t with
    | zero => rw [u.initial]; positivity
    | succ j =>
      have hj : j < n := by omega
      exact (u.slot_lt_iff hj).mp ((u.lt_cut_iff hj).mp (by omega))
  · rcases hn.eq_or_lt with he | hi
    · rw [he]
      exact (Nat.cast_le.mpr ht).trans u.padding
    have hslot : t ≤ u.slot (u.cut t) := le_of_not_gt fun h =>
      (Nat.lt_irrefl _) ((u.lt_cut_iff hi).mpr h)
    exact (Nat.cast_le.mpr hslot).trans
      ((u.slot_interval hi).1.le.trans (u.upper _ hi))

/-- The two endpoint maps mark the transitions leaving and entering
a bad state. Both send the right endpoint to the common horizon. -/
def endpoint (r j : ℕ) : ℕ := if j < n then u.slot (j - r) else T

@[simp] theorem endpoint_top (r : ℕ) : u.endpoint r n = T := by simp [endpoint]

theorem endpoint_mono (r : ℕ) : Monotone (u.endpoint r) := by
  intro i j hij
  unfold endpoint
  by_cases hj : j < n
  · rw [ite_eq_left (hij.trans_lt hj), ite_eq_left hj]
    rcases (Nat.sub_le_sub_right hij r).eq_or_lt with he | he
    · rw [he]
    · exact (u.slot_strict he (by omega)).le
  · rw [ite_eq_right hj]
    split
    · exact (u.slot_lt (by omega)).le
    · exact le_rfl

theorem endpoint_interval {r : ℕ} (hr : r ≤ 1) (hj : j ≤ n) :
    (u.endpoint r j : ℝ) ≤ u.time j + C ∧ u.time j ≤ u.endpoint r j + 1 := by
  rcases hj.eq_or_lt with he | hj
  · rw [he, u.endpoint_top]
    exact ⟨u.padding, by linarith [u.terminal]⟩
  rw [endpoint, ite_eq_left hj]
  have h := u.slot_interval (show j - r < n by omega)
  have h₁ := u.mono (Nat.sub_le j r) hj.le
  have h₂ := u.mono (i := j) (j := j - r + 1) (by omega) (by omega)
  exact ⟨h.1.le.trans ((u.upper _ (by omega)).trans (add_le_add_left h₁ _)),
    h₂.trans h.2⟩

theorem endpoint_start {r : ℕ} (hr : r ≤ 1) : u.endpoint r 0 ≤ C := by
  have h := (u.endpoint_interval hr (Nat.zero_le _)).1
  rw [u.initial, zero_add] at h
  exact_mod_cast h

theorem endpoint_step {r : ℕ} (hr : r ≤ 1) (hj : j < n) :
    u.endpoint r j ≤ u.endpoint r (j + 1) ∧
      u.endpoint r (j + 1) ≤ u.endpoint r j + (2 * C + 1) := by
  refine ⟨u.endpoint_mono r (Nat.le_succ _), ?_⟩
  have h := (u.endpoint_interval hr hj.le).2
  have h' := (u.endpoint_interval hr (show j + 1 ≤ n from hj)).1
  exact_mod_cast (show (u.endpoint r (j + 1) : ℝ) ≤ u.endpoint r j + (2 * (C : ℝ) + 1)
    by linarith [u.upper j hj])

theorem terminal_slot {j : ℕ} (hj : j + 1 = n) : T - u.slot j ≤ 2 * C + 1 := by
  have hi : j < n := by omega
  have h := u.endpoint_step (r := 0) (by decide) hi
  rw [hj, u.endpoint_top, endpoint, ite_eq_left hi, Nat.sub_zero] at h
  omega

end Drift
end
end Erdos1110

end CentresDrift

section CentresMatched

/-!
# Physical drift on a bounded-ratio Fourier grid

The upper bound on the integer readings and the lower bound for the grid
size give the common horizon. No last-slot pile of transitions is needed.
-/

namespace Erdos1110
noncomputable section

def gridHorizon (m : ℕ) : ℕ := ⌈Real.log (m : ℝ)⌉₊

namespace GridWing

variable {w : GridWing} {j S m C : ℕ}

def elapsed (w : GridWing) (j : ℕ) : ℝ :=
  Real.log (w.R j : ℝ) - (j : ℝ) * Real.log (w.Q : ℝ)

@[simp] theorem elapsed_zero (w : GridWing) : w.elapsed 0 = 0 := by simp [elapsed, w.initial]

theorem elapsed_log (hj : j ≤ w.n) :
    w.elapsed j = Real.log ((w.R j : ℝ) / (w.Q : ℝ) ^ j) := by
  have h := w.posR j hj
  have hq := w.posQ
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, elapsed]

theorem exp_elapsed (hj : j ≤ w.n) :
    Real.exp (w.elapsed j) = (w.R j : ℝ) / (w.Q : ℝ) ^ j := by
  have h := w.posR j hj
  have hq := w.posQ
  rw [elapsed_log hj, Real.exp_log (by positivity)]

theorem elapsed_step (hj : j < w.n) (hP : 0 < w.P j) :
    w.elapsed (j + 1) = w.elapsed j + Real.log ((w.P j : ℝ) / w.Q) := by
  have h := w.posR j hj.le
  have hq := w.posQ
  unfold elapsed
  rw [w.step j hj, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  ring

private theorem one_le_log_three : 1 ≤ Real.log 3 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  have h' := Real.log_le_log (show (0 : ℝ) < (9 / 8) ^ 9 by norm_num)
    (show (9 / 8 : ℝ) ^ 9 ≤ 3 by norm_num)
  rw [Real.log_pow] at h'
  push_cast at h'
  linarith

theorem step_bounds (hj : j < w.n) (h₁ : 3 * w.Q ≤ w.P j) (h₂ : w.P j ≤ C) :
    w.elapsed j + 1 ≤ w.elapsed (j + 1) ∧ w.elapsed (j + 1) ≤ w.elapsed j + C := by
  have hQ := w.posQ
  have hP : 0 < w.P j := by omega
  have h : (3 : ℝ) ≤ (w.P j : ℝ) / w.Q := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < w.Q)]
    exact_mod_cast h₁
  have h' : (w.P j : ℝ) / w.Q ≤ C := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < w.Q)]
    exact_mod_cast h₂.trans (Nat.le_mul_of_pos_right _ hQ)
  rw [elapsed_step hj hP]
  have hlo := one_le_log_three.trans (Real.log_le_log (by norm_num) h)
  have hhi := (Real.log_le_self (by positivity)).trans h'
  constructor <;> linarith

/-- The terminal gap is bounded at both ends by the same grid constant.
Here `S` is the fixed comparison between the mesh and the physical drift. -/
theorem terminal_bounds (hm : 0 < m) (hS : 0 < S) (hC : S + 1 ≤ C)
    (hl : m * w.B ≤ S * w.R w.n) (hu : w.R w.n ≤ m * w.B) :
    w.elapsed w.n ≤ gridHorizon m ∧ (gridHorizon m : ℝ) ≤ w.elapsed w.n + C := by
  have hR := w.posR w.n le_rfl
  have hB : 0 < w.B := pow_pos w.posQ _
  have hratio : (w.R w.n : ℝ) / w.B ≤ m := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < w.B)]
    exact_mod_cast hu
  have hratio' : (m : ℝ) ≤ S * ((w.R w.n : ℝ) / w.B) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < w.B)]
    exact_mod_cast hl
  have he : w.elapsed w.n = Real.log ((w.R w.n : ℝ) / w.B) := by
    rw [elapsed_log le_rfl, B, Nat.cast_pow]
  rw [he]
  constructor
  · exact (Real.log_le_log (by positivity) hratio).trans (Nat.le_ceil _)
  · have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hpad := Nat.ceil_lt_add_one (Real.log_nonneg hm')
    have ht := Real.log_le_log (by positivity) hratio'
    rw [Real.log_mul (by positivity) (by positivity)] at ht
    have hS' := Real.log_le_self (Nat.cast_nonneg S)
    have hC' : (S : ℝ) + 1 ≤ C := by exact_mod_cast hC
    unfold gridHorizon
    linarith

def drift (w : GridWing) (m C : ℕ) (hm : 0 < m) (hS : 0 < S) (hC : S + 1 ≤ C)
    (hl : m * w.B ≤ S * w.R w.n) (hu : w.R w.n ≤ m * w.B)
    (h₁ : ∀ j < w.n, 3 * w.Q ≤ w.P j) (h₂ : ∀ j < w.n, w.P j ≤ C) :
    Drift w.n (gridHorizon m) C where
  time := w.elapsed
  initial := w.elapsed_zero
  lower j hj := (step_bounds hj (h₁ j hj) (h₂ j hj)).1
  upper j hj := (step_bounds hj (h₁ j hj) (h₂ j hj)).2
  terminal := (terminal_bounds hm hS hC hl hu).1
  padding := (terminal_bounds hm hS hC hl hu).2

end GridWing

/-- The support inequality from matched scales supplies the upper drift
bound for both wings. The extra positive factors can be discarded. -/
theorem matched_terminal_bounds {B₁ B₂ R₁ R₂ Q₁ Q₂ m Y : ℕ} (hb : 0 < B₁) (hc : 0 < B₂)
    (hY : B₂ * (R₁ * (Q₁ + 1)) + B₁ * (R₂ * (Q₂ + 1)) ≤ Y)
    (hM : Y < B₁ * B₂ * m) : R₁ ≤ m * B₁ ∧ R₂ ≤ m * B₂ := by
  have h := hY.trans hM.le
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hc
    calc
      _ ≤ B₂ * (R₁ * (Q₁ + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ B₁ * B₂ * m := (Nat.le_add_right _ _).trans h
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hb
    calc
      _ ≤ B₁ * (R₂ * (Q₂ + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ B₁ * B₂ * m := (Nat.le_add_left _ _).trans h
      _ = _ := by ring

end
end Erdos1110

end CentresMatched

section CentresWord

/-!
# The correction alphabet and exact recovery

Each transition has a unique slot on its own wing. A slot records a pair
of bounded integers. Reading back all slots therefore recovers all
corrections. With the two endpoint tags this determines a grid frequency.
-/

namespace Erdos1110

open Inverse
noncomputable section

/-- Signed slot letters, with zero as the quiet symbol. -/
@[ext] structure SlotLetter (D : ℕ) where
  val : ℤ
  bound : |val| ≤ D
  deriving DecidableEq

namespace SlotLetter

variable {D : ℕ}

instance : Zero (SlotLetter D) := ⟨⟨0, by simp⟩⟩

@[simp] theorem val_zero : (0 : SlotLetter D).val = 0 := rfl

@[simp] theorem val_eq_zero (a : SlotLetter D) : a.val = 0 ↔ a = 0 :=
  ⟨fun h => SlotLetter.ext h, fun h => by rw [h, val_zero]⟩

instance : Fintype (SlotLetter D) :=
  Fintype.ofInjective (fun a : SlotLetter D => letter D a.val) fun a b h =>
    SlotLetter.ext (eq_of_letter a.bound b.bound h)

end SlotLetter

theorem Drift.cut_slot {n T C i : ℕ} (d : Drift n T C) (hi : i < n) :
    d.cut (d.slot i) = i := by
  apply le_antisymm
  · exact le_of_not_gt fun h => (Nat.lt_irrefl _) ((d.lt_cut_iff hi).mp h)
  · by_contra! h
    exact (Nat.lt_irrefl _) ((d.lt_cut_iff (h.trans hi)).mpr (d.slot_strict h hi))

namespace Inverse.GridPath

variable {w v : GridWing} {m B B' D E T C S S' : ℕ}
variable {x y : ZMod m × ZMod B} {x' y' : ZMod m × ZMod B'}
variable (p : GridPath w m B x) (q : GridPath v m B' x')
variable (d : Drift w.n T C) (e : Drift v.n T C)
variable (hD : ∀ i < w.n, w.P i + w.Q ≤ D) (hE : ∀ i < v.n, v.P i + v.Q ≤ E)

/-- At time t the next transition carries a digit if it lands in slot t. -/
def digit (t : ℕ) : SlotLetter D :=
  if h : d.cut t < w.n ∧ d.slot (d.cut t) = t then
    ⟨p.corr (d.cut t), p.corr_bound hD _ h.1⟩ else 0

theorem digit_at {i : ℕ} (hi : i < w.n) :
    (p.digit d hD (d.slot i)).val = p.corr i := by
  have h : d.cut (d.slot i) < w.n ∧ d.slot (d.cut (d.slot i)) = d.slot i := by
    rw [d.cut_slot hi]
    exact ⟨hi, rfl⟩
  rw [digit, dite_eq_left h]
  exact congrArg _ (d.cut_slot hi)

theorem digit_ne_iff {t : ℕ} :
    p.digit d hD t ≠ 0 ↔ ∃ i < w.n, p.corr i ≠ 0 ∧ d.slot i = t := by
  constructor
  · intro h
    unfold digit at h
    split at h
    · rename_i hi
      refine ⟨_, hi.1, ?_, hi.2⟩
      intro he
      exact h (SlotLetter.ext he)
    · exact (h rfl).elim
  · rintro ⟨i, hi, hn, rfl⟩ h
    exact hn ((p.digit_at d hD hi).symm.trans ((SlotLetter.val_eq_zero _).mpr h))

def pairWord (t : ℕ) : SlotLetter D × SlotLetter E :=
  (p.digit d hD t, q.digit e hE t)

theorem pairWord_ne_iff {t : ℕ} :
    p.pairWord q d e hD hE t ≠ 0 ↔
    (∃ i < w.n, p.corr i ≠ 0 ∧ d.slot i = t) ∨
    (∃ i < v.n, q.corr i ≠ 0 ∧ e.slot i = t) := by
  rw [← p.digit_ne_iff d hD, ← q.digit_ne_iff e hE]
  change (p.digit d hD t, q.digit e hE t) ≠ (0, 0) ↔ _
  rw [Ne, Prod.mk.injEq]
  tauto

variable [NeZero m] [NeZero B]

theorem eq_of_digits (r : GridPath w m B y)
    (hB : B = w.B) (hcop : Nat.Coprime (w.R w.n) B)
    (hscale : m * B ≤ S * w.R w.n) (htag : p.tag S = r.tag S)
    (h : ∀ t < T, p.digit d hD t = r.digit d hD t) : x = y := by
  apply p.eq_of_tag r hB hcop hscale _ htag
  intro i hi
  rw [← p.digit_at d hD hi, ← r.digit_at d hD hi, h _ (d.slot_lt hi)]

variable [NeZero B']

theorem eq_of_pairWord (r : GridPath w m B y) (s : GridPath v m B' y')
    (hB : B = w.B) (hB' : B' = v.B)
    (hc : Nat.Coprime (w.R w.n) B) (hc' : Nat.Coprime (v.R v.n) B')
    (hs : m * B ≤ S * w.R w.n) (hs' : m * B' ≤ S' * v.R v.n)
    (ht : (p.tag S, q.tag S') = (r.tag S, s.tag S'))
    (h : ∀ t < T, p.pairWord q d e hD hE t = r.pairWord s d e hD hE t) :
    x = y ∧ x' = y' := by
  exact ⟨p.eq_of_digits d hD r hB hc hs (congrArg Prod.fst ht)
      (fun t ht => congrArg Prod.fst (h t ht)),
    q.eq_of_digits e hE s hB' hc' hs' (congrArg Prod.snd ht)
      (fun t ht => congrArg Prod.snd (h t ht))⟩

end Inverse.GridPath

theorem grid_eq_of_labels {m B B' : ℕ} [NeZero m] [NeZero B] [NeZero B']
    {k l : ZMod (B * B' * m)} (hc : Nat.Coprime B B')
    (h : ((gridLabels m B B' k).1, (gridLabels m B B' k).2.1) =
          ((gridLabels m B B' l).1, (gridLabels m B B' l).2.1) ∧
         ((gridLabels m B B' k).1, (gridLabels m B B' k).2.2) =
          ((gridLabels m B B' l).1, (gridLabels m B B' l).2.2)) : k = l := by
  apply (gridLabels_bijective hc (m := m)).1
  have h₁ := Prod.mk.inj h.1
  have h₂ := Prod.mk.inj h.2
  exact Prod.ext h₁.1 (Prod.ext h₁.2 h₂.2)

end
end Erdos1110

/-!
# One scheduled wing of a pair

The observation type is the physical grid. The only interaction between
wings in this structure is their use of a common slot horizon.
-/

namespace Erdos1110.PathScore

open Finset Inverse
noncomputable section

/-- Here `raw` excludes both schedule probabilities. -/
structure FixedProfile {κ : Type*} [Fintype κ]
    (raw bad gaps : κ → ℝ) (A E D ρ t : ℝ) where
  deleted : κ → ℝ
  slots : κ → ℕ
  cost : κ → ℝ
  del_nonneg : ∀ k, 0 ≤ deleted k
  bad_bound : ∀ k, bad k ≤ D * (1 + slots k)
  cost_bound : ∀ k, cost k ≤ D * (1 + slots k + gaps k)
  saving : ∀ k, raw k ^ 2 ≤ A * Real.exp (-ρ * slots k) * deleted k
  cap : ∀ N : ℕ, (∑ k with slots k ≤ N ∧ cost k ≤ 2 * D * N,
    deleted k) ≤ E * Real.exp (t * N)

structure FixedWing (κ : Type) (w : GridWing) (m B T C D S : ℕ) (τ ρ : ℝ) where
  labels : κ → ZMod m × ZMod B
  p : ∀ k, GridPath w m B (labels k)
  layout : κ → RunLayout w.n
  drift : Drift w.n T C
  mask : κ → ℝ
  slot : κ → ℕ → ℝ
  base : B = w.B
  cop : Nat.Coprime (w.R w.n) B
  scale : m * B ≤ S * w.R w.n
  growth : ∀ i < w.n, w.Q < w.P i
  bound : ∀ i < w.n, w.P i + w.Q ≤ D
  positive : 0 < τ
  marks : ∀ k, (layout k).Marks (fun i => τ < |(p k).z i|)
  supported : ∀ k, (p k).Supported (layout k)
  weights : ∀ k, ∀ t < T, 0 ≤ slot k t ∧ slot k t ≤ 1
  saving : ∀ k, mask k ^ 2 ≤ Real.exp (-(2*ρ) * (layout k).count) * ∏ t ∈ range T, slot k t

namespace FixedWing

variable {κ : Type} {w v : GridWing} {m B B' T C D E S S' : ℕ} {τ σ ρ : ℝ}
variable (P : FixedWing κ w m B T C D S τ ρ)
variable (Q : FixedWing κ v m B' T C E S' σ ρ)

def sym (k : κ) : ℕ → SlotLetter D × SlotLetter E :=
  (P.p k).pairWord (Q.p k) P.drift Q.drift P.bound Q.bound

def wt (k : κ) (t : ℕ) : ℝ := P.slot k t * Q.slot k t

def raw (k : κ) : ℝ := P.mask k * Q.mask k

def bad (k : κ) : ℝ := ((P.layout k).count : ℝ) + (Q.layout k).count

def gaps (k : κ) : ℝ := (P.layout k).gaps + (Q.layout k).gaps

variable [NeZero m] [NeZero B] [NeZero B']

def tags (k : κ) : GridPath.Tag w.A S × GridPath.Tag v.A S' :=
  ((P.p k).tag S, (Q.p k).tag S')

theorem separate (inj : ∀ k l, P.labels k = P.labels l ∧ Q.labels k = Q.labels l → k = l)
    (k l : κ) (he : P.tags Q k = P.tags Q l)
    (hs : ∀ t < T, P.sym Q k t = P.sym Q l t) : k = l :=
  inj k l ((P.p k).eq_of_pairWord (Q.p k) P.drift Q.drift P.bound Q.bound (P.p l) (Q.p l)
    P.base Q.base P.cop Q.cop P.scale Q.scale he hs)

end FixedWing
end
end Erdos1110.PathScore

end CentresWord

section MajorArcsDrift

/-!
# From one deterministic estimate to all ordered schedules

The atom uses the original conditioned probability of the two schedules.
The deleted cap and the deletion saving are applied at each fixed schedule,
so the resulting bound has no dependence on the number of orderings.
-/

namespace Erdos1110.GridAlphabet

open Finset PathScore
noncomputable section

variable {p q i j m : ℕ}

abbrev ProfilePair (i j : ℕ) := ↥(tallSets i) × ↥(tallSets j)

def profileProb (s : ProfilePair i j) : ℝ :=
  (schedules i).wt s.1 * (schedules j).wt s.2

theorem profileProb_nonneg (s : ProfilePair i j) : 0 ≤ profileProb s :=
  mul_nonneg ((schedules i).nonneg _ s.1.property) ((schedules j).nonneg _ s.2.property)

theorem profileProb_sum (i j : ℕ) : ∑ s : ProfilePair i j, profileProb s = 1 := by
  have h (n : ℕ) : ∑ t : ↥(tallSets n), (schedules n).wt t = 1 :=
    (sum_attach (tallSets n) (schedules n).wt).trans (schedules n).mass
  rw [Fintype.sum_prod_type]
  simp only [profileProb, ← mul_sum, h, mul_one]

variable (G : GridAlphabet p q) (H : GridAlphabet q p) [NeZero p] [NeZero q] [NeZero m]

abbrev pairedGrid (i j m : ℕ) := ZMod (G.B i * H.B j * m)

def profileRaw (s : ProfilePair i j) (k : G.pairedGrid H i j m) : ℝ :=
  let x := gridLabels m (G.B i) (H.B j) k
  G.maskProduct i s.1 (angle x.1 x.2.1) * H.maskProduct j s.2 (angle x.1 x.2.2)

namespace Settings

variable {G H} (μ : Settings G) (ν : Settings H)

def profileAtom (s : ProfilePair i j) (k : G.pairedGrid H i j m) : PathScore :=
  atom (μ.scores (n := i)) (ν.scores (n := j)) k s

theorem profile_weight (s : ProfilePair i j) (k : G.pairedGrid H i j m) :
    (μ.profileAtom ν s k).weight = profileProb s * G.profileRaw H s k :=
  mul_mul_mul_comm _ _ _ _

abbrev Fixed (s : ProfilePair i j) (m : ℕ) [NeZero m] (A E D ρ t : ℝ) :=
  FixedProfile (G.profileRaw H s (m := m))
    (fun k => (μ.profileAtom ν s k).bad) (fun k => (μ.profileAtom ν s k).gaps) A E D ρ t

def profiles {A E D ρ t : ℝ}
    (h : ∀ s : ProfilePair i j, μ.Fixed ν s m A E D ρ t) :
    ProfileBounds (μ.scores (n := i) (m := m)) (ν.scores (n := j) (m := m)) A E D ρ t where
  prob := profileProb
  raw := G.profileRaw H
  deleted s := (h s).deleted
  slots s := (h s).slots
  cost s := (h s).cost
  nonneg := profileProb_nonneg
  mass := profileProb_sum i j
  weight := μ.profile_weight ν
  del_nonneg s := (h s).del_nonneg
  bad_bound s := (h s).bad_bound
  cost_bound s := (h s).cost_bound
  saving s := (h s).saving
  cap s := (h s).cap

theorem profileBound_of_fixed (h :
    ∀ S : ℕ, 0 < S → ∃ A D ρ : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ 0 < ρ ∧
      ∀ t : ℝ, 0 < t → ∃ E : ℝ, 0 ≤ E ∧ ∃ L : ℕ,
      ∀ i j m : ℕ, ∀ [NeZero m], L ≤ i → L ≤ j → L < m → G.Fits S i m → H.Fits S j m →
        ∀ s : ProfilePair i j, Nonempty (μ.Fixed ν s m A E D ρ t)) :
    μ.ProfileBound ν := by
  intro S hS
  obtain ⟨A,D,ρ,hA,hD,hρ,hs⟩ := h S hS
  refine ⟨A,D,ρ,hA,hD,hρ,fun t ht => ?_⟩
  obtain ⟨E,hE,L,hL⟩ := hs t ht
  refine ⟨E,hE,L,?_⟩
  intro i j m hm hi hj hmesh hG hH
  exact ⟨μ.profiles ν (fun s => Classical.choice (hL i j m hi hj hmesh hG hH s))⟩

end Settings
end
end Erdos1110.GridAlphabet

/-!
# A common drift horizon for the two conditioned schedules

Fast expansion ensures at most one transition of a wing in each slot.
All orderings of the tall columns give the same endpoint, and hence fit
the same drift comparison.
-/

namespace Erdos1110.GridAlphabet

open Inverse Finset
noncomputable section

variable {p q i j n m S C : ℕ} (G : GridAlphabet p q) (H : GridAlphabet q p)

/-- One bound for both drifts and their padding at the two ends. -/
def driftBound (S : ℕ) : ℕ := S + 1 + p ^ (G.h + G.step) + q ^ (H.h + H.step)

theorem alphabet_le (t : Finset ℕ) (a : ℕ) (_ha : a < (G.expanding n t).n) :
    (G.expanding n t).P a + (G.expanding n t).Q ≤ G.correctionBound :=
  Nat.add_le_add_right (Nat.pow_le_pow_right G.hp.le (G.large_height t a)) _

theorem columns_expand (t : Finset ℕ) (a : ℕ) (_ha : a < (G.expanding n t).n) :
    (G.expanding n t).Q < (G.expanding n t).P a :=
  G.expands.trans_le (Nat.pow_le_pow_right G.hp.le (G.small_height t a))

theorem coprime_end (hc : Nat.Coprime p q) (t : ↥(tallSets n)) :
    Nat.Coprime ((G.expanding n t).R (2 * n)) (G.B n) := by
  change Nat.Coprime (G.R t (2 * n)) (G.B n)
  rw [G.R_end t.property]
  exact hc.pow _ _

theorem scale_end (fit : G.Fits S n m) (t : ↥(tallSets n)) :
    m * G.B n ≤ S * (G.expanding n t).R (2 * n) := by
  change m * G.B n ≤ S * G.R t (2 * n)
  rw [G.R_end t.property]
  exact fit.2

variable [NeZero m]

def drift (t : ↥(tallSets n)) (fast : 3 * q ^ G.w ≤ p ^ G.h)
    (hS : 0 < S) (pad : S + 1 ≤ C) (upper : p ^ (G.h + G.step) ≤ C)
    (fit : G.Fits S n m) :
    Drift (2 * n) (gridHorizon m) C :=
  (G.expanding n t).drift m C (NeZero.pos m) hS pad
    (by rw [G.expanding_B]; exact G.scale_end fit t)
    (by
      rw [G.expanding_B]
      change G.R t (2 * n) ≤ m * G.B n
      rw [G.R_end t.property]
      exact fit.1.le)
    (fun a _ => fast.trans (Nat.pow_le_pow_right G.hp.le (G.small_height t a)))
    (fun a _ => (Nat.pow_le_pow_right G.hp.le (G.large_height t a)).trans upper)

variable [NeZero p] [NeZero q]

namespace Settings

variable {G H} (μ : Settings G) (ν : Settings H)

def leftPath (s : ProfilePair i j) (k : G.pairedGrid H i j m) :
    let x := gridLabels m (G.B i) (H.B j) k
    GridPath (G.expanding i s.1) m (G.B i) (x.1,x.2.1) :=
  let x := gridLabels m (G.B i) (H.B j) k
  μ.path x.1 x.2.1 s.1

def rightPath (s : ProfilePair i j) (k : G.pairedGrid H i j m) :
    let x := gridLabels m (G.B i) (H.B j) k
    GridPath (H.expanding j s.2) m (H.B j) (x.1,x.2.2) :=
  let x := gridLabels m (G.B i) (H.B j) k
  ν.path x.1 x.2.2 s.2

variable (s : ProfilePair i j) (d : Drift (2 * i) (gridHorizon m) C)
    (e : Drift (2 * j) (gridHorizon m) C)

/-- The paired word records the correction letters in the same slots on both wings. -/
def symbols (k : G.pairedGrid H i j m) (a : ℕ) :
    SlotLetter G.correctionBound × SlotLetter H.correctionBound :=
  (μ.leftPath s k).pairWord (ν.rightPath s k) d e (G.alphabet_le s.1) (H.alphabet_le s.2) a

end Settings
end
end Erdos1110.GridAlphabet

end MajorArcsDrift

section MaskCost

/-!
# The cost of occupied slots

A bad state buys a multiplicative loss at the next inverse transition.
Every occupied slot uses at least one bad endpoint, and each endpoint is
used at most twice. The terminal point in either wing is free.
-/

namespace Erdos1110
open Finset

noncomputable section

namespace Mask

/-- Multiplicative losses on a subset of the index set. -/
theorem product_loss {ι : Type*} (s t : Finset ι) (v w : ι → ℝ) (r : ℝ)
    (ht : t ⊆ s) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hv' : ∀ i ∈ s, v i ≤ w i)
    (hc : ∀ i ∈ t, v i ≤ Real.exp (-r) * w i) :
    (∏ i ∈ s, v i) ≤ Real.exp (-r * t.card) * ∏ i ∈ s, w i := by
  classical
  let f (i : ι) : ℝ := if i ∈ t then -r else 0
  calc
    _ ≤ ∏ i ∈ s, (Real.exp (f i) * w i) := by
      apply prod_le_prod₀ hv
      intro i hi
      by_cases hh : i ∈ t
      · simpa [f, hh] using hc i hh
      · simpa [f, hh] using hv' i hi
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum]
      have he : s.filter (· ∈ t) = t := by
        ext i
        exact mem_filter.trans ⟨And.right,fun h => ⟨ht h,h⟩⟩
      simp only [f, ← sum_filter, he, sum_const, nsmul_eq_mul]
      rw [mul_comm (t.card : ℝ)]

theorem pair_compare {J b₁ b₂ : ℕ} {v₁ v₂ W₁ W₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (h₁ : v₁^2 ≤ Real.exp (-(2*ρ) * b₁) * W₁)
    (h₂ : v₂^2 ≤ Real.exp (-(2*ρ) * b₂) * W₂)
    (hJ : J ≤ 2*(1+b₁+b₂)) :
    (v₁*v₂)^2 ≤ Real.exp (2*ρ) * Real.exp (-ρ * J) * (W₁*W₂) := by
  rw [mul_pow]
  refine (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hW₁ hW₂)
  apply Real.exp_le_exp.mpr
  have hl : (J : ℝ) ≤ 2*(1+b₁+b₂) := by exact_mod_cast hJ
  linarith only [mul_le_mul_of_nonneg_left hl hρ]

end Mask

namespace GridLaw.Switch

variable {P : GridLaw ℕ} {L : ℕ}

theorem star_ge (F : Switch P L) (x : ℝ) : ‖P.mask x‖^2 ≤ F.star x := by
  rw [← sub_nonneg,F.variance]
  positivity

theorem product_compare {ι : Type*} (s : Finset ι) {P : ι → GridLaw ℕ} {L : ι → ℕ}
    (F : ∀ i, Switch (P i) (L i)) (x z : ι → ℝ) {τ ρ : ℝ} (hτ : 0 ≤ τ)
    (hs : ∀ i ∈ s, |z i| ≤ 1-τ)
    (hx : ∀ i ∈ s, ∃ k : ℤ, L i * x i = z i + k)
    (hr : ∀ i ∈ s, 2*ρ ≤ (P i).wt (F i).d ^ 2 * (16*τ^2)) :
    (∏ i ∈ s, ‖(P i).mask (x i)‖)^2 ≤
      Real.exp (-(2*ρ) * (s.filter fun i => τ < |z i|).card) * ∏ i ∈ s, (F i).star (x i) := by
  rw [← prod_pow]
  refine Mask.product_loss _ _ _ _ _ (filter_subset _ _) (fun i _ => sq_nonneg _)
    (fun i _ => (F i).star_ge _) ?_
  intro i hi
  obtain ⟨hi,hz⟩ := mem_filter.mp hi
  exact ((F i).compare_away hτ hz.le (hs i hi) (hx i hi)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hr i hi)))
      ((F i).star_nonneg _))

end GridLaw.Switch
end
end Erdos1110

end MaskCost

section MaskSlots

/-! Each occupied slot consumes an endpoint in the two run layouts.
The two terminal endpoints each supply at most one transition. -/

namespace Erdos1110.Inverse
open Finset

noncomputable section

variable {w : GridWing} {m B : ℕ} {x : ZMod m × ZMod B}

/-- Precisely the marked positions in a run layout. -/
theorem RunLayout.card_filter {n : ℕ} (u : RunLayout n) {bad : ℕ → Prop} [DecidablePred bad]
    (h : u.Marks bad) : ((range n).filter bad).card = u.count := by
  have he : (range n).filter bad = (range u.count).image u.pos := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      obtain ⟨j,hj,he⟩ := (h _ (mem_range.mp hi)).mp hb
      exact mem_image.mpr ⟨j,mem_range.mpr hj,he⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have ht := u.pos_lt (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_range.mpr ht, (h _ ht).mpr ⟨j,mem_range.mp hj,rfl⟩⟩
  rw [he, card_image_of_injective _ u.pos_strictMono.injective, card_range]

namespace GridPath

variable (p : GridPath w m B x) (u : RunLayout w.n)

def jumpSet : Finset ℕ := (range w.n).filter fun i => p.corr i ≠ 0

theorem jumpSet_card (h : p.Supported u) :
    p.jumpSet.card ≤ 2*u.count+1 := by
  let left := (range u.count).image u.pos
  let right := (range (u.count+1)).image (fun j => u.pos j - 1)
  have hs : p.jumpSet ⊆ left ∪ right := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    have hil := mem_range.mp hi
    obtain ⟨j,hj,he|he⟩ := h i hil hn
    · have hj' : j < u.count := by
        rcases lt_or_eq_of_le hj with hl|rfl
        · exact hl
        · rw [u.last] at he
          omega
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr hj',he⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),
        by simp [he]⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have hl : left.card ≤ u.count := card_image_le.trans_eq (card_range _)
  have hr : right.card ≤ u.count+1 := card_image_le.trans_eq (card_range _)
  omega

variable {w' : GridWing} {B' : ℕ} {x' : ZMod m × ZMod B'}
    (q : GridPath w' m B' x') (v : RunLayout w'.n)

theorem occupied_card (hp : p.Supported u) (hq : q.Supported v)
    (s t : ℕ → ℕ) (T : Finset ℕ)
    (ht : ∀ a ∈ T,
      (∃ i < w.n, p.corr i ≠ 0 ∧ s i = a) ∨
      (∃ i < w'.n, q.corr i ≠ 0 ∧ t i = a)) :
    T.card ≤ 2 * (1 + u.count + v.count) := by
  have hs : T ⊆ p.jumpSet.image s ∪ q.jumpSet.image t := by
    intro a ha
    rcases ht a ha with ⟨i,hi,hn,he⟩|⟨i,hi,hn,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hn⟩,he⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hn⟩,he⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  have hl := p.jumpSet_card u hp
  have hr := q.jumpSet_card v hq
  omega

end GridPath
end
end Erdos1110.Inverse

end MaskSlots

section MaskGrid

/-!
# The fair-bit comparison at a physical grid root

Sorting transitions by their drift slots preserves the product, and
a restricted product over slots corresponds exactly to the two cuts.
-/

namespace Erdos1110.GridAlphabet
open Finset Inverse
noncomputable section

variable {p q T C n m : ℕ} (G : GridAlphabet p q)

variable (F : G.Flip)

def starProduct (n : ℕ) (t : Finset ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range (2*n), F.star (G.phase n t x i)

theorem starProduct_nonneg (n : ℕ) (t : Finset ℕ) (x : ℝ) :
    0 ≤ G.starProduct F n t x :=
  prod_nonneg fun _ _ => F.star_nonneg _

variable (t : Finset ℕ) (x : ℝ) (d : Drift (2*n) T C)

def slotWeight (a : ℕ) : ℝ :=
  ∏ i ∈ (range (2*n)).filter (fun i => d.slot i = a), F.star (G.phase n t x i)

theorem slotWeight_nonneg (a : ℕ) : 0 ≤ G.slotWeight F t x d a :=
  prod_nonneg fun _ _ => F.star_nonneg _

theorem slotWeight_le_one (a : ℕ) : G.slotWeight F t x d a ≤ 1 :=
  prod_le_one₀ (fun _ _ => F.star_nonneg _) (fun _ _ => F.star_le_one _)

theorem slotWeight_at {i : ℕ} (hi : i < 2*n) :
    G.slotWeight F t x d (d.slot i) = F.star (G.phase n t x i) := by
  have he : (range (2*n)).filter (fun j => d.slot j = d.slot i) = {i} := by
    ext j
    simp only [mem_filter,mem_range,mem_singleton]
    exact ⟨fun h => d.slot_injective h.1 hi h.2, fun h => by subst j; exact ⟨hi,rfl⟩⟩
  rw [slotWeight,he,prod_singleton]

theorem slotWeight_prod :
    (∏ a ∈ range T, G.slotWeight F t x d a) = G.starProduct F n t x :=
  prod_fiberwise_of_maps_to (g := d.slot)
    (fun _ h => mem_range.mpr (d.slot_lt (mem_range.mp h))) _

theorem slotWeight_Ico (a b : ℕ) :
    (∏ j ∈ Ico a b, G.slotWeight F t x d j) =
      ∏ i ∈ Ico (d.cut a) (d.cut b), F.star (G.phase n t x i) := by
  have hs : (range (2*n)).filter (fun i => d.slot i ∈ Ico a b) =
      Ico (d.cut a) (d.cut b) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    have hb := d.cut_le b
    by_cases hi : i < 2*n
    · have h₁ := d.lt_cut_iff (t := a) hi
      have h₂ := d.lt_cut_iff (t := b) hi
      omega
    · omega
  unfold slotWeight
  rw [prod_fiberwise_eq_prod_filter,hs]

namespace Settings

variable {G} [NeZero q] [NeZero m] (μ : Settings G)

theorem supported (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ) :
    (μ.path j u t).Supported (μ.layout j u t) :=
  (μ.path j u t).supported_of_marks (μ.layout j u t)
    (fun i _ => Nat.pow_le_pow_right G.hp.le (G.large_height t i))
    μ.threshold (μ.marks j u t)

omit [NeZero q] [NeZero m] in
theorem maskProduct_compare (F : G.Flip) (j : ZMod m) (u : ZMod (G.B n)) (t : Finset ℕ)
    {ρ : ℝ} (hs : max (1-μ.α) μ.α ≤ 1-μ.τ)
    (hr : 2*ρ ≤ (G.D.card : ℝ)⁻¹ ^ 2 * (16*μ.τ^2)) :
    G.maskProduct n t (angle j u) ^ 2 ≤
      Real.exp (-(2*ρ) * (μ.layout j u t).count) * G.starProduct F n t (angle j u) := by
  have h := GridLaw.Switch.product_compare (range (2*n))
    (P := fun _ => GridLaw.uniform G.D G.nonempty)
    (L := fun _ => G.A * q ^ G.w) (fun _ => F)
    (G.phase n t (angle j u)) (μ.state j u t) μ.τ_pos.le
    (fun _ _ => abs_rep_le.trans hs)
    (fun i hi => μ.phase_state j u t i (mem_range.mp hi)) (ρ := ρ) (fun _ _ => hr)
  rw [(μ.layout j u t).card_filter (μ.marks j u t)] at h
  exact h

end Settings
end
end Erdos1110.GridAlphabet

end MaskGrid
