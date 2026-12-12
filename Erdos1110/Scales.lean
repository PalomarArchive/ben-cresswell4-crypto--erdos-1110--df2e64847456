module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section LongWaitDefs

/-!
The occupied positions and their ranks are zero based. The virtual start
has position −1, and the terminal boundary is T.
-/

open Finset
open scoped Classical

namespace Erdos1110.LongWait

/-- An increasing list of occupied slots in [0,T). -/
structure Path (x : ℕ → ℕ) (J T : ℕ) : Prop where
  lt : ∀ ⦃i j⦄, i < j → j < J → x i < x j
  bound : ∀ ⦃i⦄, i < J → x i < T

/-- The slot-distance to the previous occupation or the virtual start. -/
def gap (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then x 0 + 1 else x i - x (i - 1)

def near (x : ℕ → ℕ) (T i : ℕ) : ℕ := min (gap x i) (T - x i)

/-- The binary scale of the shorter distance. -/
def scale (x : ℕ → ℕ) (T i : ℕ) : ℕ := Nat.log 2 (near x T i)

variable {x : ℕ → ℕ} {J T i j : ℕ}

theorem Path.mono (hx : Path x J T) (hij : i ≤ j) (hj : j < J) : x i ≤ x j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (hx.lt h hj).le

theorem Path.index_lt (hx : Path x J T) (hi : i < J) (h : x i < x j) : i < j :=
  Nat.lt_of_not_ge fun hj => h.not_ge (hx.mono hj hi)

@[simp] theorem gap_succ (x : ℕ → ℕ) (i : ℕ) : gap x (i+1) = x (i+1) - x i := by
  simp [gap]

theorem Path.gap_pos (hx : Path x J T) (hi : i < J) : 0 < gap x i := by
  cases i with
  | zero => simp [gap]
  | succ i => exact gap_succ x i ▸ Nat.sub_pos_of_lt (hx.lt (Nat.lt_succ_self _) hi)

theorem Path.near_pos (hx : Path x J T) (hi : i < J) : 0 < near x T i :=
  lt_min (hx.gap_pos hi) (Nat.sub_pos_of_lt (hx.bound hi))

theorem Path.scale_le (hx : Path x J T) (hi : i < J) :
    2 ^ scale x T i ≤ near x T i :=
  Nat.pow_log_le_self _ (hx.near_pos hi).ne'

theorem near_lt_pow (x : ℕ → ℕ) (T i : ℕ) :
    near x T i < 2 ^ (scale x T i + 1) :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem Path.gap_le (hx : Path x J T) (hij : i < j) (hj : j < J) :
    gap x j ≤ x j - x i := by
  have h := hx.mono (i := i) (j := j-1) (by omega) (by omega)
  rw [gap, ite_eq_right (by omega)]
  omega

end Erdos1110.LongWait

end LongWaitDefs

section ExtractionDefs

/-!
Prefix maxima for the finite candidate test. An observation is a path with
candidate symbols and nonnegative real weights. Taking at most one path with
each prefix gives a maximum sum without conditional probability spaces.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*}

/-- Agreement of the symbols at ranks in the half-open interval. -/
def Agrees (c : Ω → ℕ → Α) (a b : ℕ) (ω ω' : Ω) : Prop :=
  ∀ i ∈ Ico a b, c ω i = c ω' i

/-- Any two distinct observations have different lists on the interval. -/
def Separated (c : Ω → ℕ → Α) (a b : ℕ) (V : Finset Ω) : Prop :=
  ∀ ω ∈ V, ∀ ω' ∈ V, Agrees c a b ω ω' → ω = ω'

/-- The largest sum of prefix products with no prefix repeated. -/
noncomputable def partition (W : Finset Ω) (c : Ω → ℕ → Α)
    (w : Ω → ℕ → ℝ) (n : ℕ) : ℝ :=
  (W.powerset.filter (Separated c 0 n)).sup'
    ⟨∅, by simp [Separated]⟩ (fun V => ∑ ω ∈ V, ∏ i ∈ range n, w ω i)

/-- Consecutive log increments of the prefix maxima. -/
noncomputable def mark (W : Finset Ω) (c : Ω → ℕ → Α)
    (w : Ω → ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (partition W c w (i + 1)) - Real.log (partition W c w i)

end Erdos1110.Extraction

end ExtractionDefs

section LongWaitLists

/-! After a common prefix, all competing positions at the same scale
and on the same side lie in an interval of bounded length. -/

open Finset
open scoped Classical

namespace Erdos1110.LongWait

variable {Ω Α : Type*} {W V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {T J n i : ℕ}

def Silent (x : ℕ → ℕ) (J t l s : ℕ) : Prop :=
  ∀ h < J, x h < t + l ∨ t + l + s ≤ x h

/-- Absolute positions at fixed rank, together with the occupied symbols,
encode exactly the same information as successive gaps and symbols. -/
def code (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (ω : Ω) (i : ℕ) : ℕ × Α :=
  (x ω i, c ω i)

/-- An earlier and a later occupation after the same prefix. -/
def Alternative (W : Finset Ω) (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (J t l s : ℕ) : Prop :=
  ∃ ω ∈ W, ∃ η ∈ W, ∃ i < J, Extraction.Agrees (code x c) 0 i ω η ∧
    x ω i = t ∧ Silent (x ω) J t l s ∧ t + l + s ≤ x η i

/-- A finite collection of distinct next symbols, preceded by a common
history. -/
structure Branch (W V : Finset Ω) (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (J i : ℕ) : Prop where
  sub : V ⊆ W
  rank : i < J
  past : ∀ ω ∈ V, ∀ η ∈ V, Extraction.Agrees (code x c) 0 i ω η
  sep : Extraction.Separated (code x c) i (i+1) V

theorem Branch.mono {U : Finset Ω} (b : Branch W V x c J i) (hu : U ⊆ V) :
    Branch W U x c J i :=
  ⟨hu.trans b.sub, b.rank, fun a ha d hd => b.past a (hu ha) d (hu hd),
    fun a ha d hd => b.sep a (hu ha) d (hu hd)⟩

/-- Fix the nearer end. Among symbols of the same scale the relevant
absolute positions then have a uniformly bounded span. -/
def Side (x : ℕ → ℕ) (T i : ℕ) : Prop := gap x i ≤ T - x i

theorem Branch.spread (b : Branch W V x c J i)
    (path : ∀ ω ∈ W, Path (x ω) J T)
    (same : ∀ ω ∈ V, scale (x ω) T i = n)
    (side : ∀ ω ∈ V, ∀ η ∈ V, Side (x ω) T i ↔ Side (x η) T i)
    (ω : Ω) (hω : ω ∈ V) (η : Ω) (hη : η ∈ V) : x η i - x ω i < 2 ^ (n+1) := by
  have hpre := b.past ω hω η hη
  have hw := near_lt_pow (x ω) T i
  have he := near_lt_pow (x η) T i
  rw [same ω hω] at hw
  rw [same η hη] at he
  by_cases h : Side (x ω) T i
  · have h' := (side ω hω η hη).mp h
    rw [near, min_eq_left h'] at he
    by_cases hi : i = 0
    · subst i
      simp [gap] at he
      omega
    have eq := congrArg Prod.fst (hpre (i-1) (mem_Ico.mpr ⟨by omega, by omega⟩))
    change x ω (i-1) = x η (i-1) at eq
    have ha := (path ω (b.sub hω)).lt (by omega : i-1 < i) b.rank
    rw [gap, ite_eq_right hi] at he
    omega
  · unfold Side at h
    rw [near, min_eq_right (le_of_not_ge h)] at hw
    have ht := (path η (b.sub hη)).bound b.rank
    omega

end Erdos1110.LongWait

end LongWaitLists

section LongWaitSlotDefs

/-! A quiet witness in the original (uncompressed) slot alphabet. -/

open Finset

namespace Erdos1110.LongWait

variable {Ω Α : Type*} [Zero Α]

def SlotAlternative (W : Finset Ω) (C : Ω → ℕ → Α) (T t l s : ℕ) : Prop :=
  t + l + s ≤ T ∧ ∃ a ∈ W, ∃ b ∈ W,
    (∀ j < t, C a j = C b j) ∧ C a t ≠ 0 ∧
    (∀ j ∈ Ico (t+l) (t+l+s), C a j = 0) ∧
    (∀ j ∈ Ico t (t+l+s), C b j = 0)

end Erdos1110.LongWait

end LongWaitSlotDefs

section LongWaitSlots

/-!
Passing between the full sequence of correction symbols and the compressed
list of nonzero ranks. The earlier history of the compressed word gives
the required full-slot agreement at the earlier of two competing starts.
-/

open Finset
open scoped Classical

namespace Erdos1110.LongWait

variable {Ω Α : Type*} [Zero Α]
variable {W : Finset Ω} {x : Ω → ℕ → ℕ} {c C : Ω → ℕ → Α}
variable {T J t l s i : ℕ} {ω η : Ω}

/-- The nonzero slots of each full word C are exactly the positions x,
and the compressed symbols c are their values. -/
structure Encoding (W : Finset Ω) (x : Ω → ℕ → ℕ) (c C : Ω → ℕ → Α)
    (J T : ℕ) : Prop where
  path : ∀ a ∈ W, Path (x a) J T
  support : ∀ a ∈ W, ∀ j < T, C a j ≠ 0 ↔ ∃ h < J, x a h = j
  read : ∀ a ∈ W, ∀ h < J, c a h = C a (x a h)

theorem Encoding.past (enc : Encoding W x c C J T)
    (hw : ω ∈ W) (he : η ∈ W) (ht : t < T)
    (prev : Extraction.Agrees (code x c) 0 i ω η)
    (before : ∀ h < J, x ω h = t ∨ x η h = t → h < i) : C ω t = C η t := by
  have read (h : ℕ) (hh : h < J) (eq : x ω h = t ∨ x η h = t) : C ω t = C η t := by
    obtain ⟨hx, hc⟩ := Prod.mk.inj (prev h (mem_Ico.mpr ⟨Nat.zero_le _, before h hh eq⟩))
    rw [enc.read ω hw h hh, enc.read η he h hh] at hc
    have hwx : x ω h = t := eq.elim id (hx.trans ·)
    rwa [hwx, hx.symm.trans hwx] at hc
  by_cases h : C ω t = 0
  · by_cases g : C η t = 0
    · exact h.trans g.symm
    obtain ⟨j, hj, hjt⟩ := (enc.support η he t ht).mp g
    exact read j hj (Or.inr hjt)
  obtain ⟨j, hj, hjt⟩ := (enc.support ω hw t ht).mp h
  exact read j hj (Or.inl hjt)

theorem Encoding.slot_alternative (enc : Encoding W x c C J T)
    (alt : Alternative W x c J t l s) : SlotAlternative W C T t l s := by
  obtain ⟨a, ha, b, hb, i, hi, pre, hat, silent, late⟩ := alt
  have hend := late.trans_lt ((enc.path b hb).bound hi)
  refine ⟨hend.le, a, ha, b, hb, ?_, ?_, ?_, ?_⟩
  · intro j hj
    apply enc.past ha hb (show j < T by omega) pre
    intro u hu h
    rcases h with h | h
    · exact (enc.path a ha).index_lt hu (show x a u < x a i by omega)
    · exact (enc.path b hb).index_lt hu (show x b u < x b i by omega)
  · exact (enc.support a ha t (by omega)).mpr ⟨i, hi, hat⟩
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    by_contra ne
    obtain ⟨u, hu, he⟩ := (enc.support a ha j (hj₂.trans hend)).mp ne
    have := silent u hu
    omega
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    by_contra ne
    obtain ⟨u, hu, he⟩ := (enc.support b hb j (hj₂.trans hend)).mp ne
    have hui := (enc.path b hb).index_lt hu (show x b u < x b i by omega)
    have h := congrArg Prod.fst (pre u (mem_Ico.mpr ⟨Nat.zero_le _, hui⟩))
    change x a u = x b u at h
    have hlt := (enc.path a ha).lt hui hi
    omega

/-- Rank compression for a full list, with no arbitrary choices. -/
noncomputable def support (C : Ω → ℕ → Α) (T : ℕ) (ω : Ω) : Finset ℕ :=
  (range T).filter (fun j => C ω j ≠ 0)

noncomputable def positions (C : Ω → ℕ → Α) (T : ℕ) (ω : Ω) (i : ℕ) : ℕ :=
  if h : i < (support C T ω).card then
    (support C T ω).orderEmbOfFin rfl ⟨i,h⟩ else T + i

noncomputable def symbols (C : Ω → ℕ → Α) (T : ℕ) (ω : Ω) (i : ℕ) : Α :=
  C ω (positions C T ω i)

theorem positions_mem (h : i < (support C T ω).card) :
    positions C T ω i ∈ support C T ω := by
  rw [positions, dite_eq_left h]
  exact orderEmbOfFin_mem _ _ _

theorem positions_strict (C : Ω → ℕ → Α) (T : ℕ) (ω : Ω) :
    StrictMono (positions C T ω) := by
  intro i j hij
  by_cases hj : j < (support C T ω).card
  · have hi := hij.trans hj
    rw [positions, positions, dite_eq_left hi, dite_eq_left hj]
    exact (orderEmbOfFin _ rfl).strictMono (show (⟨i,hi⟩ : Fin _) < ⟨j,hj⟩ from hij)
  conv_rhs => rw [positions, dite_eq_right hj]
  by_cases hi : i < (support C T ω).card
  · have ht := mem_range.mp (mem_filter.mp (positions_mem hi)).1
    omega
  rw [positions, dite_eq_right hi]
  omega

theorem canonical_encoding (hJ : ∀ a ∈ W, (support C T a).card = J) :
    Encoding W (positions C T) (symbols C T) C J T := by
  refine ⟨fun a ha => ⟨fun _ _ h _ => positions_strict C T a h, ?_⟩, ?_,
    fun _ _ _ _ => rfl⟩
  · intro i hi
    rw [← hJ a ha] at hi
    exact mem_range.mp (mem_filter.mp (positions_mem hi)).1
  · intro a ha j hj
    rw [← hJ a ha]
    constructor
    · intro ne
      have h : j ∈ (↑(support C T a) : Set ℕ) :=
        mem_filter.mpr ⟨mem_range.mpr hj, ne⟩
      rw [← range_orderEmbOfFin (support C T a) rfl] at h
      obtain ⟨u, hu⟩ := h
      refine ⟨u, u.isLt, ?_⟩
      rw [positions, dite_eq_left u.isLt]
      exact hu
    · rintro ⟨h, hh, rfl⟩
      exact (mem_filter.mp (positions_mem hh)).2

/-- Prefix agreement of all ranks determines the full slot word. -/
theorem Encoding.full (enc : Encoding W x c C J T)
    (hw : ω ∈ W) (he : η ∈ W)
    (prev : Extraction.Agrees (code x c) 0 J ω η) :
    Extraction.Agrees C 0 T ω η :=
  fun _ hj => enc.past hw he (mem_Ico.mp hj).2 prev (fun _ h _ => h)

end Erdos1110.LongWait

end LongWaitSlots

section LongWaitDirectDefs

/-!
The elementary argument tests every possible scale of separation. At small
or very large scales record two bits directly. At the remaining scales
two unmarked records cannot be separated by a distance on that scale,
by the direct rational denominator test.
-/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait

variable {k n : ℕ}

def slice (k n : ℕ) := n / (4*k)

def cutoff (k n : ℕ) : ℕ := 2 ^ slice k n

theorem slice_le (k n : ℕ) : k * (4 * slice k n) ≤ n := by
  rw [← mul_assoc, mul_comm k]
  exact Nat.mul_div_le _ _

/-- Large gaps pay in full. The cutoff also guarantees at least n²
small gaps if none of the gaps is large. -/
structure Ready (k n : ℕ) : Prop where
  step : 0 < slice k n
  many : n * n ≤ cutoff k n

theorem le_of_slice (hk : 8 ≤ k) (hs : 0 < slice k n) : n ≤ 8*k * slice k n := by
  have hn : n < 4*k * (slice k n + 1) := Nat.lt_mul_div_succ n (by omega)
  calc
    _ ≤ 4*k * (2 * slice k n) := hn.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

private theorem cube_le_pow {z : ℕ} (hz : 10 ≤ z) : z ^ 3 ≤ 2 ^ z := by
  induction z, hz using Nat.le_induction with
  | base => decide
  | succ z hz ih =>
    rw [pow_succ (2 : ℕ)]
    have h₁ : 10 * z ≤ z * z := Nat.mul_le_mul_right _ hz
    have h₂ : 10 * z * z ≤ z * z * z := Nat.mul_le_mul_right _ h₁
    nlinarith

theorem suitable_eventually (hk : 8 ≤ k) : ∃ N : ℕ, ∀ n ≥ N, Ready k n := by
  let Z := 10 + (8*k)^2
  refine ⟨Z * (4*k), fun n hn => ?_⟩
  have hz : Z ≤ slice k n := (Nat.le_div_iff_mul_le (show 0 < 4*k by omega)).mpr hn
  unfold Z at hz
  have hs : 0 < slice k n := by omega
  have hb := le_of_slice hk hs
  refine ⟨hs, ?_⟩
  rw [← sq]
  calc
    _ ≤ (8*k * slice k n)^2 := Nat.pow_le_pow_left hb _
    _ = (8*k)^2 * (slice k n)^2 := mul_pow _ _ _
    _ ≤ slice k n * (slice k n)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (slice k n)^3 := by ring
    _ ≤ _ := cube_le_pow (show 10 ≤ slice k n by omega)

namespace Direct

variable {x : ℕ → ℕ} {i j J a R n₀ d : ℕ}

/-- The middle scales have a long preceding buffer and leave R unused
bits at the upper end. -/
def Middle (k R a n j : ℕ) : Prop :=
  2 * slice k n + a + 1 ≤ j ∧ j + a + R ≤ n

def Hit (x : ℕ → ℕ) (J i a j : ℕ) : Prop :=
  ∃ v < J, x i + 2^(j-a) ≤ x v ∧ x v < x i + 2^(j+a)

def busy (x : ℕ → ℕ) (J i k R a n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun j => Middle k R a n j ∧ Hit x J i a j

/-- The number of payments required by this candidate. -/
def payments (x : ℕ → ℕ) (J i k R a n₀ n : ℕ) : ℕ :=
  if n₀ ≤ n then (busy x J i k R a n).card else 0

/-- At most a+1 scales immediately below the bit length of d. -/
def Top (a d j : ℕ) : Prop := 2^j ≤ d ∧ d < 2^(j+a+1)

/-- At marked scales we will record two bits. -/
def marked (x : ℕ → ℕ) (J i k R a n₀ n d : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun j =>
    n < n₀ ∨ ¬ Middle k R a n j ∨ Top a d j ∨ Hit x J i a j

theorem top_index (h : Top a d j) :
    j ≤ Nat.log 2 d ∧ Nat.log 2 d ≤ j+a := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h.1
  exact ⟨Nat.le_log_of_pow_le Nat.one_lt_two h.1,
    Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hd.ne').mpr h.2)⟩

theorem card_marked (x : ℕ → ℕ) (J i k R a n₀ n d : ℕ) :
    (marked x J i k R a n₀ n d).card ≤
      n₀ + 3*a + R + 3 + 4*slice k n + payments x J i k R a n₀ n := by
  by_cases small : n < n₀
  · have h : (marked x J i k R a n₀ n d).card ≤ (range (n+1)).card :=
      card_le_card (filter_subset _ _)
    rw [card_range] at h
    omega
  let L := range (2 * slice k n + a + 1)
  let U := Icc (n - (a+R)) n
  let V := Icc (Nat.log 2 d - a) (Nat.log 2 d)
  have sub : marked x J i k R a n₀ n d ⊆ (L ∪ U ∪ V) ∪ busy x J i k R a n := by
    intro j hj
    obtain ⟨hj, h⟩ := mem_filter.mp hj
    have hle := mem_range.mp hj
    simp only [mem_union, L, U, V, mem_range, mem_Icc]
    by_cases mid : Middle k R a n j
    · rcases h with h | h | h | h
      · exact (small h).elim
      · exact (h mid).elim
      · have h' := top_index h
        exact Or.inl (Or.inr ⟨by omega, h'.1⟩)
      · exact Or.inr (mem_filter.mpr ⟨hj, mid, h⟩)
    · unfold Middle at mid
      exact Or.inl (Or.inl (by omega))
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h₁ := card_union_le (L ∪ U) V
  have h₂ := card_union_le L U
  have hL : L.card = 2 * slice k n + a + 1 := card_range _
  have hU : U.card ≤ a+R+1 := by unfold U; rw [Nat.card_Icc]; omega
  have hV : V.card ≤ a+1 := by unfold V; rw [Nat.card_Icc]; omega
  rw [payments, ite_eq_left (le_of_not_gt small)]
  omega

/-- Quotients at the scale of a nonzero difference differ by 1 or 2. -/
theorem two_bits {d e : ℕ} (hd : 2^j ≤ d-e) (he : d-e < 2^(j+1)) :
    (d / 2^j) % 4 ≠ (e / 2^j) % 4 := by
  let p := (2:ℕ)^j
  have hp : 0 < p := by unfold p; positivity
  rw [pow_succ] at he
  change p ≤ d-e at hd
  change d-e < p*2 at he
  have h₁ : e / p + 1 ≤ d / p := by
    rw [Nat.le_div_iff_mul_le hp, add_mul, one_mul]
    have h := Nat.div_mul_le_self e p
    omega
  have h₂ : d / p < e / p + 3 := by
    rw [Nat.div_lt_iff_lt_mul hp, add_mul]
    have h := Nat.lt_mul_div_succ e hp
    rw [mul_add, mul_one, mul_comm p (e / p)] at h
    omega
  change (d / p) % 4 ≠ (e / p) % 4
  omega

abbrev Digit := Option (Fin 4)

def digit (M : Finset ℕ) (d j : ℕ) : Digit :=
  if j ∈ M then some ⟨(d / 2^j) % 4, Nat.mod_lt _ (by decide)⟩ else none

theorem both_unmarked {M N : Finset ℕ} {d e : ℕ} (hd : 2^j ≤ d-e) (he : d-e < 2^(j+1))
    (eq : digit M d j = digit N e j) : j ∉ M ∧ j ∉ N := by
  by_cases hm : j ∈ M <;> by_cases hn : j ∈ N
  · simp only [digit, ite_eq_left hm, ite_eq_left hn, Option.some.injEq] at eq
    exact (two_bits hd he (congrArg Fin.val eq)).elim
  · simp [digit, hm, hn] at eq
  · simp [digit, hm, hn] at eq
  · exact ⟨hm, hn⟩

theorem unmarked_quiet (hj : j ≤ n)
    (hm : j ∉ marked x J i k R a n₀ n d) :
    Middle k R a n j ∧ ¬ Top a d j ∧ ¬ Hit x J i a j := by
  simp only [marked, mem_filter, mem_range, Nat.lt_succ_of_le hj, true_and, not_or,
    not_not] at hm
  exact ⟨hm.2.1, hm.2.2⟩

end Direct

end Erdos1110.LongWait

end
end LongWaitDirectDefs

section TwoStartDirectDefs

namespace Erdos1110.TwoStart

/-- A pair of alternatives is excluded when the separation dominates
the active length and the following silence dominates the separation. -/
def DirectExclusion (P : Nat → Nat → Nat → Prop) (A : Nat) : Prop :=
  ∀ t u l s, P t l s → P u l s → t < u → 1 ≤ l →
    A*(1+l) ≤ u-t → A*(u-t) ≤ s → False

end Erdos1110.TwoStart

end TwoStartDirectDefs

section LongWaitDirectLists

/-! A direct no-collision proof for the marked bits. -/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait.Direct

variable {Ω Α : Type*} {W V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {T J n A a i j k R n₀ : ℕ} {ω η z : Ω}

theorem direct_size {D : ℕ} (ha : 2*A+2 ≤ 2^a) (hj : a ≤ j)
    (hD : 2^j ≤ D) (hd : D < 2^(j+1)) :
    A*(1 + 2^(j-a)) ≤ D ∧ A*D ≤ 2^(j+a) - 2^(j-a) := by
  have he : 2^(j-a) * 2^a = (2:ℕ)^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hl : 0 < (2:ℕ)^(j-a) := by positivity
  have hu : (2:ℕ)^(j-a) ≤ 2^j := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  constructor
  · calc
      _ ≤ A * (2*2^(j-a)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(j-a) * (2*A) := by ring
      _ ≤ 2^(j-a)*2^a := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := he.le.trans hD
  · rw [pow_succ] at hd
    have h : A*D + 2^(j-a) ≤ 2^(j+a) := by
      calc
        _ ≤ A*(2^j*2) + 2^j := Nat.add_le_add (Nat.mul_le_mul_left _ hd.le) hu
        _ = 2^j*(2*A+1) := by ring
        _ ≤ 2^j * 2^a := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_add _ _ _).symm
    omega

def record (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (J i k R a n₀ n t : ℕ) (ω : Ω) :
    Α × (Fin (n+1) → Digit) :=
  let d := t - x ω i
  (c ω i, fun j => digit (marked (x ω) J i k R a n₀ n d) d j)

theorem silent_alternative (b : Branch W V x c J i) (hω : ω ∈ V) (hz : z ∈ V)
    (no : ¬ Hit (x ω) J i a j) (late : x ω i + 2^(j+a) ≤ x z i) :
    Alternative W x c J (x ω i) (2^(j-a)) (2^(j+a) - 2^(j-a)) := by
  have h : x ω i + 2^(j-a) + (2^(j+a) - 2^(j-a)) = x ω i + 2^(j+a) := by
    have : (2:ℕ)^(j-a) ≤ 2^(j+a) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨ω, b.sub hω, z, b.sub hz, i, b.rank, b.past ω hω z hz, rfl, ?_, h.le.trans late⟩
  intro v hv
  by_cases h' : x ω v < x ω i + 2^(j-a)
  · exact Or.inl h'
  exact Or.inr (h.le.trans (le_of_not_gt (fun g => no ⟨v, hv, le_of_not_gt h', g⟩)))

theorem record_ne (b : Branch W V x c J i) (ha : 2*A+2 ≤ 2^a)
    (path : ∀ ω ∈ W, Path (x ω) J T)
    (same : ∀ ω ∈ V, scale (x ω) T i = n)
    (side : ∀ ω ∈ V, ∀ η ∈ V, Side (x ω) T i ↔ Side (x η) T i)
    (excl : TwoStart.DirectExclusion (Alternative W x c J) A)
    (hz : z ∈ V) (last : ∀ w ∈ V, x w i ≤ x z i)
    (hω : ω ∈ V) (hη : η ∈ V) (lt : x ω i < x η i) (k R n₀ : ℕ) :
    record x c J i k R a n₀ n (x z i) ω ≠ record x c J i k R a n₀ n (x z i) η := by
  intro eq
  let D := x η i - x ω i
  let j := Nat.log 2 D
  let d := x z i - x ω i
  let e := x z i - x η i
  have hd : d = e + D := by
    have := last η hη
    unfold d e D
    omega
  have hD : 0 < D := Nat.sub_pos_of_lt lt
  have h₁ : 2^j ≤ D := Nat.pow_log_le_self _ hD.ne'
  have h₂ : D < 2^(j+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hj : j < n+1 := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hD.ne').mpr
    (b.spread path same side ω hω η hη)
  have bits :
      digit (marked (x ω) J i k R a n₀ n d) d j =
      digit (marked (x η) J i k R a n₀ n e) e j :=
    congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
  obtain ⟨m₁, m₂⟩ := both_unmarked (show 2^j ≤ d-e by omega)
    (show d-e < 2^(j+1) by omega) bits
  obtain ⟨mid, large, no₁⟩ := unmarked_quiet (Nat.le_of_lt_succ hj) m₁
  have no₂ := (unmarked_quiet (Nat.le_of_lt_succ hj) m₂).2.2
  have hd' : 2^(j+a+1) ≤ d := le_of_not_gt (fun h => large ⟨by omega, h⟩)
  have hr : 2^(j+a) ≤ e := by
    have hja : a ≥ 1 := by
      by_contra! az
      have : a = 0 := by omega
      subst a
      rw [pow_zero] at ha
      omega
    have : (2:ℕ)^(j+1) ≤ 2^(j+a) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hd'
    omega
  have hl : 2^(j+a) ≤ d := by omega
  have hxl : x ω i + 2^(j+a) ≤ x z i := by
    have := last ω hω
    unfold d at hl
    omega
  have hxr : x η i + 2^(j+a) ≤ x z i := by
    have := last η hη
    unfold e at hr
    omega
  have hj' : a ≤ j := by have := mid.1; omega
  have hs := direct_size ha hj' h₁ h₂
  exact excl _ _ _ _ (silent_alternative b hω hz no₁ hxl)
    (silent_alternative b hη hz no₂ hxr) lt (Nat.one_le_iff_ne_zero.mpr (by positivity)) hs.1 hs.2

theorem record_inj (b : Branch W V x c J i) (ha : 2*A+2 ≤ 2^a)
    (path : ∀ ω ∈ W, Path (x ω) J T)
    (same : ∀ ω ∈ V, scale (x ω) T i = n)
    (side : ∀ ω ∈ V, ∀ η ∈ V, Side (x ω) T i ↔ Side (x η) T i)
    (excl : TwoStart.DirectExclusion (Alternative W x c J) A)
    (hz : z ∈ V) (last : ∀ w ∈ V, x w i ≤ x z i) (k R n₀ : ℕ) :
    Set.InjOn (record x c J i k R a n₀ n (x z i)) (↑V : Set Ω) := by
  intro ω hω η hη eq
  have samepos : x ω i = x η i := by
    rcases lt_trichotomy (x ω i) (x η i) with lt | he | gt
    · exact (record_ne b ha path same side excl hz last hω hη lt k R n₀ eq).elim
    · exact he
    · exact (record_ne b ha path same side excl hz last hη hω gt k R n₀ eq.symm).elim
  have samec : c ω i = c η i := congrArg Prod.fst eq
  apply b.sep ω hω η hη
  simp [Extraction.Agrees, code, samepos, samec]

end Erdos1110.LongWait.Direct

end
end LongWaitDirectLists

section ExtractionMarks

/-!
A finite proof of the local test for prefix maxima. Each interval estimate uses
one common earlier prefix, with at most one observation per local symbol list.
In particular the two-start test needs only the cardinality of such a set.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W V : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
variable {a b n : ℕ} {x y z : Ω} {B : ℝ}

@[refl] theorem Agrees.refl (c : Ω → ℕ → Α) (a b : ℕ) (x : Ω) :
    Agrees c a b x x := fun _ _ => rfl

@[symm] theorem Agrees.symm (h : Agrees c a b x y) :
    Agrees c a b y x := fun i hi => (h i hi).symm

theorem Agrees.trans (h : Agrees c a b x y) (g : Agrees c a b y z) :
    Agrees c a b x z := fun i hi => (h i hi).trans (g i hi)

theorem Agrees.append (h : Agrees c 0 a x y) (g : Agrees c a b x y) :
    Agrees c 0 b x y := by
  intro i hi
  rcases mem_Ico.mp hi with ⟨hi0, hib⟩
  exact if ha : i < a then h i (mem_Ico.mpr ⟨hi0, ha⟩)
    else g i (mem_Ico.mpr ⟨le_of_not_gt ha, hib⟩)

theorem Separated.subset (h : Separated c a b W) (hs : V ⊆ W) :
    Separated c a b V := fun x hx y hy => h x (hs hx) y (hs hy)

theorem le_partition (hV : V ⊆ W) (hsep : Separated c 0 n V) (w : Ω → ℕ → ℝ) :
    (∑ x ∈ V, ∏ i ∈ range n, w x i) ≤ partition W c w n := by
  unfold partition
  exact Finset.le_sup' (f := fun U : Finset Ω => ∑ x ∈ U, ∏ i ∈ range n, w x i)
    (mem_filter.mpr ⟨mem_powerset.mpr hV, hsep⟩)

theorem partition_le
    (h : ∀ V : Finset Ω, V ⊆ W → Separated c 0 n V →
      (∑ x ∈ V, ∏ i ∈ range n, w x i) ≤ B) :
    partition W c w n ≤ B := by
  unfold partition
  refine (Finset.sup'_le_iff _ _).mpr ?_
  intro V hV
  obtain ⟨hs, hsep⟩ := mem_filter.mp hV
  exact h V (mem_powerset.mp hs) hsep

theorem partition_pos (c : Ω → ℕ → Α) (hW : W.Nonempty)
    (hw : ∀ ω ∈ W, ∀ i < n, 0 < w ω i) : 0 < partition W c w n := by
  obtain ⟨x, hx⟩ := hW
  have hs : Separated c 0 n {x} := by
    intro y hy z hz _
    exact (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm
  apply lt_of_lt_of_le _ (le_partition (singleton_subset_iff.mpr hx) hs w)
  rw [sum_singleton]
  exact prod_pos fun i hi => hw x hx i (mem_range.mp hi)

theorem partition_zero_le (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) :
    partition W c w 0 ≤ 1 := by
  apply partition_le
  intro V _ h
  have hc : V.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
    h x hx y hy (by simp [Agrees])
  simpa using (show (V.card : ℝ) ≤ 1 from by exact_mod_cast hc)

theorem partition_zero (hW : W.Nonempty) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) :
    partition W c w 0 = 1 := by
  refine le_antisymm (partition_zero_le W c w) ?_
  obtain ⟨x, hx⟩ := hW
  have hs : Separated c 0 0 {x} := by
    intro y hy z hz _
    exact (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm
  simpa using le_partition (singleton_subset_iff.mpr hx) hs w

/-- Select a largest earlier product from each class of equal earlier prefixes. -/
private theorem extract_prefix {f g : Ω → ℝ} (f0 : ∀ x ∈ W, 0 ≤ f x)
    (g0 : ∀ x ∈ W, 0 ≤ g x)
    (bound : ∀ S : Finset Ω, S ⊆ W →
       (∀ x ∈ S, ∀ y ∈ S, Agrees c 0 a x y) → Separated c a b S → ∑ x ∈ S, g x ≤ B)
    (V : Finset Ω) (hs : V ⊆ W) (sep : Separated c 0 b V) :
    ∃ U : Finset Ω, U ⊆ V ∧ Separated c 0 a U ∧
      (∑ x ∈ V, f x * g x) ≤ (∑ x ∈ U, f x) * B := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with he|hn
    · subst V
      exact ⟨∅, Subset.rfl, by simp [Separated], by simp⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image V f hn
    let p : Ω → Prop := Agrees c 0 a x
    let S := V.filter p
    let T := V.filter (fun y => ¬p y)
    have sV : S ⊆ V := filter_subset _ _
    have tV : T ⊆ V := filter_subset _ _
    have xnot : x ∉ T := fun ht => (mem_filter.mp ht).2 (Agrees.refl c 0 a x)
    have tlt : T ⊂ V := ⟨tV, fun h => xnot (h hx)⟩
    obtain ⟨U, hu, hsep, hsum⟩ := ih T tlt (tV.trans hs) (sep.subset tV)
    have uv : U ⊆ V := hu.trans tV
    have pu : ∀ y ∈ U, ¬Agrees c 0 a x y := fun y hy => (mem_filter.mp (hu hy)).2
    refine ⟨insert x U, insert_subset hx uv, ?_, ?_⟩
    · intro y hy z hz h
      rcases mem_insert.mp hy with hyx|hyU <;> rcases mem_insert.mp hz with hzx|hzU
      · exact hyx.trans hzx.symm
      · subst y
        exact (pu z hzU h).elim
      · subst z
        exact (pu y hyU h.symm).elim
      · exact hsep y hyU z hzU h
    · have same : ∀ y ∈ S, ∀ z ∈ S, Agrees c 0 a y z := by
        intro y hy z hz
        have hxy : Agrees c 0 a x y := (mem_filter.mp hy).2
        exact hxy.symm.trans (mem_filter.mp hz).2
      have hloc : Separated c a b S := fun y hy z hz h =>
        sep y (sV hy) z (sV hz) ((same y hy z hz).append h)
      have hfirst : (∑ y ∈ S, f y * g y) ≤ f x * B := by
        calc
          _ ≤ ∑ y ∈ S, f x * g y := sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_right (hmax y (sV hy)) (g0 y (hs (sV hy)))
          _ = f x * ∑ y ∈ S, g y := (mul_sum _ _ _).symm
          _ ≤ f x * B := mul_le_mul_of_nonneg_left
            (bound S (sV.trans hs) same hloc) (f0 x (hs hx))
      rw [sum_insert (show x ∉ U from fun h => xnot (hu h)), add_mul,
        ← sum_filter_add_sum_filter_not V p]
      exact add_le_add hfirst hsum

/-- The local sum may depend on the actual earlier prefix, provided its
bound is uniform. This form also allows zero weights. -/
theorem partition_mul_bound (hw : ∀ ω ∈ W, ∀ i < b, 0 ≤ w ω i)
    (hab : a ≤ b) (hB : 0 ≤ B)
    (bound : ∀ V : Finset Ω, V ⊆ W →
      (∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y) → Separated c a b V →
      (∑ x ∈ V, ∏ i ∈ Ico a b, w x i) ≤ B) :
    partition W c w b ≤ partition W c w a * B := by
  apply partition_le
  intro V hs hsep
  have f0 : ∀ x ∈ W, 0 ≤ ∏ i ∈ range a, w x i :=
    fun x hx => prod_nonneg fun i hi => hw x hx i ((mem_range.mp hi).trans_le hab)
  have g0 : ∀ x ∈ W, 0 ≤ ∏ i ∈ Ico a b, w x i :=
    fun x hx => prod_nonneg fun i hi => hw x hx i (mem_Ico.mp hi).2
  obtain ⟨U, hu, husep, h⟩ := extract_prefix f0 g0 bound V hs hsep
  simp_rw [prod_range_mul_prod_Ico _ hab] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_partition (hu.trans hs) husep w) hB)

theorem sum_mark (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, mark W c w i) =
      Real.log (partition W c w b) - Real.log (partition W c w a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, ih, mark, add_comm, sub_add_sub_cancel]

theorem sum_mark_range (hW : W.Nonempty) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, mark W c w i) = Real.log (partition W c w n) := by
  rw [← Nat.Ico_zero_eq_range, sum_mark _ _ _ n.zero_le, partition_zero hW,
    Real.log_one, sub_zero]

theorem mark_le_of_weight (hW : W.Nonempty)
    (hw : ∀ ω ∈ W, ∀ i < b, 0 < w ω i ∧ w ω i ≤ 1) (hab : a ≤ b)
    (hbound : ∀ V : Finset Ω, V ⊆ W →
      (∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y) → Separated c a b V →
      (∑ x ∈ V, ∏ i ∈ Ico a b, w x i) ≤ Real.exp B) :
    ∑ i ∈ Ico a b, mark W c w i ≤ B := by
  have hb : 0 < partition W c w b := partition_pos c hW fun x hx i hi => (hw x hx i hi).1
  have ha : 0 < partition W c w a :=
    partition_pos c hW fun x hx i hi => (hw x hx i (hi.trans_le hab)).1
  have h := partition_mul_bound (fun x hx i hi => (hw x hx i hi).1.le) hab
    (Real.exp_pos B).le hbound
  rw [sum_mark W c w hab, sub_le_iff_le_add, add_comm, ← Real.log_exp B,
    ← Real.log_mul ha.ne' (Real.exp_pos B).ne']
  exact Real.log_le_log hb h

theorem mark_le_of_card (hW : W.Nonempty)
    (hw : ∀ ω ∈ W, ∀ i < b, 0 < w ω i ∧ w ω i ≤ 1) (hab : a ≤ b)
    (hbound : ∀ V : Finset Ω, V ⊆ W →
      (∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y) → Separated c a b V →
      (V.card : ℝ) ≤ Real.exp B) :
    ∑ i ∈ Ico a b, mark W c w i ≤ B := by
  apply mark_le_of_weight hW hw hab
  intro V hs hpre hsep
  calc
    _ ≤ ∑ _x ∈ V, (1 : ℝ) := sum_le_sum fun x hx => prod_le_one₀
      (fun i hi => (hw x (hs hx) i (mem_Ico.mp hi).2).1.le)
      (fun i hi => (hw x (hs hx) i (mem_Ico.mp hi).2).2)
    _ = V.card := by simp
    _ ≤ _ := hbound V hs hpre hsep

/-- One-slot cap for use in finite selection. -/
theorem mark_cap [Fintype Α] [Nonempty Α] (hW : W.Nonempty)
    (hw : ∀ ω ∈ W, ∀ j < n, 0 < w ω j ∧ w ω j ≤ 1) (c : Ω → ℕ → Α) (hi : a < n) :
    mark W c w a ≤ Real.log (Fintype.card Α) := by
  rw [← sum_singleton (mark W c w) a, ← Nat.Ico_succ_singleton]
  apply mark_le_of_card hW (fun x hx i hj => hw x hx i (hj.trans_le hi)) (Nat.le_succ a)
  intro V _ _ sep
  rw [Real.exp_log (by exact_mod_cast Fintype.card_pos (α := Α))]
  have h : Set.InjOn (fun x => c x a) (↑V : Set Ω) := by
    intro x hx y hy hxy
    exact sep x hx y hy (by simpa [Agrees] using hxy)
  have hv := card_image_of_injOn h
  have ht := card_le_univ (V.image fun x => c x a)
  rw [hv] at ht
  exact_mod_cast ht

end Erdos1110.Extraction

end ExtractionMarks

section ExtractionTree

/-!
Fixed-record bound for the deterministic sector. A record fixes the long
ranks. Sum a local product over each intervening segment and a reference
mass at each long rank. The admissible next symbols may depend arbitrarily
on the actual earlier word.
-/

open Finset
open scoped Classical

namespace Erdos1110.Extraction

variable {Ω Α : Type*} {W V : Finset Ω} {c : Ω → ℕ → Α}
variable {q w : Ω → ℕ → ℝ} {B C : ℝ} {n : ℕ} {L : Finset ℕ} {fee : ℕ → ℝ}

/-- Compose the interval estimates through each exceptional rank. Charge
one fixed loss C per segment by charging at the long ranks and once more.
The fee at each of those ranks equals C. -/
theorem segment_chain {P : ℕ → ℝ} (start : P 0 ≤ 1) (pay : ∀ i ∈ L, fee i = C)
    (step : ∀ i ∈ L, i < n → P (i + 1) ≤ P i)
    (span : ∀ a b : ℕ, a ≤ b → b ≤ n → (∀ i ∈ Ico a b, i ∉ L) →
      P b ≤ P a * Real.exp (C + ∑ i ∈ Ico a b, fee i)) :
    P n ≤ Real.exp (C + ∑ i ∈ range n, fee i) := by
  suffices h : ∀ b ≤ n, P b ≤ Real.exp (C + ∑ i ∈ range b, fee i) from h n le_rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    let s := L.filter (· < b)
    rcases s.eq_empty_or_nonempty with he|hs
    · have hno : ∀ i ∈ Ico 0 b, i ∉ L := by
        intro i hi hil
        have h : i ∈ s := mem_filter.mpr ⟨hil, (mem_Ico.mp hi).2⟩
        simp [he] at h
      have h := span 0 b b.zero_le hb hno
      rw [Nat.Ico_zero_eq_range] at h
      exact h.trans (mul_le_of_le_one_left (Real.exp_pos _).le start)
    · let j := s.max' hs
      have hj : j ∈ s := s.max'_mem hs
      obtain ⟨hjl, hjb⟩ := mem_filter.mp hj
      have hjb' : j + 1 ≤ b := hjb
      have hno : ∀ i ∈ Ico (j + 1) b, i ∉ L := by
        intro i hi hil
        obtain ⟨hji, hib⟩ := mem_Ico.mp hi
        exact Nat.not_lt_of_ge (s.le_max' i (mem_filter.mpr ⟨hil, hib⟩)) hji
      apply (span _ _ hjb' hb hno).trans
      have hprefix := (step j hjl (lt_of_lt_of_le hjb hb)).trans (ih j hjb (Nat.le_of_lt (lt_of_lt_of_le hjb hb)))
      apply (mul_le_mul_of_nonneg_right hprefix (Real.exp_pos _).le).trans
      rw [← Real.exp_add, ← sum_range_add_sum_Ico fee hjb', sum_range_succ,
        pay j hjl]
      simp only [add_assoc, le_refl]

/-- A local bound at one specified past, directly over representatives of
different strings of symbols. -/
def LocalBound (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (a b : ℕ) (B : ℝ) : Prop :=
  ∀ V : Finset Ω, V ⊆ W → (∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y) →
    Separated c a b V → (∑ x ∈ V, ∏ i ∈ Ico a b, w x i) ≤ B

/-- At exceptional ranks use the reference masses instead of the original weights. -/
noncomputable def mixed (L : Finset ℕ) (w q : Ω → ℕ → ℝ) (x : Ω) (i : ℕ) : ℝ :=
  if i ∈ L then q x i else w x i

theorem mixed_nonneg (hw : ∀ x ∈ W, ∀ i < n, 0 ≤ w x i ∧ w x i ≤ 1)
    (hq : ∀ x ∈ W, ∀ i ∈ L, 0 ≤ q x i) (x : Ω) (hx : x ∈ W) (i : ℕ) (hi : i < n) :
    0 ≤ mixed L w q x i := by
  unfold mixed
  split
  next h => exact hq x hx i h
  next => exact (hw x hx i hi).1

/-- Composing the segment estimates while using the genuine past of each
long rank. The reference bounds are only needed on the respective pasts. -/
theorem mixed_partition (hw : ∀ x ∈ W, ∀ i < n, 0 ≤ w x i ∧ w x i ≤ 1)
    (hq : ∀ x ∈ W, ∀ i ∈ L, 0 ≤ q x i) (pay : ∀ i ∈ L, fee i = C)
    (mass : ∀ i ∈ L, i < n → LocalBound W c q i (i + 1) 1)
    (body : ∀ a b : ℕ, a ≤ b → b ≤ n → (∀ i ∈ Ico a b, i ∉ L) →
      LocalBound W c w a b (Real.exp (C + ∑ i ∈ Ico a b, fee i))) :
    partition W c (mixed L w q) n ≤ Real.exp (C + ∑ i ∈ range n, fee i) := by
  apply segment_chain (P := partition W c (mixed L w q)) (partition_zero_le _ _ _) pay
  · intro i hi hin
    have hstep : LocalBound W c (mixed L w q) i (i + 1) 1 := by
      intro V hs same sep
      simpa only [Nat.Ico_succ_singleton, prod_singleton, mixed, ite_eq_left hi]
        using mass i hi hin V hs same sep
    simpa using partition_mul_bound
      (fun x hx j hj => mixed_nonneg hw hq x hx j (hj.trans_le hin)) (Nat.le_succ i)
      zero_le_one hstep
  · intro a b hab hb hno
    apply partition_mul_bound (fun x hx j hj => mixed_nonneg hw hq x hx j (hj.trans_le hb))
      hab (Real.exp_pos _).le
    intro V hs same sep
    refine le_trans (le_of_eq ?_) (body a b hab hb hno V hs same sep)
    exact sum_congr rfl fun x _ => prod_congr rfl fun i hi => ite_eq_right (hno i hi)

theorem product_le_mixed (hL : L ⊆ range n)
    (hw : ∀ x ∈ W, ∀ i < n, 0 ≤ w x i ∧ w x i ≤ 1)
    (hq : ∀ x ∈ W, ∀ i ∈ L, 0 ≤ q x i)
    (cost : ∀ x ∈ W, Real.exp (-B) ≤ ∏ i ∈ L, q x i) (x : Ω) (hx : x ∈ W) :
    (∏ i ∈ range n, w x i) ≤ Real.exp B * ∏ i ∈ range n, mixed L w q x i := by
  rw [mul_comm, ← div_le_iff₀ (Real.exp_pos B), div_eq_mul_inv, ← Real.exp_neg]
  have h0 : 0 ≤ ∏ i ∈ range n, w x i :=
    prod_nonneg fun i hi => (hw x hx i (mem_range.mp hi)).1
  refine (mul_le_mul_of_nonneg_left (cost x hx) h0).trans ?_
  have hfilter : (range n).filter (· ∈ L) = L := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨hL hi, hi⟩⟩
  rw [show (∏ i ∈ L, q x i) = ∏ i ∈ range n, if i ∈ L then q x i else 1 by
    rw [← prod_filter, hfilter], ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i hi
    apply mul_nonneg (hw x hx i (mem_range.mp hi)).1
    split
    next h => exact hq x hx i h
    next => exact zero_le_one
  · intro i hi
    unfold mixed
    split
    next h =>
      exact mul_le_of_le_one_left (hq x hx i h) (hw x hx i (mem_range.mp hi)).2
    next => exact (mul_one _).le

/-- The fixed-record estimate. No independence or prior probability on the
observations is assumed. Empty sets and zero products are permitted. -/
theorem fixed_record_bound (hL : L ⊆ range n)
    (hw : ∀ x ∈ W, ∀ i < n, 0 ≤ w x i ∧ w x i ≤ 1)
    (hq : ∀ x ∈ W, ∀ i ∈ L, 0 ≤ q x i)
    (cost : ∀ x ∈ W, Real.exp (-B) ≤ ∏ i ∈ L, q x i)
    (pay : ∀ i ∈ L, fee i = C)
    (mass : ∀ i ∈ L, i < n → LocalBound W c q i (i + 1) 1)
    (body : ∀ a b : ℕ, a ≤ b → b ≤ n → (∀ i ∈ Ico a b, i ∉ L) →
      LocalBound W c w a b (Real.exp (C + ∑ i ∈ Ico a b, fee i))) :
    partition W c w n ≤ Real.exp (B + (C + ∑ i ∈ range n, fee i)) := by
  rw [Real.exp_add]
  apply partition_le
  intro V hs sep
  calc
    _ ≤ ∑ x ∈ V, Real.exp B * ∏ i ∈ range n, mixed L w q x i :=
      sum_le_sum fun x hx => product_le_mixed hL hw hq cost x (hs hx)
    _ = Real.exp B * ∑ x ∈ V, ∏ i ∈ range n, mixed L w q x i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_partition hs sep _).trans (mixed_partition hw hq pay mass body)) (Real.exp_pos _).le

end Erdos1110.Extraction

end ExtractionTree

section LongWaitDirectMass

/-! Product weights on sparse records. The marks may use information from
the future, since their weights need only sum to at most one on arbitrary
representatives of distinct next symbols. -/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait.Direct

variable {Ω Α : Type*} {W V : Finset Ω} {x : Ω → ℕ → ℕ} {c : Ω → ℕ → Α}
variable {T J n A a i k R b n₀ : ℕ} {D g δ : ℝ}

def weight (g : ℝ) : Digit → ℝ
  | none => 1
  | some _ => Real.exp (-g)

theorem weight_nonneg (g : ℝ) (d : Digit) : 0 ≤ weight g d := by
  cases d <;> simp [weight, (Real.exp_pos _).le]

theorem weight_sum (hd : 4 * Real.exp (-g) ≤ δ) :
    ∑ d : Digit, weight g d ≤ Real.exp δ := by
  rw [Fintype.sum_option]
  simp only [weight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith [Real.add_one_le_exp δ]

theorem record_weight (g : ℝ) (x : ℕ → ℕ) (J i k R a n₀ n d : ℕ) :
    (∏ j : Fin (n+1), weight g (digit (marked x J i k R a n₀ n d) d j)) =
      Real.exp (-(g * (marked x J i k R a n₀ n d).card)) := by
  let M := marked x J i k R a n₀ n d
  have sub : M ⊆ range (n+1) := filter_subset _ _
  have he (j : ℕ) : weight g (digit M d j) = Real.exp (if j ∈ M then -g else 0) := by
    by_cases h : j ∈ M <;> simp [weight, digit, h]
  have hf : (range (n+1)).filter (· ∈ M) = M := by
    ext j
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  rw [Fin.prod_univ_eq_prod_range (fun j => weight g (digit M d j)) (n+1)]
  simp only [he, ← Real.exp_sum, ← sum_filter, hf, sum_const, nsmul_eq_mul]
  change Real.exp ((M.card:ℝ)* -g) = Real.exp (-(g * M.card))
  rw [mul_neg, mul_comm]

theorem all_records (Α : Type*) [Fintype Α] (n : ℕ)
    (hd : 4 * Real.exp (-g) ≤ δ) :
    (∑ z : Α × (Fin (n+1) → Digit), ∏ j, weight g (z.2 j)) ≤
        (Fintype.card Α : ℝ) * Real.exp (δ * (n+1 : ℕ)) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Fintype.prod_sum (κ := fun _ : Fin (n+1) => Digit) (fun _ d => weight g d)]
  rw [prod_const, card_univ, Fintype.card_fin, mul_comm δ, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => weight_nonneg _ _) (weight_sum hd) _

theorem record_sum [Fintype Α] (hd : 4 * Real.exp (-g) ≤ δ)
    (t : ℕ) (inj : Set.InjOn (record x c J i k R a n₀ n t) (↑V : Set Ω)) :
    (∑ ω ∈ V, Real.exp (-(g * (marked (x ω) J i k R a n₀ n (t - x ω i)).card))) ≤
        (Fintype.card Α : ℝ) * Real.exp (δ * (n+1 : ℕ)) := by
  let r := record x c J i k R a n₀ n t
  let w : Α × (Fin (n+1) → Digit) → ℝ := fun z => ∏ j, weight g (z.2 j)
  have h : ∑ z ∈ V.image r, w z ≤ ∑ z, w z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      prod_nonneg (fun j _ => weight_nonneg _ _)
  rw [sum_image inj] at h
  refine le_trans ?_ (h.trans (all_records Α n hd))
  exact sum_le_sum fun ω _ => (record_weight g (x ω) J i k R a n₀ n (t - x ω i)).ge

def fixed (n₀ a R : ℕ) : ℕ := n₀ + 3*a + R + 3

def overhead (D g δ : ℝ) (n₀ a R : ℕ) : ℝ := D + g * fixed n₀ a R + δ

def rate (g δ : ℝ) (k : ℕ) : ℝ := 2 * δ + g * (k:ℝ)⁻¹

def charge (x : ℕ → ℕ) (T J k R a n₀ : ℕ) (D g δ : ℝ) (i : ℕ) : ℝ :=
  overhead D g δ n₀ a R + rate g δ k * scale x T i +
    g * payments x J i k R a n₀ (scale x T i)

def mass (x : Ω → ℕ → ℕ) (T J k R a n₀ : ℕ) (D g δ : ℝ) (ω : Ω) (i : ℕ) : ℝ :=
  Real.exp (-charge (x ω) T J k R a n₀ D g δ i)

theorem marked_rate (x : ℕ → ℕ) (J i R a n₀ n d : ℕ) (hk : 8 ≤ k) :
    ((marked x J i k R a n₀ n d).card:ℝ) ≤
      (fixed n₀ a R:ℝ) + (k:ℝ)⁻¹ * n + payments x J i k R a n₀ n := by
  have hs : (↑(4 * slice k n : ℕ) : ℝ) ≤ (k:ℝ)⁻¹ * n := by
    rw [le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast slice_le k n
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_marked x J i k R a n₀ n d)
  change _ ≤ (↑(fixed n₀ a R + 4*slice k n + payments x J i k R a n₀ n : ℕ) : ℝ) at h
  rw [Nat.cast_add, Nat.cast_add] at h
  exact h.trans (add_le_add (add_le_add le_rfl hs) le_rfl)

theorem homogeneous [Fintype Α] (b : Branch W V x c J i) (ha : 2*A+2 ≤ 2^a)
    (path : ∀ ω ∈ W, Path (x ω) J T)
    (same : ∀ ω ∈ V, scale (x ω) T i = n)
    (side : ∀ ω ∈ V, ∀ η ∈ V, Side (x ω) T i ↔ Side (x η) T i)
    (excl : TwoStart.DirectExclusion (Alternative W x c J) A)
    (hk : 8 ≤ k) (hg : 0 ≤ g) (hd : 4 * Real.exp (-g) ≤ δ) (R n₀ : ℕ) (D : ℝ) :
    (∑ ω ∈ V, mass x T J k R a n₀ D g δ ω i) ≤
      (Fintype.card Α:ℝ) * Real.exp (-D) * Real.exp (-δ) ^ n := by
  rcases V.eq_empty_or_nonempty with rfl | hv
  · rw [sum_empty]; positivity
  obtain ⟨z, hz, last⟩ := exists_max_image V (fun ω => x ω i) hv
  have hrec := record_sum hd _ (record_inj b ha path same side excl hz last k R n₀)
  let r := Real.exp (-D - δ * n - δ * (n+1 : ℕ))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hrec (show 0 ≤ r from (Real.exp_pos _).le)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun ω hω => ?_
    unfold mass charge overhead rate r
    rw [same ω hω, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (marked_rate (x ω) J i R a n₀ n (x z i - x ω i) hk) hg
    rw [Nat.cast_succ]
    linarith
  · unfold r
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    exact le_of_eq (by congr 2; ring)

theorem geometric (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ∑ n ∈ range m, (1 - r) * r ^ n ≤ 1 := by
  have he : ∑ n ∈ range m, (1 - r) * r ^ n = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (pow_nonneg hr _)

theorem mass_local [Fintype Α] (path : ∀ ω ∈ W, Path (x ω) J T)
    (ha : 2*A+2 ≤ 2^a)
    (excl : TwoStart.DirectExclusion (Alternative W x c J) A)
    (hk : 8 ≤ k) (hg : 0 ≤ g) (hd : 4 * Real.exp (-g) ≤ δ)
    (norm : 2 * ((Fintype.card Α:ℝ) * Real.exp (-D)) ≤ 1 - Real.exp (-δ))
    (R n₀ : ℕ) (hi : i < J) :
    Extraction.LocalBound W (code x c) (mass x T J k R a n₀ D g δ) i (i+1) 1 := by
  intro V sub past sep
  have b : Branch W V x c J i := ⟨sub, hi, past, sep⟩
  have hmap (ω : Ω) (_hω : ω ∈ V) : scale (x ω) T i ∈ range (T+1) := by
    rw [mem_range]
    have h : scale (x ω) T i ≤ T - x ω i :=
      (Nat.log_le_self _ (near (x ω) T i)).trans (min_le_right _ _)
    omega
  simp only [Nat.Ico_succ_singleton, prod_singleton]
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (geometric (Real.exp (-δ)) (Real.exp_pos _).le (T+1))
  refine sum_le_sum fun n _ => ?_
  let Y := V.filter fun ω => scale (x ω) T i = n
  have hh (S : Finset Ω) (hS : S ⊆ Y)
      (s : ∀ ω ∈ S, ∀ η ∈ S, Side (x ω) T i ↔ Side (x η) T i) :=
    homogeneous (b.mono (hS.trans (filter_subset _ _))) ha path
      (n := n) (fun ω hw => (mem_filter.mp (hS hw)).2) s excl hk hg hd R n₀ D
  refine le_trans ?_ (mul_le_mul_of_nonneg_right norm (pow_nonneg (Real.exp_pos _).le n))
  rw [← sum_filter_add_sum_filter_not Y (fun ω => Side (x ω) T i), mul_assoc, two_mul]
  exact add_le_add
    (hh _ (filter_subset _ _) (fun _ h _ h' => iff_of_true (mem_filter.mp h).2 (mem_filter.mp h').2))
    (hh _ (filter_subset _ _) (fun _ h _ h' => iff_of_false (mem_filter.mp h).2 (mem_filter.mp h').2))

end Erdos1110.LongWait.Direct

end
end LongWaitDirectMass

section LongWaitDirectFee

/-! Charging the scales containing a later occupied slot. -/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait.Direct

variable {x : ℕ → ℕ} {J T k R n i j a v n₀ : ℕ}

/-- A large gap pays one unit. Every gap pays an additional 1/n². -/
def blockFee (k n d : ℕ) : ℝ :=
  (if cutoff k n ≤ d then (1 : ℝ) else 0) + 1 / n / n

theorem blockFee_nonneg (k n d : ℕ) : 0 ≤ blockFee k n d := by
  unfold blockFee
  split <;> positivity

private theorem span_le_sum {u v : ℕ} (huv : u ≤ v) (x : ℕ → ℕ) :
    x v ≤ x u + ∑ h ∈ Ioc u v, gap x h := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    rw [sum_Ioc_succ_top huv, gap_succ]
    omega

/-- Any block of gaps crossing one spacing interval pays at least one unit. -/
theorem blockFee_block (r : Ready k n) (hn : 0 < n) {u v : ℕ} (huv : u ≤ v)
    (hlen : x u + cutoff k n * cutoff k n ≤ x v) :
    (1 : ℝ) ≤ ∑ h ∈ Ioc u v, blockFee k n (gap x h) := by
  by_cases big : ∃ h ∈ Ioc u v, cutoff k n ≤ gap x h
  · obtain ⟨h, hh, hbig⟩ := big
    apply le_trans _ (single_le_sum
      (f := fun i => blockFee k n (gap x i)) (fun _ _ => blockFee_nonneg _ _ _) hh)
    simp only [blockFee, ite_eq_left hbig]
    exact le_add_of_nonneg_right (by positivity)
  push Not at big
  have hsum : (∑ h ∈ Ioc u v, gap x h) ≤ (Ioc u v).card * cutoff k n := by
    simpa only [sum_const, smul_eq_mul] using
      sum_le_sum (s := Ioc u v) (fun h hh => (big h hh).le)
  have hv := span_le_sum huv x
  have hsize : cutoff k n ≤ (Ioc u v).card :=
    Nat.le_of_mul_le_mul_right (by omega)
      (show 0 < cutoff k n by unfold cutoff; positivity)
  calc
    (1 : ℝ) ≤ (Ioc u v).card * (1 / (n : ℝ) / n) := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul,
        le_div_iff₀ (by positivity)]
      exact_mod_cast r.many.trans hsize
    _ = ∑ _h ∈ Ioc u v, (1 : ℝ) / n / n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun h hh => by simp [blockFee, (big h hh).not_ge]

def Reaches (x : ℕ → ℕ) (T R i v : ℕ) : Prop :=
  i < v ∧ x v < x i + 2^(scale x T i - R)

def parcel (x : ℕ → ℕ) (T k R i v : ℕ) : ℝ :=
  if Reaches x T R i v then
    blockFee k (scale x T i) (gap x v) else 0

theorem parcel_nonneg (x : ℕ → ℕ) (T k R i v : ℕ) : 0 ≤ parcel x T k R i v := by
  unfold parcel
  split
  · exact blockFee_nonneg _ _ _
  · exact le_rfl

def layers (a d : ℕ) : Finset ℕ := Icc (Nat.log 2 d - a) (Nat.log 2 d + a + 1)

theorem layers_card (a d : ℕ) : (layers a d).card ≤ 2*a+2 := by
  unfold layers
  rw [Nat.card_Icc]
  omega

theorem layers_mem {d : ℕ} (low : 2^(j-a-1) ≤ d) (high : d < 2^(j+a)) :
    j ∈ layers a d := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) low
  have h₁ := Nat.le_log_of_pow_le Nat.one_lt_two low
  have h₂ := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hd.ne').mpr high
  exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- The distance from the last point before the inner cutoff to the
witnessing point is at least the square of the large-gap threshold. -/
theorem hit_payment (hx : Path x J T) (hi : i < J)
    (ready : Ready k (scale x T i)) (mid : Middle k R a (scale x T i) j)
    (hit : Hit x J i a j) :
    (1:ℝ) ≤ ∑ v ∈ range J,
      if j ∈ layers a (x v - x i) then parcel x T k R i v else 0 := by
  obtain ⟨v, hv, hv₁, hv₂⟩ := hit
  let L := 2^(j-a-1)
  let S := (range J).filter fun h => x h < x i + L
  have hp : 0 < L := by unfold L; positivity
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi, by omega⟩
  have ne : S.Nonempty := ⟨i,hiS⟩
  let u := S.max' ne
  have huS : u ∈ S := S.max'_mem ne
  have hu := mem_range.mp (mem_filter.mp huS).1
  have hiu : i ≤ u := S.le_max' _ hiS
  have hu' : x u < x i + L := (mem_filter.mp huS).2
  have hpow : L + L = 2^(j-a) := by
    unfold L
    rw [← two_mul, ← pow_succ', show j-a-1+1 = j-a by have := mid.1; omega]
  have big : cutoff k (scale x T i) * cutoff k (scale x T i) ≤ L := by
    unfold L cutoff
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := mid.1; omega)
  have huv : u < v := hx.index_lt hu (by omega)
  have hn : 0 < scale x T i := ready.step.trans_le (Nat.div_le_self _ _)
  have hfull := blockFee_block (x := x) ready hn huv.le (by omega)
  have sub : Ioc u v ⊆ range J := fun h hh => mem_range.mpr ((mem_Ioc.mp hh).2.trans_lt hv)
  refine hfull.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_))
  · refine sum_le_sum fun h hh => ?_
    obtain ⟨huh, hhv⟩ := mem_Ioc.mp hh
    have hlt := hx.mono hhv hv
    have low : x i + L ≤ x h := by
      by_contra! h'
      have hm : h ∈ S := mem_filter.mpr ⟨mem_range.mpr (hhv.trans_lt hv), h'⟩
      exact huh.not_ge (S.le_max' _ hm)
    have layer : j ∈ layers a (x h - x i) :=
      layers_mem (show L ≤ x h - x i by omega) (by omega)
    have up : (2:ℕ)^(j+a) ≤ 2^(scale x T i - R) :=
      Nat.pow_le_pow_right (by decide) (by have := mid.2; omega)
    have reach : Reaches x T R i h := ⟨hiu.trans_lt huh, by omega⟩
    rw [ite_eq_left layer, parcel, ite_eq_left reach]
  · intro h _ _
    split
    · exact parcel_nonneg _ _ _ _ _ _
    · exact le_rfl

theorem row (hx : Path x J T) (hi : i < J)
    (ready : Ready k (scale x T i)) (R a : ℕ) :
    ((busy x J i k R a (scale x T i)).card : ℝ) ≤
      (2*(a:ℝ)+2) * ∑ v ∈ range J, parcel x T k R i v := by
  let B := busy x J i k R a (scale x T i)
  have h := sum_le_sum (s := B) fun j hj =>
    hit_payment hx hi ready (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  rw [sum_const, nsmul_eq_mul, mul_one, sum_comm] at h
  rw [mul_sum]
  refine h.trans (sum_le_sum fun v _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (B.filter (· ∈ layers a (x v - x i))).card ≤ 2*a+2 :=
    (card_le_card (show B.filter (· ∈ layers a (x v - x i)) ⊆ layers a (x v - x i)
      from fun _ h => (mem_filter.mp h).2)).trans (layers_card _ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (parcel_nonneg _ _ _ _ _ _)

theorem Reaches.gap_lt (reach : Reaches x T R i v) (hx : Path x J T) (hv : v < J) :
    gap x v < 2^(scale x T i - R) :=
  (hx.gap_le reach.1 hv).trans_lt (by have := reach.2; have := hx.lt reach.1 hv; omega)

theorem Reaches.near_eq (reach : Reaches x T R i v) (hx : Path x J T) (hv : v < J)
    (hR : 0 < R) (hr : R ≤ scale x T i) :
    near x T v = gap x v := by
  have hd : 2^(scale x T i-R) + 2^(scale x T i-R) ≤ (2:ℕ)^scale x T i := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht := (hx.scale_le (reach.1.trans hv)).trans (min_le_right _ _)
  have hs := reach.2
  have hg := reach.gap_lt hx hv
  rw [near, min_eq_left (by omega)]

theorem Reaches.sep (reach : Reaches x T R i v) (hx : Path x J T) (hv : v < J)
    (hr : R ≤ scale x T i) (hij : i < j) (hjv : j ≤ v) :
    R + scale x T j ≤ scale x T i := by
  have rj : Reaches x T R i j := ⟨hij, (hx.mono hjv hv).trans_lt reach.2⟩
  have h := (min_le_left (gap x j) (T - x j)).trans (rj.gap_lt hx (hjv.trans_lt hv)).le
  have hs : scale x T j ≤ scale x T i - R :=
    (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow Nat.one_lt_two _)
  omega

/-- Only decreasing scales can pay a fixed later endpoint. -/
theorem small_total {s : Finset ℕ} (f : ℕ → ℕ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → f j < f i)
    (b : ℕ) (hb : 0 < b) (bound : ∀ i ∈ s, b ≤ f i) :
    (∑ i ∈ s, 1 / (f i : ℝ) / f i) ≤ 2 / (b : ℝ) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp; positivity
  | insert a s ha ih =>
    have hfa := bound a (mem_insert_self _ _)
    have hf : 0 < (f a : ℝ) := Nat.cast_pos.mpr (hb.trans_le hfa)
    have hs := ih (fun i hi j hj => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (f a+1) (by omega) (fun i hi => sep i (mem_insert_of_mem hi) a (mem_insert_self _ _) (ha i hi))
    rw [sum_insert (fun h => lt_irrefl _ (ha a h))]
    refine (add_le_add le_rfl hs).trans (le_trans ?_
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) (Nat.cast_le.mpr hfa)))
    rw [Nat.cast_succ]
    have h1 : (1:ℝ) ≤ f a := by exact_mod_cast (show 1 ≤ f a from hb.trans_le hfa)
    field_simp
    linarith

/-- The displacement of at least R scales pays for one large charge. -/
theorem large_total {s : Finset ℕ} (f : ℕ → ℕ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → R + f j ≤ f i)
    (low : ∀ i ∈ s, R ≤ f i)
    (b : ℕ) (bound : ∀ i ∈ s, f i ≤ b) :
    R * s.card ≤ b := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert a s ha ih =>
    have hfa := bound a (mem_insert_self _ _)
    have hlo := low a (mem_insert_self _ _)
    have hs := ih (fun i hi j hj => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun i hi => low i (mem_insert_of_mem hi)) (f a - R)
      (fun j hj => by
        have := sep a (mem_insert_self _ _) j (mem_insert_of_mem hj) (ha j hj)
        omega)
    rw [card_insert_of_notMem (fun h => lt_irrefl _ (ha a h)), mul_add, mul_one]
    omega

theorem column (hx : Path x J T) (hv : v < J) (hk : 8 ≤ k) (hR : 0 < R)
    (s : Finset ℕ) (low : ∀ i ∈ s, R ≤ scale x T i)
    (r : ∀ i ∈ s, Ready k (scale x T i)) :
    (R:ℝ) * (∑ i ∈ s, parcel x T k R i v) ≤ 8*(k:ℝ)*scale x T v + 2 := by
  let y := s.filter fun i => Reaches x T R i v
  have yc (i : ℕ) (hi : i ∈ y) : Reaches x T R i v := (mem_filter.mp hi).2
  have yl (i : ℕ) (hi : i ∈ y) : R ≤ scale x T i := low i (mem_filter.mp hi).1
  have sep (i : ℕ) (hi : i ∈ y) (j : ℕ) (hj : j ∈ y) (hij : i < j) :
      R + scale x T j ≤ scale x T i :=
    (yc i hi).sep hx hv (yl i hi) hij (yc j hj).1.le
  have small : (R:ℝ) * (∑ i ∈ y, 1 / (scale x T i : ℝ) / scale x T i) ≤ 2 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact small_total _ (fun i hi j hj h => by have := sep i hi j hj h; omega) R hR yl
  let large (i : ℕ) : Prop := cutoff k (scale x T i) ≤ gap x v
  have big : R * (y.filter large).card ≤ 8*k*scale x T v := by
    apply large_total (scale x T)
      (fun i hi j hj => sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
      (fun i hi => yl i (mem_filter.mp hi).1)
    intro i hi
    obtain ⟨hiy, hd⟩ := mem_filter.mp hi
    have hnear := (yc i hiy).near_eq hx hv hR (yl i hiy)
    have he : slice k (scale x T i) ≤ scale x T v := by
      unfold scale
      rw [hnear]
      exact Nat.le_log_of_pow_le Nat.one_lt_two hd
    exact (le_of_slice hk (r i (mem_filter.mp hiy).1).step).trans (Nat.mul_le_mul_left _ he)
  simp only [parcel, ← sum_filter, blockFee]
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_add]
  exact add_le_add (by exact_mod_cast big) small

theorem total_payments (hx : Path x J T) (hk : 8 ≤ k) (hR : 0 < R)
    (a : ℕ) (hr : R ≤ n₀) (r : ∀ n ≥ n₀, Ready k n)
    (L : Finset ℕ) (sub : L ⊆ range J) :
    (R:ℝ) * (∑ i ∈ L, (payments x J i k R a n₀ (scale x T i) : ℝ)) ≤
      (2*(a:ℝ)+2) * (8*(k:ℝ)*(∑ v ∈ range J, (scale x T v : ℝ)) + 2*J) := by
  let s := L.filter fun i => n₀ ≤ scale x T i
  have hl (i : ℕ) (hi : i ∈ s) := (mem_filter.mp hi).2
  have h := sum_le_sum (s := s) fun i hi =>
    row hx (mem_range.mp (sub (mem_filter.mp hi).1)) (r _ (hl i hi)) R a
  rw [← mul_sum, sum_comm] at h
  have hp : (∑ i ∈ L, (payments x J i k R a n₀ (scale x T i) : ℝ)) =
      ∑ i ∈ s, ((busy x J i k R a (scale x T i)).card : ℝ) := by
    unfold s
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by unfold payments; split <;> simp
  rw [hp]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have c := sum_le_sum (s := range J) fun v hv =>
    column hx (mem_range.mp hv) hk hR s (fun i hi => hr.trans (hl i hi)) (fun i hi => r _ (hl i hi))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_comm (J:ℝ)] at c
  exact c

end Erdos1110.LongWait.Direct

end
end LongWaitDirectFee

section LongWaitDirect

/-!
The elementary long-wait bound. It uses only direct separation of rational
numbers at their common denominator scale. The resulting reference masses
are uniform over all realisations and all selected sets of ranks.
-/

open Finset
open scoped Classical
noncomputable section

namespace Erdos1110.LongWait

namespace Direct

variable {J T N k R n₀ a : ℕ} {ε g δ C : ℝ}

theorem charge_sum {x : ℕ → ℕ} (path : Path x J T)
    (hk : 8 ≤ k) (hR : 0 < R) (hg : 0 ≤ g) (hd : 0 ≤ δ)
    (hr : R ≤ n₀) (ready : ∀ n ≥ n₀, Ready k n)
    (small : rate g δ k * C + g * (R:ℝ)⁻¹ * ((2*(a:ℝ)+2)*(8*k*C+2)) ≤ ε)
    (hJ : J ≤ N)
    (budget : (∑ i ∈ range J, (scale x T i : ℝ)) ≤ C * N)
    (D : ℝ) (L : Finset ℕ) (sub : L ⊆ range J) :
    (∑ i ∈ L, charge x T J k R a n₀ D g δ i) ≤
      ε * N + overhead D g δ n₀ a R * L.card := by
  have few : (∑ i ∈ L, (scale x T i : ℝ)) ≤ C * N :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans budget
  have paid : (∑ i ∈ L, (payments x J i k R a n₀ (scale x T i) : ℝ)) ≤
      (R:ℝ)⁻¹ * (((2*(a:ℝ)+2)*(8*k*C+2))*N) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    refine (total_payments path hk hR a hr ready L sub).trans ?_
    rw [mul_assoc (2*(a:ℝ)+2), add_mul (8*(k:ℝ)*C), mul_assoc (8*(k:ℝ))]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left budget (by positivity))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) (by norm_num))) (by positivity)
  have hrpos : 0 ≤ rate g δ k := by unfold rate; positivity
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  calc
    _ ≤ (L.card:ℝ)*overhead D g δ n₀ a R + rate g δ k * (C*N) +
        g * ((R:ℝ)⁻¹ * (((2*(a:ℝ)+2)*(8*k*C+2))*N)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left few hrpos))
        (mul_le_mul_of_nonneg_left paid hg)
    _ = (rate g δ k * C + g*(R:ℝ)⁻¹*((2*(a:ℝ)+2)*(8*k*C+2))) * N +
        overhead D g δ n₀ a R * L.card := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)) le_rfl

theorem choose_large (hε : 0 < ε) (C : ℝ) :
    ∃ b : ℕ, 8 ≤ b ∧ (b:ℝ)⁻¹ * C ≤ ε := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max (8:ℝ) (C / ε))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hb
  refine ⟨b, by exact_mod_cast h₁.le, ?_⟩
  rw [inv_mul_le_iff₀ (by linarith : (0:ℝ) < b)]
  exact ((div_lt_iff₀ hε).mp h₂).le

theorem parameters (hε : 0 < ε) (C : ℝ) (a : ℕ) :
    ∃ (b k R : ℕ) (g : ℝ), 8 ≤ b ∧ 8 ≤ k ∧ 0 < R ∧ 0 ≤ g ∧
      4 * Real.exp (-g) ≤ (b:ℝ)⁻¹ ∧
      rate g (b:ℝ)⁻¹ k * C + g*(R:ℝ)⁻¹*((2*(a:ℝ)+2)*(8*k*C+2)) ≤ ε := by
  have third : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, hd⟩ := choose_large third (2*C)
  let g := Real.log (4*b)
  have gpos : 0 ≤ g := Real.log_nonneg (by
    have h : (8:ℝ) ≤ b := by exact_mod_cast hb
    linarith)
  have he : 4 * Real.exp (-g) ≤ (b:ℝ)⁻¹ := by
    unfold g
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  obtain ⟨k, hk, hk'⟩ := choose_large third (g*C)
  obtain ⟨R, hR, hR'⟩ := choose_large third (g*((2*(a:ℝ)+2)*(8*k*C+2)))
  refine ⟨b,k,R,g,hb,hk,by omega,gpos,he,?_⟩
  unfold rate
  linarith only [hd, hk', hR']

/-- One fixed overhead pays for the two sides and all labels at every scale. -/
theorem rate_exists (Α : Type*) [Fintype Α] {b : ℕ} (hb : 8 ≤ b) :
    ∃ D : ℝ, 0 ≤ D ∧ 2 * ((Fintype.card Α : ℝ) * Real.exp (-D)) ≤
      1 - Real.exp (-(b : ℝ)⁻¹) := by
  let z := 1 - Real.exp (-(b : ℝ)⁻¹)
  have hz : 0 < z := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  let D := 2 * (Fintype.card Α : ℝ) / z
  refine ⟨D, by unfold D; positivity, ?_⟩
  change 2 * ((Fintype.card Α : ℝ) * Real.exp (-D)) ≤ z
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos D), mul_comm z]
  exact (div_le_iff₀ hz).mp (show D ≤ Real.exp D by linarith [Real.add_one_le_exp D])

end Direct

/-- A pathwise reference code under the direct two-start exclusion.
No Diophantine estimates beyond rational denominator separation are used. -/
theorem reference_masses_direct {ε : ℝ} (Α : Type*) [Fintype Α]
    (hε : 0 < ε) (C : ℝ) (A : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Ω : Type*} (W : Finset Ω) (x : Ω → ℕ → ℕ) (c : Ω → ℕ → Α) (T J N : ℕ),
      (∀ ω ∈ W, Path (x ω) J T) →
      TwoStart.DirectExclusion (Alternative W x c J) A → J ≤ N →
      (∀ ω ∈ W, (∑ i ∈ range J, (scale (x ω) T i : ℝ)) ≤ C * N) →
      ∃ q : Ω → ℕ → ℝ, (∀ ω i, 0 < q ω i) ∧
        (∀ i < J, Extraction.LocalBound W (code x c) q i (i+1) 1) ∧
        (∀ ω ∈ W, ∀ L : Finset ℕ, L ⊆ range J →
          Real.exp (-(ε * N + D * L.card)) ≤ ∏ i ∈ L, q ω i) := by
  let a := 2*A+2
  have ha : 2*A+2 ≤ 2^a := Nat.lt_two_pow_self.le
  obtain ⟨b,k,R,g,hb,hk,hR,hg,hd,small⟩ := Direct.parameters hε C a
  obtain ⟨m, suit⟩ := suitable_eventually hk
  let n₀ := max m R
  have ready (n : ℕ) (hn : n₀ ≤ n) : Ready k n := suit n ((le_max_left _ _).trans hn)
  obtain ⟨D, hD, norm'⟩ := Direct.rate_exists Α hb
  refine ⟨Direct.overhead D g (b:ℝ)⁻¹ n₀ a R, by unfold Direct.overhead; positivity, ?_⟩
  intro Ω W x c T J N path excl hJ budget
  refine ⟨Direct.mass x T J k R a n₀ D g (b:ℝ)⁻¹, fun ω i => Real.exp_pos _,
    fun i hi => Direct.mass_local path ha excl hk hg hd norm' R n₀ hi, ?_⟩
  intro ω hω L hL
  have hs := Direct.charge_sum (path ω hω) hk hR hg (by positivity : 0 ≤ (b:ℝ)⁻¹)
    (le_max_right m R) ready small hJ (budget ω hω) D L hL
  unfold Direct.mass
  rw [← Real.exp_sum, sum_neg_distrib]
  exact Real.exp_le_exp.mpr (neg_le_neg hs)

end Erdos1110.LongWait

end
end LongWaitDirect
