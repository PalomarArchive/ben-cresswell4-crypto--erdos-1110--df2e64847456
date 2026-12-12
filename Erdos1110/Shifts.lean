module

public import Erdos1110.Eligibility
public import Erdos1110.Fourier
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

@[expose] public section

section SearchDefs

/-! A finite family of pivot maps on the allowed search residues. -/

open Finset Filter
open scoped Classical

namespace Erdos1110

structure Cut where
  a : ℕ
  b : ℕ
  v : ℕ
deriving DecidableEq

namespace Cut

def step (c : Cut) (p : ℕ) : ℕ := p ^ (c.a + 1)

def base (c : Cut) (p q : ℕ) : ℕ := p ^ c.a * q ^ c.b + q ^ (c.b + 1) * c.v

def value (c : Cut) (p q U : ℕ) : ℕ := c.step p * U + c.base p q

/-- Constraints on the shift, slot sizes and small represented wing. -/
structure Valid (c : Cut) (p q u x b₀ Y : ℕ) (s t η : ℝ) : Prop where
  depth : u ≤ c.a
  high : b₀ ≤ c.b
  repr : Representable p q c.v
  small : c.v < p ^ c.a
  lo : (s - 2 * η * (t - s)) * Y < (c.base p q : ℝ)
  hi : (c.base p q : ℝ) < s * Y
  room : (t - s + 2 * η * (t - s)) * Y < (c.step p : ℝ) * (q : ℝ) ^ c.b
  residue : ∀ U : ℕ, c.value p q U % p ^ u = x

end Cut

/-- The constants controlling the number of terms and search depth are
fixed before the integer cutoff Y is taken large. -/
structure SearchFamily (p q u x b₀ B Y : ℕ) (s t η ε : ℝ) (S : Finset Cut) : Prop where
  card : S.card ≤ B
  depth : ∀ c ∈ S, c.a ≤ B
  valid : ∀ c ∈ S, c.Valid p q u x b₀ Y s t η
  disjoint : ∀ c ∈ S, ∀ d ∈ S, ∀ U V : ℕ, Allowed p q U → Allowed p q V →
    c.value p q U = d.value p q V → c = d
  mass : (∑ c ∈ S, (1 : ℝ) / (c.step p : ℝ)) ≤ p
  misses : (((Icc 1 Y).filter (fun n => n % p ^ u = x ∧ s * Y < (n : ℝ) ∧
    ¬ ∃ c ∈ S, ∃ U : ℕ, Allowed p q U ∧ c.value p q U = n)).card : ℝ) ≤ ε * Y

/-- Finite exhaustion of the allowed search classes. -/
def HasSearch (p q : ℕ) : Prop :=
  ∀ (u x b₀ : ℕ), 1 ≤ u → x < p ^ u → Allowed p q x →
  ∀ s t η ε : ℝ, 0 < s → s < t → t - s ≤ s / 2 → 0 < η → η < 1/10 → 0 < ε →
    ∃ B : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ S : Finset Cut, SearchFamily p q u x b₀ B Y s t η ε S

end Erdos1110

end SearchDefs

section PivotDefs

/-! The part of an allowed progression covered by one fixed pivot. -/

namespace Erdos1110
open Finset
open scoped Classical

noncomputable def Cut.slice (c : Cut) (p q r y Y : ℕ) (s t : ℝ) : Finset ℕ :=
  (Icc 1 Y).filter (fun n => n % q ^ r = y ∧ s * Y < (n : ℝ) ∧ (n : ℝ) ≤ t * Y ∧
    ∃ U : ℕ, Allowed p q U ∧ c.value p q U = n)

end Erdos1110

end PivotDefs

section Envelope

/-! Lower bounds on the units at all sufficiently large cutoffs. -/

namespace Erdos1110
open Finset Filter Topology
open scoped Classical

noncomputable def score (p q : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  if unitSet p q n then (if Representable p q n then 1 else 0) - d else 0

/-- Lower represented proportion d among the units, with an error o(Y). -/
def UnitBound (p q : ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
    -(ε * Y) ≤ ∑ n ∈ Icc 1 Y, score p q d n

def Native (p q D : ℕ) : Prop := 0 < D ∧ ∃ r : ℕ, D ∣ (p * q) ^ r

/-- The error is measured against the whole cutoff Y. -/
def UnitEnvelope (p q : ℕ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 → UnitBound p q d →
  ∀ D H : ℕ, Native p q D → 0 < H →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
    ∀ b ∈ range D, ∀ h ∈ range H,
      -(ε * Y) ≤ ∑ n ∈ arcCell Y D H b h, score p q d n

variable {p q : ℕ} {d : ℝ}

theorem unitBound_zero (p q : ℕ) : UnitBound p q 0 := by
  intro ε hε
  filter_upwards with Y
  refine (neg_nonpos.mpr (by positivity : 0 ≤ ε * (Y : ℝ))).trans ?_
  apply sum_nonneg
  intro n _
  simp only [score, sub_zero]
  split_ifs <;> norm_num

theorem unitBound_of_eventually (h : ∀ᶠ Y : ℕ in atTop,
    0 ≤ ∑ n ∈ Icc 1 Y, score p q d n) : UnitBound p q d := by
  intro ε hε
  filter_upwards [h] with Y hY
  exact (neg_nonpos.mpr (by positivity : 0 ≤ ε * (Y : ℝ))).trans hY

theorem score_norm_le_one (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (n : ℕ) :
    ‖score p q d n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  unfold score
  split_ifs <;> constructor <;> linarith

theorem score_shift (p q Y : ℕ) (d c : ℝ) (hc : 0 ≤ c) :
    (∑ n ∈ Icc 1 Y, score p q d n) - c * Y ≤
    ∑ n ∈ Icc 1 Y, score p q (d + c) n := by
  have eq : c * Y = ∑ _n ∈ Icc 1 Y, c := by simp [mul_comm]
  rw [eq, ← sum_sub_distrib]
  refine sum_le_sum fun n _ => ?_
  unfold score
  split_ifs <;> linarith

theorem unit_misses_le (Y : ℕ) (hd : d ≤ 1) :
    (((Icc 1 Y).filter (fun n => unitSet p q n ∧ ¬ Representable p q n)).card : ℝ) ≤
      (1 - d) * Y - ∑ n ∈ Icc 1 Y, score p q d n := by
  have eq : (1 - d) * Y = ∑ _n ∈ Icc 1 Y, (1 - d) := by simp; ring
  rw [eq, ← sum_sub_distrib, ← sum_boole]
  refine sum_le_sum fun n _ => ?_
  by_cases hu : unitSet p q n <;> by_cases hr : Representable p q n <;>
    simp [score, hu, hr] <;> linarith

/-- The increment may depend on the target accuracy but is independent of d. -/
theorem unitFull_of_increment
    (step : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c ≤ ε ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 - ε → UnitBound p q d → UnitBound p q (d + c)) :
    UnitFull p q := by
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ d : ℝ, 1 - ε ≤ d ∧ d ≤ 1 ∧ UnitBound p q d := by
    obtain ⟨c, hc, hce, grow⟩ := step ε hε
    by_contra h
    have all (n : ℕ) : (n : ℝ) * c ≤ 1 ∧ UnitBound p q ((n : ℝ) * c) := by
      induction n with
      | zero => simpa using unitBound_zero p q
      | succ n ih =>
        have le : (n : ℝ) * c ≤ 1 - ε := le_of_not_ge fun hge => h ⟨_, hge, ih⟩
        rw [Nat.cast_succ, add_mul, one_mul]
        exact ⟨by linarith, grow _ (by positivity) le ih.2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
    exact (not_lt.mpr (all n).1) ((div_lt_iff₀ hc).mp hn)
  rw [UnitFull, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hlo, hd, good⟩ := near (ε / 3) (by positivity)
  filter_upwards [good (ε / 3) (by positivity), eventually_gt_atTop 0] with Y hb hY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hy : 0 < (Y : ℝ) := by exact_mod_cast hY
  rw [div_lt_iff₀ hy]
  exact (unit_misses_le (p := p) (q := q) Y hd).trans_lt (by nlinarith)

end Erdos1110

end Envelope

section UnitPartitionDefs

/-! The two forms of the lower bound used in the pivot transfer. -/

namespace Erdos1110
open Finset Filter Topology
open scoped Classical

/-- The short intervals used for the first successful pivot. Their endpoints
are fixed multiples of the cutoff, and the left endpoint is excluded. -/
def ShortBound (p q : ℕ) (d : ℝ) (S : ℕ → Prop) : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t - s ≤ s / 2 → t ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
      -(ε * Y) ≤ ∑ n ∈ (Icc 1 Y).filter
        (fun n => S n ∧ s * Y < (n : ℝ) ∧ (n : ℝ) ≤ t * Y), score p q d n

/-- A prefix bound on an arbitrary fixed mask, with error relative to Y. -/
def MaskBound (p q : ℕ) (d : ℝ) (S : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
    -(ε * Y) ≤ ∑ n ∈ (Icc 1 Y).filter S, score p q d n

end Erdos1110

end UnitPartitionDefs

section Aggregate

/-! Adding the contributions of a disjoint bank of successful pivot maps. -/

namespace Erdos1110
open Finset Filter
open scoped Classical

variable {p q u x r y B Y : ℕ} {S : Finset Cut} {s t η ε d : ℝ}

noncomputable def maskedInterval (S : ℕ → Prop) (Y : ℕ) (s t : ℝ) : Finset ℕ :=
  (Icc 1 Y).filter (fun n => S n ∧ s * Y < (n : ℝ) ∧ (n : ℝ) ≤ t * Y)

noncomputable def jointInterval (p q u x r y Y : ℕ) (s t : ℝ) : Finset ℕ :=
  maskedInterval (fun n => n % p ^ u = x ∧ n % q ^ r = y) Y s t

theorem mem_jointInterval {n : ℕ} :
    n ∈ jointInterval p q u x r y Y s t ↔
    n ∈ Icc 1 Y ∧ (n % p ^ u = x ∧ n % q ^ r = y) ∧
      s * Y < (n : ℝ) ∧ (n : ℝ) ≤ t * Y := by
  simp only [jointInterval, maskedInterval, mem_filter]

theorem SearchFamily.slices
    (bank : SearchFamily p q u x (r+1) B Y s t η ε S)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (y : ℕ) :
    (∑ c ∈ S, ∑ n ∈ c.slice p q r y Y s t, score p q d n) - ε * Y ≤
      ∑ n ∈ jointInterval p q u x r y Y s t, score p q d n := by
  let a (c : Cut) := c.slice p q r y Y s t
  let I := jointInterval p q u x r y Y s t
  let T := S.biUnion a
  have disj : (S : Set Cut).PairwiseDisjoint a := by
    intro c hc b hb ne
    apply disjoint_left.mpr
    intro n h1 h2
    obtain ⟨U, hU, eq⟩ := (mem_filter.mp h1).2.2.2.2
    obtain ⟨V, hV, eq'⟩ := (mem_filter.mp h2).2.2.2.2
    exact ne (bank.disjoint c hc b hb U V hU hV (eq.trans eq'.symm))

  have sub : T ⊆ I := by
    intro n hn
    obtain ⟨c, hc, hcn⟩ := mem_biUnion.mp hn
    obtain ⟨hnY, hq, hs, ht, U, _, rfl⟩ := mem_filter.mp hcn
    exact mem_jointInterval.mpr ⟨hnY, ⟨(bank.valid c hc).residue U, hq⟩, hs, ht⟩
  have miss : ((I \ T).card : ℝ) ≤ ε * Y := by
    refine le_trans ?_ bank.misses
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hi, hnT⟩ := mem_sdiff.mp hn
    obtain ⟨hn', ⟨hp, hq⟩, hs, ht⟩ := mem_jointInterval.mp hi
    refine mem_filter.mpr ⟨hn', hp, hs, ?_⟩
    rintro ⟨c, hc, u, hu, he⟩
    exact hnT (mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hn', hq, hs, ht, u, hu, he⟩⟩)
  have cost : -(ε * Y) ≤ ∑ n ∈ I \ T, score p q d n := by
    calc
      _ ≤ -((I \ T).card : ℝ) := neg_le_neg miss
      _ = ∑ _n ∈ I \ T, (-1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun n _ => ?_
        have bound := score_norm_le_one (p := p) (q := q) hd₀ hd₁ n
        rw [Real.norm_eq_abs] at bound
        exact (abs_le.mp bound).1
  have part := sum_sdiff sub (f := score p q d)
  change (∑ n ∈ I \ T, score p q d n) + (∑ n ∈ S.biUnion a, score p q d n) =
    ∑ n ∈ jointInterval p q u x r y Y s t, score p q d n at part
  rw [sum_biUnion disj] at part
  unfold a at part
  linarith only [part, cost]

theorem SearchFamily.total
    (bank : SearchFamily p q u x (r+1) B Y s t η ε S)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hst : s < t) (hη : 0 < η)
    (a : ℝ) (ha : 0 < a) (y : ℕ)
    (bound : ∀ c ∈ S, -(a * Y) - 2 * η * (t - s) * Y / (c.step p : ℝ) ≤
      ∑ n ∈ c.slice p q r y Y s t, score p q d n) :
    -((B * a + 2 * η * (t-s) * p + ε) * Y) ≤
    ∑ n ∈ jointInterval p q u x r y Y s t, score p q d n := by
  refine le_trans ?_ (bank.slices hd₀ hd₁ y)
  refine le_trans ?_ (sub_le_sub (sum_le_sum bound) (le_refl (ε * Y)))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have eq (c : Cut) :
      2 * η * (t - s) * Y / (c.step p : ℝ) =
        2 * η * (t - s) * Y * (1 / (c.step p : ℝ)) := by rw [← mul_div_assoc, mul_one]
  simp_rw [eq]
  rw [← mul_sum]

  have h1 := mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ B by exact_mod_cast bank.card)
      (show 0 ≤ a * Y by positivity)
  have h2 := mul_le_mul_of_nonneg_left bank.mass (show 0 ≤ 2 * η * (t-s) * Y by
    have := sub_pos.mpr hst
    positivity)
  linarith only [h1, h2]

/-- Choose the approximation inside each slice after the bank size is known. -/
theorem short_of_slices (search : HasSearch p q)
    (hu : 1 ≤ u) (hxu : x < p ^ u) (hx : Allowed p q x)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (slices : ∀ s t η : ℝ, 0 < s → s < t → t ≤ 1 → 0 < η →
      ∀ B : ℕ, ∀ a : ℝ, 0 < a → ∀ᶠ Y : ℕ in atTop,
        ∀ c : Cut, c.a ≤ B → c.Valid p q u x (r+1) Y s t η →
        -(a * Y) - 2 * η * (t - s) * Y / (c.step p : ℝ) ≤
          ∑ n ∈ c.slice p q r y Y s t, score p q d n) :
    ShortBound p q d (fun n => n % p ^ u = x ∧ n % q ^ r = y) := by
  intro s t hs hst hlen ht ε he
  let η := min (1/20 : ℝ) (ε / (8 * (2 * (t-s) * p + 1)))
  have hi := sub_pos.mpr hst
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)

  have hb : η * (8 * (2 * (t-s) * p + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 8 * (2 * (t-s) * p + 1))).mp (min_le_right _ _)
  obtain ⟨B, cover⟩ := search u x (r+1) hu hxu hx s t η (ε/4) hs hst hlen hη hη'
    (by positivity)
  let a := ε / (4 * (B + 1 : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have eqa : a * (4 * (B + 1 : ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [cover, slices s t η hs hst ht hη B a ha] with Y hY bound
  obtain ⟨S, bank⟩ := hY
  refine le_trans ?_ (bank.total hd₀ hd₁ hst hη a ha y fun c hc =>
      bound c (bank.depth c hc) (bank.valid c hc))
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [eqa, hb, ha, hη, he]

end Erdos1110

end Aggregate

section PivotTransfer

/-!
# Transfer along a first successful cut

Take the prefix through the *right* terminal endpoint. Only the omitted
initial segment costs anything. Its cardinality has an exact real upper
bound, so this step has no remainder depending on the number of cuts.
-/

namespace Erdos1110
open Finset Filter
open scoped Classical

variable {p q u x r y Y U B : ℕ} {d s t η : ℝ} {c : Cut}

/-- A positive depth detects every condition on the search residue. -/
theorem Allowed.transfer_residue {n : ℕ} (hu : 1 ≤ u) (h : n % p ^ u = x) :
    Allowed p q n ↔ Allowed p q x := by
  have hd : p ∣ p ^ u := by simpa only [pow_one] using pow_dvd_pow p hu
  apply Allowed.congr
  rw [Nat.ModEq, ← h, Nat.mod_mod_of_dvd n hd]

/-- Precomposition by a multiplier coprime to the modulus preserves the
family of residue masks. Empty masks cause no difficulty. -/
theorem maskBound_mul_mod {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m)
    (bound : ∀ z < m, MaskBound p q d (fun n => n % m = z)) (y : ℕ) :
    MaskBound p q d (fun n => (a * n) % m = y) := by
  by_cases hy : ∃ w : ℕ, (a * w) % m = y
  · obtain ⟨w, rfl⟩ := hy
    have eq : (fun n => (a * n) % m = (a * w) % m) = (fun n => n % m = w % m) := by
      funext n
      apply propext
      change a * n ≡ a * w [MOD m] ↔ n ≡ w [MOD m]
      exact ⟨Nat.ModEq.cancel_left_of_coprime ha.symm.gcd_eq_one, Nat.ModEq.mul_left a⟩
    rw [eq]
    exact bound _ (Nat.mod_lt _ hm)
  · intro ε hε
    filter_upwards with N
    refine (neg_nonpos.mpr (by positivity : 0 ≤ ε * (N : ℝ))).trans (le_of_eq ?_)
    symm
    apply sum_eq_zero
    intro n hn
    simp only [mem_filter] at hn
    exact (hy ⟨n, hn.2⟩).elim

private lemma maskBound_apply {S : ℕ → Prop} [DecidablePred S] (h : MaskBound p q d S)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, -(ε * N) ≤ ∑ n ∈ (Icc 1 N).filter S, score p q d n := by
  filter_upwards [h ε he] with N hN
  refine hN.trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl)))
  ext n
  simp only [mem_filter]

namespace Cut

private lemma step_pos (c : Cut) (hp : 1 < p) : 0 < (c.step p : ℝ) := by
  exact_mod_cast (show 0 < c.step p from Nat.pow_pos (by omega))

private lemma cast_value (c : Cut) (p q U : ℕ) :
    (c.value p q U : ℝ) = (c.step p : ℝ) * U + c.base p q := by
  simp only [value, Nat.cast_add, Nat.cast_mul]

private lemma value_mod_step (c : Cut) (p q U : ℕ) {k : ℕ} (hk : k ≤ c.b) :
    c.value p q U % q ^ k = (c.step p * U) % q ^ k := by
  have hd : q ^ k ∣ c.base p q :=
    dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow q hk) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) _)
  obtain ⟨v, hv⟩ := hd
  rw [value, hv, Nat.add_mul_mod_self_left]

private lemma value_mod_eq (hv : c.Valid p q u x (r+1) Y s t η) (U : ℕ) :
    c.value p q U % q ^ r = (c.step p * U) % q ^ r :=
  c.value_mod_step p q U (le_trans (Nat.le_succ _) hv.high)

/-- The search coordinate is prescribed, while on the opposite coordinate
the pivot acts by a power of the search base. -/
private lemma value_unit_iff (hc : p.Coprime q) (hu : 1 ≤ u) (hx : Allowed p q x)
    (hv : c.Valid p q u x (r+1) Y s t η) (hU : Allowed p q U) :
    unitSet p q (c.value p q U) ↔ unitSet p q U := by
  have hvp := (Allowed.transfer_residue (q := q) hu (hv.residue U)).mpr hx
  have hvq : c.value p q U ≡ c.step p * U [MOD q] := by
    simpa only [Nat.ModEq, pow_one] using c.value_mod_step p q U (show 1 ≤ c.b from
      le_trans (Nat.succ_pos r) hv.high)
  rw [unitSet, unitSet, and_iff_right hvp, and_iff_right hU]
  exact (Allowed.congr (q := p) hvq).trans (Allowed.mul_pow_iff hc.symm (c.a + 1) U)

/-- The upper endpoint and the room inequality guarantee that
the terminal antichain fits on the unused side of the pivot. -/
private lemma transfer_score (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hu : 1 ≤ u)
    (hx : Allowed p q x) (hv : c.Valid p q u x (r+1) Y s t η) (hU : Allowed p q U)
    (hhigh : (c.value p q U : ℝ) ≤ t * Y) :
    score p q d U ≤ score p q d (c.value p q U) := by
  have hroom : U < q ^ c.b := by
    rw [cast_value] at hhigh
    have hr : (c.step p : ℝ) * U < (c.step p : ℝ) * (q : ℝ) ^ c.b := by
      linarith [hv.lo, hv.room]
    exact_mod_cast lt_of_mul_lt_mul_left hr (c.step_pos hp).le
  have hglue (hr : Representable p q U) : Representable p q (c.value p q U) := by
    rw [value, base, step, ← add_assoc]
    exact hr.pivot hv.repr hp hq hc hroom hv.small
  unfold score
  rw [value_unit_iff hc hu hx hv hU]
  by_cases hr : Representable p q U
  · simp [hr, hglue hr]
  · simp only [ite_eq_right hr]
    split_ifs <;> linarith

noncomputable def cap (c : Cut) (p q Y : ℕ) (t : ℝ) : ℕ :=
  ⌊(t * Y - (c.base p q : ℝ)) / (c.step p : ℝ)⌋₊

noncomputable def inputs (c : Cut) (p q r y Y : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 (c.cap p q Y t)).filter (fun U => (c.step p * U) % q ^ r = y)

private lemma le_cap_iff (hp : 1 < p) (hU : 1 ≤ U) :
    U ≤ c.cap p q Y t ↔ (c.value p q U : ℝ) ≤ t * Y := by
  rw [cap, Nat.le_floor_iff' (by omega : U ≠ 0), le_div_iff₀ (c.step_pos hp), cast_value,
    mul_comm (c.step p : ℝ), le_sub_iff_add_le]

private lemma cap_le_Y (hp : 1 < p) (ht : t ≤ 1) : c.cap p q Y t ≤ Y := by
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (c.step_pos hp)]
  have hh : 1 ≤ (c.step p : ℝ) := by
    exact_mod_cast (show 1 ≤ c.step p from Nat.pow_pos (by omega))
  have hY : 0 ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hb : 0 ≤ (c.base p q : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma slice_eq_image (hp : 1 < p) (hs : 0 < s) (ht : t ≤ 1)
    (hv : c.Valid p q u x (r+1) Y s t η) (y : ℕ) :
    c.slice p q r y Y s t = ((c.inputs p q r y Y t).filter fun U =>
        s * Y < (c.value p q U : ℝ) ∧ Allowed p q U).image (c.value p q) := by
  ext n
  constructor
  · intro hn
    obtain ⟨_, hm, hl, hh, U, hu, rfl⟩ := mem_filter.mp hn
    have hU : 1 ≤ U := by
      by_contra! hz
      have : U = 0 := by omega
      rw [this, value, Nat.mul_zero, Nat.zero_add] at hl
      exact lt_asymm hl hv.hi
    rw [value_mod_eq hv] at hm
    exact mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hU, (le_cap_iff hp hU).mpr hh⟩, hm⟩, hl, hu⟩, rfl⟩
  · intro hn
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hn
    obtain ⟨hm, hl, hu⟩ := mem_filter.mp hU
    obtain ⟨hI, hm⟩ := mem_filter.mp hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hI
    have hh := (le_cap_iff hp h1).mp h2
    have hn : 0 < c.value p q U := by
      exact_mod_cast (mul_nonneg hs.le (Nat.cast_nonneg Y)).trans_lt hl
    have hn' : c.value p q U ≤ Y := by
      exact_mod_cast hh.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ht)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hn'⟩, (value_mod_eq hv U).trans hm,
      hl, hh, U, hu, rfl⟩

private lemma slice_loss (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hu : 1 ≤ u)
    (hx : Allowed p q x) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hs : 0 < s) (ht : t ≤ 1)
    (hv : c.Valid p q u x (r+1) Y s t η) (y : ℕ) :
    (∑ U ∈ c.inputs p q r y Y t, score p q d U) ≤
      (∑ n ∈ c.slice p q r y Y s t, score p q d n) +
        2 * η * (t - s) * Y / (c.step p : ℝ) := by
  let V := c.inputs p q r y Y t
  let z := (s * Y - (c.base p q : ℝ)) / (c.step p : ℝ)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hv.hi.le) (c.step_pos hp).le
  have hcount : (∑ U ∈ V, if U ≤ ⌊z⌋₊ then (1:ℝ) else 0) ≤
      2 * η * (t - s) * Y / (c.step p : ℝ) := by
    have hsub : (V.filter fun U => U ≤ ⌊z⌋₊) ⊆ Icc 1 ⌊z⌋₊ := by
      intro U hU
      obtain ⟨hm, hzU⟩ := mem_filter.mp hU
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, hzU⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcard := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    refine (Nat.cast_le.mpr hcard).trans ((Nat.floor_le hz).trans ?_)
    exact div_le_div_of_nonneg_right (by linarith [hv.lo]) (c.step_pos hp).le
  refine le_trans ?_ (add_le_add le_rfl hcount)
  have inj : Function.Injective (c.value p q) := by
    intro m n h
    have hstep : 0 < c.step p := Nat.pow_pos (by omega)
    exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_right_cancel h)
  rw [slice_eq_image hp hs ht hv, sum_image inj.injOn, sum_filter]
  change (∑ U ∈ V, score p q d U) ≤ (∑ U ∈ V, _) + _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro U hU
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hU).1
  by_cases hcop : Allowed p q U
  · by_cases hlo : s * Y < (c.value p q U : ℝ)
    · rw [ite_eq_left ⟨hlo, hcop⟩]
      exact (transfer_score hp hq hc hu hx hv hcop ((le_cap_iff hp h₁).mp h₂)).trans
        (le_add_of_nonneg_right (by split <;> norm_num))
    · have hzU : U ≤ ⌊z⌋₊ := by
        apply Nat.le_floor
        rw [cast_value] at hlo
        exact (le_div_iff₀ (c.step_pos hp)).mpr (by linarith)
      rw [ite_eq_right (fun h => hlo h.1), ite_eq_left hzU, zero_add]
      have hnorm := score_norm_le_one (p:=p) (q:=q) hd₀ hd₁ U
      rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self _).trans hnorm
  · have hzero : score p q d U = 0 := by
      simp [score, unitSet, hcop]
    rw [ite_eq_right (fun h => hcop h.2), hzero, zero_add]
    split <;> norm_num

end Cut

/-- Uniformity in the cut does not require uniformity in a growing modulus.
Once the depth is bounded there are only finitely many possible rotations,
and the prefix length grows uniformly. -/
theorem cut_slice_bound (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hu : 1 ≤ u) (hx : Allowed p q x) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hs : 0 < s)
    (hst : s < t) (ht : t ≤ 1)
    (hmask : ∀ z < q^r, MaskBound p q d (fun n => n % q^r = z))
    (y B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ c : Cut, c.a ≤ B → c.Valid p q u x (r+1) Y s t η →
      -(ε * Y) - 2 * η * (t - s) * Y / (c.step p : ℝ) ≤
        ∑ n ∈ c.slice p q r y Y s t, score p q d n := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ a ∈ range (B+1),
      -(ε * N) ≤ ∑ n ∈ (Icc 1 N).filter (fun n => (p^(a+1) * n) % q^r = y), score p q d n := by
    apply (eventually_all_finset _).mpr
    intro a _
    have h' := maskBound_mul_mod (Nat.pow_pos (by omega : 0 < q)) (hc.pow (a+1) r) hmask y
    exact maskBound_apply h' ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  let W := (N : ℝ) * ((p ^ (B+1) : ℕ) : ℝ) / (t - s)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop W)] with Y hY
  intro c ha hv
  have hstep : c.step p ≤ p ^ (B+1) :=
    Nat.pow_le_pow_right (by omega : p > 0) (Nat.succ_le_succ ha)
  have hcap : N ≤ c.cap p q Y t := by
    apply Nat.le_floor
    apply (le_div_iff₀ (c.step_pos hp)).mpr
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hstep)
      (Nat.cast_nonneg N)
    have h₂ := (div_le_iff₀ (sub_pos.mpr hst)).mp hY
    linarith [hv.hi]
  have hscore : -(ε * (c.cap p q Y t : ℝ)) ≤
      ∑ U ∈ c.inputs p q r y Y t, score p q d U := hN _ hcap _ (mem_range.mpr (Nat.lt_succ_of_le ha))
  have hsmall := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (Cut.cap_le_Y (c:=c) (q:=q) (Y:=Y) hp ht)) he.le
  exact sub_le_iff_le_add.mpr ((neg_le_neg hsmall).trans
    (hscore.trans (Cut.slice_loss hp hq hc hu hx hd₀ hd₁ hs ht hv y)))

end Erdos1110

end PivotTransfer

section UnitPartition

/-! Finite subdivision in the lower-envelope argument.

We first extend each short-interval estimate to fixed relative intervals.
Prefixes cost one small discarded piece. We then combine the mixed residue
classes lying over a given native modulus and use the actual Fourier cells.
All the limits here are eventually quantified bounds. -/

namespace Erdos1110
open Finset Filter Topology
open scoped Classical

variable {p q : ℕ} {d : ℝ} {S : ℕ → Prop}

noncomputable def band (S : ℕ → Prop) (s t : ℝ) (Y : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter (fun n => S n ∧ s * Y < (n : ℝ) ∧ (n : ℝ) ≤ t * Y)

private theorem sum_band_split (f : ℕ → ℝ) (S : ℕ → Prop) {s u t : ℝ}
    (hs : s ≤ u) (ht : u ≤ t) (Y : ℕ) :
    ∑ n ∈ band S s t Y, f n =
      (∑ n ∈ band S s u Y, f n) + ∑ n ∈ band S u t Y, f n := by
  have hu : band S s t Y = band S s u Y ∪ band S u t Y := by
    ext n
    simp only [band, mem_filter, mem_union]
    constructor
    · rintro ⟨h, hm, hl, hr⟩
      rcases le_or_gt (n : ℝ) (u * Y) with h' | h'
      · exact Or.inl ⟨h, hm, hl, h'⟩
      · exact Or.inr ⟨h, hm, h', hr⟩
    · rintro (⟨h, hm, hl, hr⟩ | ⟨h, hm, hl, hr⟩)
      · exact ⟨h, hm, hl, hr.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩
      · exact ⟨h, hm, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) hl, hr⟩
  rw [hu, sum_union]
  apply disjoint_left.mpr
  intro n h₁ h₂
  exact (not_lt.mpr (mem_filter.mp h₁).2.2.2) (mem_filter.mp h₂).2.2.1

def IntervalBound (p q : ℕ) (d : ℝ) (S : ℕ → Prop) (s t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
    -(ε * Y) ≤ ∑ n ∈ band S s t Y, score p q d n

private theorem interval_positive (h : ShortBound p q d S) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) : IntervalBound p q d S s t := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((t - s) / (s / 2))
  have reach : t - s ≤ (m : ℝ) * (s / 2) := ((div_lt_iff₀ (by positivity)).mp hm).le
  clear hm
  induction m generalizing t with
  | zero => simp only [Nat.cast_zero, zero_mul] at reach; linarith
  | succ m ih =>
    let u := s + (m : ℝ) * (s / 2)
    by_cases htu : t ≤ u
    · exact ih hst ht (by unfold u at htu; linarith)
    have hut : u < t := lt_of_not_ge htu
    have hsu : s ≤ u := le_add_of_nonneg_right (by positivity)
    have width : t - u ≤ u / 2 := by
      rw [Nat.cast_succ, add_mul, one_mul] at reach
      unfold u at *
      linarith
    rcases hsu.eq_or_lt with he | hl
    · rw [← he] at width
      exact h s t hs hst width ht
    intro ε hε
    filter_upwards [ih hl (hut.le.trans ht) (by unfold u; linarith) (ε / 2) (half_pos hε),
      h u t (hs.trans_le hl.le) hut width ht (ε / 2) (half_pos hε)] with Y h₁ h₂
    rw [sum_band_split _ _ hl.le hut.le]
    change -(ε / 2 * Y) ≤ ∑ n ∈ band S u t Y, score p q d n at h₂
    linarith

private theorem band_near_zero {t : ℝ} (ht : 0 ≤ t) (Y : ℕ) :
    ((band S 0 t Y).card : ℝ) ≤ t * Y := by
  rcases (band S 0 t Y).eq_empty_or_nonempty with hem | hn
  · rw [hem, card_empty, Nat.cast_zero]
    positivity
  let k := (band S 0 t Y).max' hn
  have hk : k ∈ band S 0 t Y := max'_mem _ _
  have sub : band S 0 t Y ⊆ Icc 1 k := by
    intro n h
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1, le_max' _ _ h⟩
  have hc : (band S 0 t Y).card ≤ k := by simpa using card_le_card sub
  exact (Nat.cast_le.mpr hc).trans (mem_filter.mp hk).2.2.2

private theorem interval_bound (h : ShortBound p q d S) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    IntervalBound p q d S s t := by
  rcases hs.eq_or_lt with he | hs'
  · subst s
    intro ε hε
    let u := min (t / 2) (ε / 2)
    have hu : 0 < u := lt_min (half_pos hst) (half_pos hε)
    have hut : u < t := (min_le_left _ _).trans_lt (half_lt_self hst)
    filter_upwards [interval_positive h hu hut ht (ε / 2) (half_pos hε)] with Y hb
    have lo : -(ε / 2 * Y) ≤ ∑ n ∈ band S 0 u Y, score p q d n := by
      calc
        _ ≤ -((band S 0 u Y).card : ℝ) := neg_le_neg ((band_near_zero hu.le Y).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
        _ = ∑ _ ∈ band S 0 u Y, (-1 : ℝ) := by simp
        _ ≤ _ := by
          refine sum_le_sum fun n _ => ?_
          have hs' := score_norm_le_one (p := p) (q := q) hd₀ hd₁ n
          rw [Real.norm_eq_abs, abs_le] at hs'
          exact hs'.1
    rw [sum_band_split _ _ hu.le hut.le]
    linarith
  · exact interval_positive h hs' hst ht

/-- A short-interval estimate in one orientation gives the prefix estimate
needed for the next search in the other orientation. -/
theorem ShortBound.prefix (h : ShortBound p q d S) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    MaskBound p q d S := by
  intro ε hε
  filter_upwards [interval_bound h hd₀ hd₁ le_rfl zero_lt_one le_rfl ε hε] with Y hb
  have eq : band S 0 1 Y = (Icc 1 Y).filter S := by
    exact filter_congr fun n hn => and_iff_left (by
      obtain ⟨hl, hr⟩ := mem_Icc.mp hn
      rw [zero_mul, one_mul]
      exact ⟨Nat.cast_pos.mpr hl, Nat.cast_le.mpr hr⟩)
  rwa [eq] at hb

/-- Coarsen by a finite disjoint union. The factor in the allocated errors
depends only on the finer fixed modulus. -/
theorem ShortBound.mod_of_dvd {D M : ℕ} (hM : 0 < M) (hD : D ∣ M)
    (h : ∀ a < M, ShortBound p q d (fun n => n % M = a)) (b : ℕ) :
    ShortBound p q d (fun n => n % D = b) := by
  intro s t hs hst hw ht ε hε
  let e : ℝ := ε / M
  have he : 0 < e := by unfold e; positivity
  have all : ∀ᶠ Y : ℕ in atTop, ∀ a ∈ range M,
      -(e * Y) ≤ ∑ n ∈ band (fun n => n % M = a) s t Y, score p q d n :=
    (eventually_all_finset _).mpr fun a ha => h a (mem_range.mp ha) s t hs hst hw ht e he
  filter_upwards [all] with Y hY
  let A := band (fun n => n % D = b) s t Y
  have maps : ∀ n ∈ A, n % M ∈ range M := fun n _ => mem_range.mpr (Nat.mod_lt n hM)
  change -(ε * Y) ≤ ∑ n ∈ A, score p q d n
  rw [← sum_fiberwise_of_maps_to (g := fun n => n % M) maps]
  calc
    _ = ∑ _ ∈ range M, -(e * Y) := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_neg, ← mul_assoc]
      unfold e
      rw [mul_div_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)]
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      have eq (n : ℕ) (hn : n % M = a) : n % D = a % D := by
        rw [← hn, Nat.mod_mod_of_dvd n hD]
      by_cases hab : a % D = b
      · have hf : A.filter (fun n => n % M = a) = band (fun n => n % M = a) s t Y := by
          ext n
          simp only [A, band, mem_filter]
          constructor
          · rintro ⟨⟨h₁, _, h₂⟩, h₃⟩
            exact ⟨h₁, h₃, h₂⟩
          · rintro ⟨h₁, h₃, h₂⟩
            exact ⟨⟨h₁, (eq n h₃).trans hab, h₂⟩, h₃⟩
        rw [hf]
        exact hY a ha
      · have hf : A.filter (fun n => n % M = a) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro n hn
          obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
          simp only [A, band, mem_filter] at h₁
          exact hab ((eq n h₂).symm.trans h₁.2.1)
        rw [hf, sum_empty]
        exact neg_nonpos.mpr (by positivity)

theorem ShortBound.of_neg_unit (h : ∀ n, S n → ¬ unitSet p q n) :
    ShortBound p q d S := by
  intro s t _ _ _ _ ε hε
  filter_upwards with Y
  refine (neg_nonpos.mpr (by positivity : 0 ≤ ε * (Y : ℝ))).trans ?_
  apply sum_nonneg
  intro n hn
  simp [score, h n (mem_filter.mp hn).2.1]

private theorem native_short (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (h : ∀ r : ℕ, 0 < r → ∀ x y : ℕ, x < p ^ r → y < q ^ r →
      ShortBound p q d (fun n => n % p ^ r = x ∧ n % q ^ r = y))
    {D : ℕ} (hD : Native p q D) (b : ℕ) :
    ShortBound p q d (fun n => n % D = b) := by
  obtain ⟨_, r, hr⟩ := hD
  have hd : D ∣ p ^ (r+1) * q ^ (r+1) := by
    rw [← mul_pow]
    exact hr.trans (pow_dvd_pow _ (Nat.le_succ _))
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  refine ShortBound.mod_of_dvd (by positivity) hd ?_ b
  intro a ha
  let k := r + 1
  have hk : 0 < k := Nat.succ_pos _
  have split : (fun n : ℕ => n % (p ^ k * q ^ k) = a) =
      (fun n => n % p ^ k = a % p ^ k ∧ n % q ^ k = a % q ^ k) := by
    funext n
    apply propext
    exact (show n % (p ^ k * q ^ k) = a ↔ n ≡ a [MOD p ^ k * q ^ k] from
      by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt ha]).trans
        (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow k k)).symm
  change ShortBound p q d (fun n => n % (p ^ k * q ^ k) = a)
  rw [split]
  exact h k hk _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))

private theorem band_arcCell {Y D H b j : ℕ} (hH : 0 < H) :
    band (fun n => n % D = b) ((j : ℝ) / H) (((j+1 : ℕ) : ℝ) / H) Y =
      arcCell Y D H b j := by
  have h : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  ext n
  simp only [band, arcCell, mem_filter, div_mul_eq_mul_div₀, div_lt_iff₀ h, le_div_iff₀ h,
    mul_comm (n : ℝ) (H : ℝ)]
  norm_cast

/-- The short estimates on paired classes imply every fixed cell bound. -/
theorem unitEnvelope_of_short (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (h : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → UnitBound p q d →
      ∀ r : ℕ, 0 < r → ∀ x y : ℕ, x < p ^ r → y < q ^ r →
        ShortBound p q d (fun n => n % p ^ r = x ∧ n % q ^ r = y)) :
    UnitEnvelope p q := by
  intro d hd₀ hd₁ hb D H hD hH ε hε
  apply (eventually_all_finset _).mpr
  intro b _
  apply (eventually_all_finset _).mpr
  intro j hj
  have hh : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hs : 0 ≤ (j : ℝ) / H := by positivity
  have hst : (j : ℝ) / H < ((j+1 : ℕ) : ℝ) / H :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hh
  have ht : ((j+1 : ℕ) : ℝ) / H ≤ 1 :=
    (div_le_one hh).mpr (Nat.cast_le.mpr (mem_range.mp hj))
  have hx := native_short hp hq hc (h d hd₀ hd₁ hb) hD b
  filter_upwards [interval_bound hx hd₀ hd₁ hs hst ht ε hε] with Y hy
  rwa [band_arcCell hH] at hy

end Erdos1110

end UnitPartition

section Orientations

/-! Apply the same finite search twice, in opposite orientations. The first
pass puts a restriction on one primary coordinate. The second adds the other.
All error terms are measured against the original cutoff. -/

namespace Erdos1110
open Finset Filter
open scoped Classical

variable {p q r x : ℕ} {d : ℝ}

theorem score_swap (p q : ℕ) (d : ℝ) (n : ℕ) :
    score p q d n = score q p d n := by
  have hu : unitSet p q n ↔ unitSet q p n := and_comm
  have hr : Representable p q n ↔ Representable q p n := ⟨fun h => h.swap, fun h => h.swap⟩
  simp only [score, hu, hr]

theorem UnitBound.swap (h : UnitBound p q d) : UnitBound q p d := by
  intro ε he
  simp_rw [score_swap q p]
  exact h ε he

theorem MaskBound.swap {S : ℕ → Prop} (h : MaskBound p q d S) : MaskBound q p d S := by
  intro ε he
  simp_rw [score_swap q p]
  exact h ε he

theorem UnitBound.trivial_mask (h : UnitBound p q d) :
    ∀ z < q^0, MaskBound p q d (fun n => n % q^0 = z) := by
  intro z hz
  rw [pow_zero] at hz
  obtain rfl : z = 0 := by omega
  intro ε he
  filter_upwards [h ε he] with Y hy
  simpa [Nat.mod_one] using hy

theorem HasSearch.short (supply : HasSearch p q)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (mask : ∀ z < q^r, MaskBound p q d (fun n => n % q^r = z))
    {u : ℕ} (hu : 1 ≤ u) (hxu : x < p ^ u) (y : ℕ) :
    ShortBound p q d (fun n => n % p ^ u = x ∧ n % q ^ r = y) := by
  by_cases hx : Allowed p q x
  · exact short_of_slices supply hu hxu hx hd₀ hd₁
      (fun _ _ _ hs hst ht _ B => cut_slice_bound hp hq hc hu hx hd₀ hd₁ hs hst ht mask y B)
  · apply ShortBound.of_neg_unit
    rintro n ⟨hn, _⟩ h
    exact hx ((Allowed.transfer_residue (q := q) hu hn).mp h.1)

theorem HasSearch.primary (supply : HasSearch p q)
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hb : UnitBound p q d)
    (hr : 0 < r) (x : ℕ) (hxr : x < p ^ r) :
    MaskBound p q d (fun n => n % p ^ r = x) := by
  have h := supply.short hp hq hc hd₀ hd₁ hb.trivial_mask hr hxr 0
  simpa [Nat.mod_one] using h.prefix hd₀ hd₁

theorem unitEnvelope_of_search (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (left : HasSearch p q) (right : HasSearch q p) :
    UnitEnvelope p q := by
  apply unitEnvelope_of_short hp hq hc
  intro d hd₀ hd₁ hb r hr x y hxr _
  have masks : ∀ z < q ^ r, MaskBound p q d (fun n => n % q ^ r = z) :=
    fun z hz => (right.primary hq hp hc.symm hd₀ hd₁ hb.swap hr z hz).swap
  exact left.short hp hq hc hd₀ hd₁ masks hr hxr y

end Erdos1110

end Orientations

section SearchCore

/-!
Finite bookkeeping for successive cuts. The residual labels carry the
whole information about previous failures, including the extra residue tests.
It suffices to count the single lift U = 1 mod p in the gain estimate.
-/

open Finset
open scoped Classical

namespace Erdos1110.Search

variable {p q u x b₀ Y k a b v w : ℕ} {s t η : ℝ}
variable {S : Finset Cut} {R V : Finset ℕ}

def cut (a b v : ℕ) : Cut := ⟨a,b,v⟩

noncomputable def fraction (p k : ℕ) (R : Finset ℕ) : ℝ :=
  (R.card : ℝ) / (p ^ k : ℕ)

structure State (p q u x b₀ Y : ℕ) (s t η : ℝ) (k : ℕ)
    (S : Finset Cut) (R : Finset ℕ) : Prop where
  depth : u ≤ k
  labels : ∀ r ∈ R, r < p ^ k ∧ r % p ^ u = x ∧ Allowed p q r
  cuts : ∀ c ∈ S, c.a + 2 ≤ k ∧ c.Valid p q u x b₀ Y s t η
  separate : ∀ c ∈ S, ∀ d ∈ S, ∀ U W : ℕ, Allowed p q U → Allowed p q W →
    c.value p q U = d.value p q W → c = d
  avoids : ∀ c ∈ S, ∀ U : ℕ, Allowed p q U → c.value p q U % p ^ k ∉ R
  covers : ∀ n : ℕ, n % p ^ u = x → s * Y < (n : ℝ) → n % p ^ k ∉ R →
    ∃ c ∈ S, ∃ U : ℕ, Allowed p q U ∧ c.value p q U = n
  mass : (∑ c ∈ S, (1 : ℝ) / (c.step p : ℝ)) + p * fraction p k R ≤ p

theorem start (hp : 1 < p) (hx : x < p ^ u) (hxp : Allowed p q x) :
    State p q u x b₀ Y s t η u ∅ {x} := by
  refine ⟨le_rfl, ?_, by simp, by simp, by simp, ?_, ?_⟩
  · intro r hr
    rw [mem_singleton] at hr
    subst r
    exact ⟨hx, Nat.mod_eq_of_lt hx, hxp⟩
  · intro n h _ hn
    exact (hn (by simp [h])).elim
  · have hpow : (1 : ℝ) ≤ (p ^ u : ℕ) := by
      exact_mod_cast (show 1 ≤ p ^ u from Nat.pow_pos (by omega))
    simp only [sum_empty, zero_add, fraction, card_singleton, Nat.cast_one]
    exact mul_le_of_le_one_right (Nat.cast_nonneg p) ((div_le_one (by linarith)).mpr hpow)

theorem residue_card_le {A R : Finset ℕ} {M L : ℕ}
    (h : ∀ n ∈ A, n % M ∈ R ∧ n / M < L) : A.card ≤ R.card * L := by
  rw [← card_range L, ← card_product]
  refine card_le_card_of_injOn (fun n => (n % M, n / M)) ?_ ?_
  · intro n hn
    exact mem_product.mpr ⟨(h _ hn).1, mem_range.mpr (h _ hn).2⟩
  · intro m _ n _ hmn
    have h₁ : m % M = n % M := congrArg Prod.fst hmn
    have h₂ : m / M = n / M := congrArg Prod.snd hmn
    exact (Nat.mod_add_div m M).symm.trans (by rw [h₁, h₂, Nat.mod_add_div])

theorem residue_refine {A R : Finset ℕ} {k j : ℕ} (hp : 0 < p) (hkj : k ≤ j)
    (h : ∀ n ∈ A, n % p ^ k ∈ R ∧ n < p ^ j) :
    fraction p j A ≤ fraction p k R := by
  have hc : A.card ≤ R.card * p ^ (j-k) := by
    apply residue_card_le (M := p ^ k)
    intro n hn
    refine ⟨(h n hn).1, (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp)).mpr ?_⟩
    rw [← pow_add, Nat.sub_add_cancel hkj]
    exact (h n hn).2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold fraction
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((R.card : ℝ) * p ^ (j-k)) * p ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkj]

theorem cut_mod (hak : k ≤ a) (U : ℕ) :
    (cut a b v).value p q U % p ^ k = (q ^ (b+1) * v) % p ^ k := by
  have h₁ : p ^ k ∣ p ^ (a+1) * U :=
    (pow_dvd_pow p (show k ≤ a+1 by omega)).trans (dvd_mul_right _ _)
  have h₂ : p ^ k ∣ p ^ a * q ^ b :=
    (pow_dvd_pow p hak).trans (dvd_mul_right _ _)
  change (p ^ (a+1) * U + (p ^ a * q ^ b + q ^ (b+1) * v)) % p ^ k = _
  rw [← add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_add h₁ h₂), zero_add,
    Nat.mod_mod]

theorem cut_inj (hp : 1 < p) (hc : p.Coprime q)
    (hv : v < p ^ a) (hw : w < p ^ a) {U W : ℕ}
    (he : (cut a b v).value p q U ≡ (cut a b w).value p q W [MOD p ^ (a+1)]) :
    v = w := by
  have h₁ : p ^ a * q ^ b + q ^ (b+1) * v ≡ p ^ a * q ^ b + q ^ (b+1) * w
      [MOD p ^ (a+1)] :=
    (Nat.ModEq.modulus_mul_add.symm.trans he).trans Nat.ModEq.modulus_mul_add
  have h₂ := Nat.ModEq.add_left_cancel' _ h₁
  have h₃ := h₂.cancel_left_of_coprime (hc.pow (a+1) (b+1))
  have hup : p ^ a ≤ p ^ (a+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h₃.eq_of_lt_of_lt (hv.trans_le hup) (hw.trans_le hup)

theorem hit_lift (hp : 1 < p) {c : Cut} {n U : ℕ}
    (hlo : c.base p q ≤ n) (hU : Allowed p q U)
    (he : c.value p q U ≡ n [MOD p ^ (c.a + 2)]) :
    ∃ W : ℕ, Allowed p q W ∧ c.value p q W = n := by
  have hstep : 0 < c.step p := Nat.pow_pos (by omega)
  have he' : c.value p q U ≡ n [MOD c.step p * p] := by
    simpa only [Cut.step, ← pow_succ] using he
  have hm : c.base p q ≡ n [MOD c.step p] :=
    Nat.ModEq.modulus_mul_add.symm.trans (he'.of_mul_right p)
  obtain ⟨W, hw⟩ := (Nat.modEq_iff_dvd' hlo).mp hm
  have hw' : c.value p q W = n := by
    unfold Cut.value
    rw [← hw, Nat.sub_add_cancel hlo]
  rw [← hw'] at he'
  have hmod : U ≡ W [MOD p] :=
    Nat.ModEq.mul_left_cancel' hstep.ne' (Nat.ModEq.add_right_cancel' (c.base p q) he')
  exact ⟨W, (Allowed.congr hmod).mp hU, hw'⟩

end Erdos1110.Search

end SearchCore

section LiftSupply

/-! Uniform lower counts on arbitrary unions of allowed residue classes. -/

open Finset Filter
open scoped Classical

namespace Erdos1110

/-- At each fixed depth, the same constant works for every residual set
and every simultaneous rotation by a power of the other base. -/
def PivotSupply (p q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ᶠ Z : ℕ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
    (∀ s ∈ S, s < p^k ∧ Allowed p q s) →
    ((S.card : ℝ) / (p^k : ℕ))^2 * Z / C ≤
      (((Icc 1 Z).filter (fun v => Representable p q v ∧ (q^b * v) % p^k ∈ S)).card : ℝ)

end Erdos1110

end LiftSupply

section PivotSpacing

open Set Filter
namespace Erdos1110

/-! A finite band of search exponents suffices to put the pivot in any
fixed relative open interval. The bases need only be coprime and > 1. -/

open Real
variable {p q : ℕ}

theorem dense_log_lattice (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    Dense ((AddSubgroup.zmultiples (log p) ⊔ AddSubgroup.zmultiples (log q) :
      AddSubgroup ℝ) : Set ℝ) := by
  let G := AddSubgroup.zmultiples (log p) ⊔ AddSubgroup.zmultiples (log q)
  have hp' : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp)
  have hq' : 0 < log (q : ℝ) := log_pos (by exact_mod_cast hq)
  refine (AddSubgroup.dense_or_isCyclic G).resolve_right ?_
  intro hcyc
  obtain ⟨z, hz⟩ := G.isAddCyclic_iff_exists_zmultiples_eq.mp hcyc
  have hpG : log p ∈ G := AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
  have hqG : log q ∈ G := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  rw [← hz, AddSubgroup.mem_zmultiples_iff] at hpG hqG
  obtain ⟨i, hi⟩ := hpG
  obtain ⟨j, hj⟩ := hqG
  rw [zsmul_eq_mul] at hi hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hq'.ne' (by simpa using hj.symm)
  have hlog : log ((p : ℝ)^j.natAbs) = log ((q : ℝ)^i.natAbs) := by
    rw [log_pow, log_pow, ← abs_of_pos hp', ← abs_of_pos hq', ← hi, ← hj,
      Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← abs_mul, ← abs_mul, mul_left_comm]
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hqq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have heq : p ^ j.natAbs = q ^ i.natAbs := by
    exact_mod_cast log_injOn_pos (pow_pos hpp _) (pow_pos hqq _) hlog
  have hcop := hc.pow j.natAbs i.natAbs
  rw [← heq, Nat.coprime_self] at hcop
  exact (one_lt_pow₀ hp (show j.natAbs ≠ 0 by omega)).ne' hcop

/-- Finitely many integral linear combinations of the two logarithms hit
every translate by a distance in one period. Both coefficients are bounded. -/
theorem finite_log_net (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    {l u : ℝ} (hlu : l < u) :
    ∃ B : ℕ, ∀ x ∈ Icc 0 (log q), ∃ i j : ℤ, i.natAbs ≤ B ∧ j.natAbs ≤ B ∧
      l + x < i * log p + j * log q ∧ i * log p + j * log q < u + x := by
  let t (a : ℤ × ℤ) := (a.1 : ℝ) * log p + a.2 * log q
  let U (a : ℤ × ℤ) := Ioo (t a - u) (t a - l)
  have cover : Icc 0 (log q) ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨y, hy, hl, hu⟩ := (dense_log_lattice hp hq hc).exists_between
      (show l + x < u + x by linarith)
    obtain ⟨v, hv, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp hy
    obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    rw [zsmul_eq_mul, zsmul_eq_mul] at hl hu
    refine mem_iUnion.mpr ⟨(i,j), ?_⟩
    simp only [U, mem_Ioo, t]
    constructor <;> linarith
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  let size (a : ℤ × ℤ) := a.1.natAbs + a.2.natAbs
  refine ⟨s.sup size, ?_⟩
  intro x hx
  obtain ⟨⟨i,j⟩, hij, h⟩ := mem_iUnion₂.mp (hs hx)
  have hb : i.natAbs + j.natAbs ≤ s.sup size := Finset.le_sup (f := size) hij
  simp only [U, mem_Ioo, t] at h
  refine ⟨i,j, by omega, by omega, ?_, ?_⟩ <;> linarith

/-- The width of the search band is independent of both lower cutoffs.
The threshold on y may depend on those cutoffs. -/
theorem bounded_pivot_band (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    {c d : ℝ} (h₁ : 0 < c) (h₂ : c < d) :
    ∃ L : ℕ, ∀ a₀ b₀ : ℕ, ∀ᶠ y : ℝ in atTop,
      ∃ a b : ℕ, a₀ ≤ a ∧ a ≤ a₀ + L ∧ b₀ ≤ b ∧
        c * y < (p:ℝ) ^ a * q ^ b ∧ (p:ℝ) ^ a * q ^ b < d * y := by
  have hd := h₁.trans h₂
  have hq' : 0 < log (q : ℝ) := log_pos (by exact_mod_cast hq)
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hqq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨B, hB⟩ := finite_log_net hp hq hc (log_lt_log h₁ h₂)
  refine ⟨B+B, ?_⟩
  intro a₀ b₀
  let A := a₀ + B
  let T := (A : ℝ) * log p + ((b₀ + B : ℕ) : ℝ) * log q
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop T)]
    with y hy hT
  let z := (log y - (A : ℝ) * log p) / log q
  let n := ⌊z⌋₊
  have hzn : ((b₀ + B : ℕ) : ℝ) ≤ z := (le_div_iff₀ hq').mpr (by unfold T at hT; linarith)
  have hn : b₀ + B ≤ n := Nat.le_floor hzn
  let x := log y - (A : ℝ) * log p - (n : ℝ) * log q
  have hx : x ∈ Icc 0 (log q) := by
    have h₃ : (n : ℝ) ≤ z := Nat.floor_le ((Nat.cast_nonneg _).trans hzn)
    have h₄ : z < (n : ℝ) + 1 := Nat.lt_floor_add_one z
    have h₅ := (le_div_iff₀ hq').mp h₃
    have h₆ := (div_lt_iff₀ hq').mp h₄
    unfold x
    constructor <;> linarith
  obtain ⟨i, j, hi, hj, h₃, h₄⟩ := hB x hx
  let a := ((A : ℤ) + i).toNat
  let b := ((n : ℤ) + j).toNat
  have ha : (a : ℝ) = A + (i : ℝ) := by
    have h : (a : ℤ) = (A : ℤ) + i := Int.toNat_of_nonneg (by unfold A; omega)
    exact_mod_cast h
  have hb : (b : ℝ) = n + (j : ℝ) := by
    have h : (b : ℤ) = (n : ℤ) + j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  have hpos : 0 < (p:ℝ) ^ a * q ^ b := mul_pos (pow_pos hpp _) (pow_pos hqq _)
  refine ⟨a,b, by unfold a A; omega, by unfold a A; omega, by unfold b; omega, ?_, ?_⟩
  · rw [← log_lt_log_iff (mul_pos h₁ hy) hpos, log_mul h₁.ne' hy.ne',
      log_mul (pow_pos hpp _).ne' (pow_pos hqq _).ne', log_pow, log_pow, ha, hb]
    unfold x at h₃
    linarith
  · rw [← log_lt_log_iff hpos (mul_pos hd hy), log_mul hd.ne' hy.ne',
      log_mul (pow_pos hpp _).ne' (pow_pos hqq _).ne', log_pow, log_pow, ha, hb]
    unfold x at h₄
    linarith

theorem exists_bounded_pivot (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    {c d : ℝ} (h₁ : 0 < c) (h₂ : c < d) (a₀ b₀ : ℕ) :
    ∃ A : ℕ, ∀ᶠ y : ℝ in atTop, ∃ a b : ℕ, a₀ ≤ a ∧ a ≤ A ∧ b₀ ≤ b ∧
      c * y < (p:ℝ) ^ a * q ^ b ∧ (p:ℝ) ^ a * q ^ b < d * y := by
  obtain ⟨L, hL⟩ := bounded_pivot_band hp hq hc h₁ h₂
  exact ⟨a₀ + L, hL a₀ b₀⟩

end Erdos1110

end PivotSpacing

section SearchProgress

/-! Quantitative gain on each cut. The donor scale is an exact power of p. -/

open Finset Filter
open scoped Classical

namespace Erdos1110.Search

variable {p q u x b₀ Y k a b m v : ℕ} {s t η C δ : ℝ}
variable {S : Finset Cut} {R V : Finset ℕ}

theorem choose_margin (hp : 1 < p) (q : ℕ) (hst : s < t) (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ (q : ℝ) * s < η * (t-s) * (p : ℝ) ^ m := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((q : ℝ) * s / (η * (t-s)))
  refine ⟨n+1,by omega, ?_⟩
  rw [mul_comm (η * _), ← div_lt_iff₀ (mul_pos hη (sub_pos.mpr hst))]
  have h : n < p ^ (n+1) := lt_trans (by omega) (Nat.lt_pow_self hp)
  exact hn.trans (by exact_mod_cast h)

theorem donor_cut (old : State p q u x b₀ Y s t η k S R)
    (hp : 1 < p) (_hs : 0 < s) (hst : s < t) (hw : t-s ≤ s/2)
    (hη : 0 < η) (hη' : η < 1/10)
    (hm : 1 ≤ m) (hmargin : (q : ℝ) * s < η * (t-s) * (p : ℝ) ^ m)
    (hY : 0 < Y) (hma : m ≤ a) (hak : k ≤ a) (hb : b₀ ≤ b)
    (hlo : (s-2*η*(t-s)) * Y < (p : ℝ) ^ a * q ^ b)
    (hhi : (p : ℝ) ^ a * q ^ b < (s-η*(t-s)) * Y)
    (hv : v ≤ p ^ (a-m)) (hrep : Representable p q v)
    (hr : (q ^ (b+1) * v) % p ^ k ∈ R) :
    (cut a b v).Valid p q u x b₀ Y s t η := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc : 0 < η * (t-s) := mul_pos hη (sub_pos.mpr hst)
  have hc' : η * (t-s) < (t-s)/10 := by nlinarith
  have hpow : (p : ℝ) ^ (a-m) * p ^ m = (p : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hma]
  have hsmall : v < p ^ a :=
    hv.trans_lt ((Nat.pow_lt_pow_iff_right hp).mpr (by omega))
  have hwing : (q : ℝ) ^ (b+1) * v ≤ η * (t-s) * Y := by
    apply le_of_mul_le_mul_right _ (pow_pos hpos m)
    calc
      _ ≤ (q : ℝ) ^ (b+1) * (p : ℝ) ^ (a-m) * p ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity)) (by positivity)
      _ = (q : ℝ) * (p ^ a * q ^ b : ℝ) := by rw [mul_assoc, hpow, pow_succ]; ring
      _ ≤ (q : ℝ) * (s * Y) := mul_le_mul_of_nonneg_left
        (hhi.le.trans (mul_le_mul_of_nonneg_right (by linarith) hY'.le)) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hmargin.le hY'.le]
  have hroom : t - s + 2 * η * (t - s) < s - 2 * η * (t - s) := by linarith
  refine ⟨old.depth.trans hak, hb, hrep, hsmall, ?_, ?_, ?_, ?_⟩
  · simp only [cut, Cut.base, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    exact hlo.trans_le (le_add_of_nonneg_right (by positivity))
  · simp only [cut, Cut.base, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    linarith only [hhi, hwing]
  · simp only [cut, Cut.step, Nat.cast_pow]
    rw [pow_succ, mul_right_comm ((p : ℝ)^a) (p : ℝ) ((q : ℝ)^b)]
    exact ((mul_lt_mul_of_pos_right hroom hY').trans hlo).trans_le
      (le_mul_of_one_le_right (by positivity) hp'.le)
  · intro U
    have h := (old.labels _ hr).2.1
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p old.depth)] at h
    rw [cut_mod (old.depth.trans hak)]
    exact h

theorem gain (hp : 1 < p) (hC : 0 < C) (hδ : 0 < δ)
    (hma : m ≤ a) (hR : δ ≤ fraction p k R)
    (hv : fraction p k R ^ 2 * (p ^ (a - m) : ℕ) / C ≤ V.card) :
    δ ^ 2 / (C * (p : ℝ) ^ (m+2)) ≤ fraction p (a+2) V := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hs : δ ^ 2 ≤ fraction p k R ^ 2 := pow_le_pow_left₀ hδ.le hR 2
  have h : δ ^ 2 * (p : ℝ) ^ (a-m) ≤ V.card * C := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (a-m))).trans ?_
    exact (div_le_iff₀ hC).mp (by simpa only [Nat.cast_pow] using hv)
  unfold fraction
  rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (p : ℝ) ^ (a+2) = p ^ (a-m) * p ^ (m+2) by rw [← pow_add]; congr 1; omega,
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Erdos1110.Search

end SearchProgress

section SearchStep

/-! A complete search step and the bound reserved for its still-unused classes. -/

open Finset
open scoped Classical

namespace Erdos1110.Search

variable {p q u x b₀ Y k a b : ℕ} {s t η : ℝ}
variable {S : Finset Cut} {R V : Finset ℕ}

noncomputable def remainder (p q k a b : ℕ) (R V : Finset ℕ) : Finset ℕ :=
  (range (p ^ (a+2))).filter (fun z => z % (p ^ k) ∈ R ∧
    ¬ ∃ v ∈ V, ∃ U : ℕ, Allowed p q U ∧ (cut a b v).value p q U % p ^ (a+2) = z)

theorem residue_drop (hp : 1 < p) (hc : p.Coprime q) (hak : k ≤ a)
    (hv : ∀ v ∈ V, v < p ^ a ∧ (q ^ (b+1) * v) % p ^ k ∈ R) :
    fraction p (a+2) (remainder p q k a b R V) + fraction p (a+2) V ≤ fraction p k R := by
  have hp' : 0 < p := by omega
  let f (v : ℕ) := (cut a b v).value p q 1 % p ^ (a+2)
  have inj : Set.InjOn f V := by
    intro v vmem w wmem eq
    have he : (cut a b v).value p q 1 ≡ (cut a b w).value p q 1 [MOD p ^ (a+2)] := eq
    exact cut_inj hp hc (hv v vmem).1 (hv w wmem).1
      (he.of_dvd (pow_dvd_pow p (show a+1 ≤ a+2 by omega)))
  have dis : Disjoint (remainder p q k a b R V) (V.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨v, hvm, rfl⟩ := mem_image.mp hz'
    exact (mem_filter.mp hz).2.2 ⟨v, hvm, 1, Allowed.one p q, rfl⟩
  let A := remainder p q k a b R V ∪ V.image f
  have bound : fraction p (a+2) A ≤ fraction p k R := by
    apply residue_refine hp' (by omega)
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact ⟨(mem_filter.mp h).2.1, mem_range.mp (mem_filter.mp h).1⟩
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h
    refine ⟨?_, Nat.mod_lt _ (Nat.pow_pos hp')⟩
    simp only [f, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (show k ≤ a+2 by omega)),
      cut_mod hak]
    exact (hv v hv').2
  unfold A fraction at bound
  rw [card_union_of_disjoint dis, card_image_iff.mpr inj, Nat.cast_add, add_div] at bound
  exact bound

theorem State.extend (old : State p q u x b₀ Y s t η k S R)
    (hp : 1 < p) (hc : p.Coprime q) (hu : 1 ≤ u) (hak : k ≤ a)
    (hv : ∀ v ∈ V, (cut a b v).Valid p q u x b₀ Y s t η ∧
      (q ^ (b+1) * v) % p ^ k ∈ R) :
    State p q u x b₀ Y s t η (a+2) (S ∪ V.image (cut a b)) (remainder p q k a b R V) := by
  have fresh (v : ℕ) (h : v ∈ V) (U : ℕ) :
      (cut a b v).value p q U % p ^ k ∈ R := by
    rw [cut_mod hak]
    exact (hv v h).2
  have hp' : 0 < p := by omega
  have huk := old.depth
  have hka : k ≤ a+2 := by omega
  have hdiv := pow_dvd_pow p hka
  have ha : ∀ c ∈ S, c.a + 2 ≤ k := fun c h => (old.cuts c h).1
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hr₁,hr₂,_⟩ := mem_filter.mp hr
    obtain ⟨_,he,hc'⟩ := old.labels _ hr₂
    have heq : r % (p ^ k) ≡ r [MOD p] :=
      (Nat.mod_modEq _ _).of_dvd (dvd_pow_self _ (by omega : k ≠ 0))
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p huk)] at he
    exact ⟨mem_range.mp hr₁, he, (Allowed.congr heq).mp hc'⟩
  · intro c h
    rcases mem_union.mp h with h | h
    · exact ⟨(ha _ h).trans hka, (old.cuts c h).2⟩
    obtain ⟨v,hm,rfl⟩ := mem_image.mp h
    exact ⟨le_rfl,(hv v hm).1⟩
  · intro c h₁ d h₂ U W hU hW he
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
    · exact old.separate c h₁ d h₂ U W hU hW he
    · obtain ⟨v,hm,rfl⟩ := mem_image.mp h₂
      exact (old.avoids c h₁ U hU (he.symm ▸ fresh v hm W)).elim
    · obtain ⟨v,hm,rfl⟩ := mem_image.mp h₁
      exact (old.avoids d h₂ W hW (he ▸ fresh v hm U)).elim
    obtain ⟨v,hvm,rfl⟩ := mem_image.mp h₁
    obtain ⟨w,hwm,rfl⟩ := mem_image.mp h₂
    have hmod : (cut a b v).value p q U ≡ (cut a b w).value p q W [MOD p ^ (a+1)] :=
      he ▸ Nat.ModEq.rfl
    have h : v = w := cut_inj hp hc (hv v hvm).1.small (hv w hwm).1.small hmod
    exact congrArg (cut a b) h
  · intro c h U hU hR
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hR
    rcases mem_union.mp h with h | h
    · rw [Nat.mod_mod_of_dvd _ hdiv] at h₁
      exact old.avoids c h U hU h₁
    obtain ⟨v,hm,rfl⟩ := mem_image.mp h
    exact h₂ ⟨v, hm, U, hU, rfl⟩
  · intro n hn hlo hR
    by_cases h : n % p ^ k ∈ R
    · have ex : ∃ v ∈ V, ∃ U : ℕ, Allowed p q U ∧
          (cut a b v).value p q U % p ^ (a+2) = n % p ^ (a+2) := by
        by_contra ne
        exact hR (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hp')),
          by rw [Nat.mod_mod_of_dvd _ hdiv]; exact h, ne⟩)
      obtain ⟨v,hm,U,hU,he⟩ := ex
      have lt : (cut a b v).base p q < n := by exact_mod_cast ((hv v hm).1.hi.trans hlo)
      exact ⟨cut a b v, mem_union_right _ (mem_image_of_mem _ hm),
        hit_lift hp lt.le hU he⟩
    obtain ⟨c,hm,U,hU,he⟩ := old.covers n hn hlo h
    exact ⟨c,mem_union_left _ hm,U,hU,he⟩
  · have dis : Disjoint S (V.image (cut a b)) := by
      refine disjoint_left.mpr ?_
      intro c h₁ h₂
      obtain ⟨v,_,rfl⟩ := mem_image.mp h₂
      have h : a + 2 ≤ k := ha _ h₁
      omega
    have inj : Set.InjOn (cut a b) V := fun _ _ _ _ he => congrArg Cut.v he
    have hr := residue_drop hp hc hak (V := V) (R := R) (b := b)
      (fun v h => ⟨(hv v h).1.small, (hv v h).2⟩)
    have sumv : (∑ c ∈ V.image (cut a b), (1 : ℝ) / (c.step p : ℝ)) =
        (p : ℝ) * fraction p (a+2) V := by
      rw [sum_image inj]
      simp only [fraction, cut, Cut.step, sum_const, nsmul_eq_mul, Nat.cast_pow]
      have hp'' : (0 : ℝ) < p := by exact_mod_cast hp'
      rw [pow_succ _ (a+1)]
      field_simp
    rw [sum_union dis, sumv]
    linarith only [old.mass, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg p)]

end Erdos1110.Search

end SearchStep

section Search

/-!
# Exhausting the allowed search classes

All depths are bounded before Y varies. When the residual fraction exceeds
a prescribed tolerance, another pivot takes a fixed positive share of the
entire period. A bounded number of trials therefore suffices.
-/

open Finset Filter
open scoped Classical

namespace Erdos1110
namespace Search

variable {p q u x b₀ Y k a b m v : ℕ} {s t η C δ ε : ℝ}
variable {S : Finset Cut} {R V : Finset ℕ}

theorem exhaust (supply : PivotSupply p q) (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hu : 1 ≤ u) (hx : x < p ^ u) (hxp : Allowed p q x)
    (hs : 0 < s) (hst : s < t) (hw : t-s ≤ s/2)
    (hη : 0 < η) (hη' : η < 1/10) (hδ : 0 < δ) (b₀ : ℕ) :
    ∃ K : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ (k : ℕ) (S : Finset Cut) (R : Finset ℕ),
      k ≤ K ∧ State p q u x b₀ Y s t η k S R ∧ fraction p k R ≤ δ := by
  obtain ⟨C,hC,hSupply⟩ := supply
  obtain ⟨m,hm,hmargin⟩ := choose_margin hp q hst hη
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let γ := δ ^ 2 / (C * (p : ℝ) ^ (m+2))
  have hγ : 0 < γ := by unfold γ; positivity
  have hfirst : 0 < s-2*η*(t-s) := by nlinarith
  have hsecond : s-2*η*(t-s) < s-η*(t-s) := by nlinarith
  have iterate (n : ℕ) :
      ∃ K : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ (k : ℕ) (S : Finset Cut) (R : Finset ℕ),
        k ≤ K ∧ State p q u x b₀ Y s t η k S R ∧
        (fraction p k R ≤ δ ∨ fraction p k R + n * γ ≤ 1) := by
    induction n with
    | zero =>
      refine ⟨u, Eventually.of_forall fun Y => ⟨u,∅,{x},le_rfl,start hp hx hxp,Or.inr ?_⟩⟩
      have hpow : (1 : ℝ) ≤ (p ^ u : ℕ) := by
        exact_mod_cast (show 1 ≤ p ^ u from Nat.pow_pos (by omega))
      simp only [fraction, card_singleton, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
      exact (div_le_one (by linarith)).mpr hpow
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      have hsup : ∀ᶠ Z : ℕ in atTop, ∀ k ∈ Icc 1 K, ∀ (b : ℕ) (R : Finset ℕ),
          (∀ r ∈ R, r < p ^ k ∧ Allowed p q r) →
          fraction p k R ^ 2 * Z / C ≤
            (((Icc 1 Z).filter (fun v => Representable p q v ∧
              (q ^ b * v) % p ^ k ∈ R)).card : ℝ) := by
        rw [eventually_all_finset]
        exact fun k h => hSupply k (mem_Icc.mp h).1
      obtain ⟨Z₀,hZ₀⟩ := eventually_atTop.1 hsup
      obtain ⟨A,hA⟩ := exists_bounded_pivot hp hq hc hfirst hsecond (K + m + Z₀) b₀
      refine ⟨K + A + 2, ?_⟩
      filter_upwards [hK, tendsto_natCast_atTop_atTop.eventually hA, eventually_gt_atTop 0]
        with Y hold hband hY
      obtain ⟨k,S,R,hk,old,hfrac⟩ := hold
      by_cases hsmall : fraction p k R ≤ δ
      · exact ⟨k,S,R,by omega,old,Or.inl hsmall⟩
      obtain ⟨a,b,ha,hA,hb,hlo,hhi⟩ := hband
      have hak : k ≤ a := by omega
      have hma : m ≤ a := by omega
      have hZ : Z₀ ≤ p ^ (a-m) :=
        (show Z₀ ≤ a-m by omega).trans (Nat.lt_pow_self hp).le
      have hk' : k ∈ Icc 1 K := mem_Icc.mpr ⟨hu.trans old.depth, hk⟩
      let V := (Icc 1 (p ^ (a-m))).filter (fun v => Representable p q v ∧
        (q ^ (b+1) * v) % p ^ k ∈ R)
      have hv : ∀ v ∈ V, (cut a b v).Valid p q u x b₀ Y s t η ∧
          (q ^ (b+1) * v) % p ^ k ∈ R := by
        intro v hv
        obtain ⟨hI,hr,hmr⟩ := mem_filter.mp hv
        exact ⟨donor_cut old hp hs hst hw hη hη' hm hmargin hY hma hak hb hlo hhi
          (mem_Icc.mp hI).2 hr hmr, hmr⟩
      have hV : fraction p k R ^ 2 * (p ^ (a-m) : ℕ) / C ≤ V.card :=
        hZ₀ _ hZ _ hk' (b+1) R fun r hr => ⟨(old.labels _ hr).1,(old.labels _ hr).2.2⟩
      have hg : γ ≤ fraction p (a+2) V := gain hp hC hδ hma (le_of_not_ge hsmall) hV
      have hd := residue_drop hp hc hak (V := V) (R := R) (b := b)
        (fun v h => ⟨(hv v h).1.small,(hv v h).2⟩)
      refine ⟨a+2,_,_,by omega, old.extend hp hc hu hak hv, Or.inr ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hd, hg, hfrac.resolve_left hsmall]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/γ)
  obtain ⟨K,hK⟩ := iterate n
  refine ⟨K, ?_⟩
  filter_upwards [hK] with Y h
  obtain ⟨k,S,R,hk,old,hf⟩ := h
  refine ⟨k,S,R,hk,old,hf.resolve_right ?_⟩
  have hz : 0 ≤ fraction p k R := by unfold fraction; positivity
  linarith only [hz, (div_lt_iff₀ hγ).mp hn]

theorem State.finish (old : State p q u x b₀ Y s t η k S R) (hp : 1 < p)
    (hε : 0 < ε) {K : ℕ} (hk : k ≤ K) (hY : p ^ K ≤ Y)
    (hR : fraction p k R ≤ ε/2) :
    SearchFamily p q u x b₀ (K + p ^ K * p) Y s t η ε S := by
  have hp' : 0 < p := by omega
  have hYk : p ^ k ≤ Y := (Nat.pow_le_pow_right hp' hk).trans hY
  have hYk' : ((p ^ k : ℕ) : ℝ) ≤ Y := by exact_mod_cast hYk
  have hfrac : 0 ≤ fraction p k R := by unfold fraction; positivity
  have hsum : (∑ c ∈ S, (1 : ℝ) / (c.step p : ℝ)) ≤ p :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg p) hfrac)).trans old.mass
  refine ⟨?_, ?_, fun c hc => (old.cuts c hc).2, old.separate, hsum, ?_⟩
  · have hcard : (S.card : ℝ) ≤ (p : ℝ)^K * p := by
      calc
        _ = ∑ _c ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ S, (p : ℝ)^K * (1 / (c.step p : ℝ)) := by
          apply sum_le_sum
          intro c hc
          have hstep : 0 < c.step p := Nat.pow_pos hp'
          have hstep' : c.step p ≤ p ^ K :=
            Nat.pow_le_pow_right hp' (by have := (old.cuts c hc).1; omega)
          have hpos : (0 : ℝ) < c.step p := by exact_mod_cast hstep
          rw [← mul_div_assoc, mul_one, one_le_div hpos]
          exact_mod_cast hstep'
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    exact (show S.card ≤ p ^ K * p by exact_mod_cast hcard).trans (Nat.le_add_left _ _)
  · intro c hc
    have := (old.cuts c hc).1
    omega
  · let A := (Icc 1 Y).filter (fun n => n % p ^ u = x ∧ s * Y < (n : ℝ) ∧
      ¬ ∃ c ∈ S, ∃ U : ℕ, Allowed p q U ∧ c.value p q U = n)
    change (A.card : ℝ) ≤ ε * Y
    have hc : A.card ≤ R.card * (Y / (p ^ k) + 1) := by
      apply residue_card_le (M := p ^ k)
      intro n hn
      obtain ⟨hI,hnx,hlo,hne⟩ := mem_filter.mp hn
      exact ⟨Classical.byContradiction fun h => hne (old.covers n hnx hlo h),
        Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hI).2)⟩
    have hd : ((p ^ k : ℕ) : ℝ) * ((Y / (p ^ k) : ℕ) : ℝ) ≤ Y := by
      exact_mod_cast Nat.mul_div_le Y (p ^ k)
    have hkpos : (0 : ℝ) < (p ^ k : ℕ) := by positivity
    have hmul : (R.card : ℝ) = fraction p k R * (p ^ k : ℕ) :=
      (div_mul_cancel₀ (R.card : ℝ) hkpos.ne').symm
    calc
      _ ≤ (R.card : ℝ) * (((Y / (p ^ k) : ℕ) : ℝ) + 1) := by exact_mod_cast hc
      _ = fraction p k R * ((p ^ k : ℕ) * (((Y / (p ^ k) : ℕ) : ℝ) + 1)) :=
        by rw [hmul, mul_assoc]
      _ ≤ (ε/2) * (2*Y) := by
        apply mul_le_mul hR _ (by positivity) (by positivity)
        linarith only [hd,hYk']
      _ = _ := by ring

end Search

theorem PivotSupply.hasSearch {p q : ℕ} (supply : PivotSupply p q)
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) : HasSearch p q := by
  intro u x b₀ hu hx hxp s t η ε hs hst hw hη hη' hε
  obtain ⟨K,hK⟩ := Search.exhaust supply hp hq hc hu hx hxp hs hst hw hη hη'
    (show 0 < ε/2 by positivity) b₀
  refine ⟨K + p ^ K * p, ?_⟩
  filter_upwards [hK,eventually_ge_atTop (p ^ K)] with Y h hY
  obtain ⟨k,S,R,hk,old,hR⟩ := h
  exact ⟨S,old.finish hp hε hk hY hR⟩

end Erdos1110

end Search
