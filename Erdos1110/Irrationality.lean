module

public import Erdos1110.Extraction
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section TwoStartArithmetic

/-! # Heights and the slope grid

The column products and row powers have common height bounds.
Coprimality also rules out exact collisions between the two bases.
-/

namespace Erdos1110.TwoStart

open Real

/-- Multiplicative grid of the ratios of cut slopes. For slopes bounded
above and below with j,k proportional to D, increase B once to obtain both
inequalities. -/
def Grid (p q : ℕ) (B : ℝ) (D₀ : ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ t u, t < u → D₀ ≤ u-t → ∃ j k : ℕ,
    σ u = ((p:ℝ)^j/(q:ℝ)^k)*σ t ∧
    ((u-t:ℕ):ℝ) ≤ B * log ((p:ℝ)^j) ∧
    log (2+(j:ℝ)+(k:ℝ)) ≤ B * log (2+((u-t:ℕ):ℝ))

noncomputable def height (B : ℝ) (l : ℕ) : ℝ := B * (1+(l:ℝ))

theorem height_ge_one {B : ℝ} (hB : 1 ≤ B) (l : ℕ) : 1 ≤ height B l := by
  unfold height
  exact one_le_mul_of_one_le_of_one_le hB (by simp)

theorem mul_exp_twice {x y h : ℝ} (hy : 0 ≤ y) (hx' : x ≤ exp h) (hy' : y ≤ exp h) :
    x*y ≤ exp (2*h) := by
  rw [two_mul, exp_add]
  exact mul_le_mul hx' hy' hy (exp_pos h).le

/-- Past this threshold the aggregate error also fixes a lattice cell
up to parity. -/
theorem exp_small {h r : ℝ} (hh : 1 ≤ h) (hs : 4*h < r) : exp (h-r) < 1/2 := by
  rw [← neg_sub,exp_neg,inv_eq_one_div]
  have h2 : 2 < exp (r-h) := lt_of_lt_of_le (by linarith) (add_one_le_exp (r-h))
  exact one_div_lt_one_div_of_lt (by norm_num) h2

/-- Coprimality of the powers rules out exact resonance, even for composite q. -/
theorem no_resonance {p q j k a b : ℕ} (hc : Nat.Coprime p q) (hb : 0 < b) (hlt : b < p^j) :
    p^j*a ≠ q^k*b := by
  intro h
  have hdiv : p^j ∣ q^k*b := ⟨a,h.symm⟩
  exact hlt.not_ge (Nat.le_of_dvd hb (((hc.pow_left j).pow_right k).dvd_of_dvd_mul_left hdiv))

end Erdos1110.TwoStart

end TwoStartArithmetic

section GoodScales

/-! At arbitrarily large dyadic scales a single reduced approximation
gives polynomial separation of all powers in the window. No quantitative
irrationality measure is required. -/

open Real
namespace Erdos1110.TwoStart

theorem reduced_approximation (α : ℝ) {H : ℕ} (hH : 0 < H) :
    ∃ (n : ℕ) (a : ℤ), 0 < n ∧ n ≤ H ∧ Int.gcd (n:ℤ) a = 1 ∧
      (H:ℝ)*|(n:ℝ)*α-a| ≤ 1 := by
  obtain ⟨r,hr,hle⟩ := Real.exists_rat_abs_sub_le_and_den_le α hH
  have hn : (0:ℝ) < r.den := Nat.cast_pos.mpr r.pos
  refine ⟨r.den,r.num,r.pos,hle,?_,?_⟩
  · rw [Int.gcd_comm,Int.gcd,Int.natAbs_natCast]
    exact r.reduced
  rw [Rat.cast_def, le_div_iff₀ (by positivity)] at hr
  rw [show (r.den:ℝ)*α-r.num = (α-(r.num:ℝ)/r.den)*r.den by
        rw [sub_mul,div_mul_cancel₀ _ hn.ne',mul_comm],abs_mul,abs_of_pos hn]
  calc
    _ ≤ ((H:ℝ)+1) * (|α-(r.num:ℝ)/r.den| * r.den) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = |α-(r.num:ℝ)/r.den| * (((H:ℝ)+1)*r.den) := by ring
    _ ≤ 1 := hr

private theorem finite_gap {α : ℝ} (hα : ∀ n : ℕ, 0 < n → ∀ a : ℤ, (n:ℝ)*α ≠ a)
    (L : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → n ≤ L → ∀ a : ℤ,
      c ≤ |(n:ℝ)*α-a| := by
  induction L with
  | zero => exact ⟨1,one_pos,fun _ h h' => by omega⟩
  | succ L ih =>
    obtain ⟨c,hc,sep⟩ := ih
    let x := ((L+1:ℕ):ℝ)*α
    let b := ⌊x⌋
    have hl : (b:ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hα _ (Nat.succ_pos L) b).symm
    have hu : x < (b:ℝ)+1 := Int.lt_floor_add_one x
    refine ⟨min c (min (x-b) (b+1-x)), lt_min hc (lt_min (sub_pos.mpr hl)
      (sub_pos.mpr hu)),fun n hn hn' a => ?_⟩
    by_cases he : n ≤ L
    · exact (min_le_left _ _).trans (sep n hn he a)
    have : n = L+1 := by omega
    subst n
    change _ ≤ |x-a|
    refine (min_le_right _ _).trans ?_
    by_cases ha : a ≤ b
    · have ha' : (a:ℝ) ≤ b := by exact_mod_cast ha
      exact (min_le_left _ _).trans ((sub_le_sub_left ha' x).trans (le_abs_self _))
    · have ha' : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
      refine (min_le_right _ _).trans ?_
      rw [abs_sub_comm]
      exact (sub_le_sub_right ha' x).trans (le_abs_self _)

/-- Reduced approximants with unbounded denominator. -/
theorem arbitrarily_large_denominator {α : ℝ}
    (hα : ∀ n : ℕ, 0 < n → ∀ a : ℤ, (n:ℝ)*α ≠ a) (L : ℕ) :
    ∃ (n : ℕ) (a : ℤ), L < n ∧ Int.gcd (n:ℤ) a = 1 ∧ (n:ℝ)*|(n:ℝ)*α-a| ≤ 1 := by
  obtain ⟨c,hc,sep⟩ := finite_gap hα L
  obtain ⟨H,hH⟩ := exists_nat_gt (1/c)
  have hH' := (div_lt_iff₀ hc).mp hH
  obtain ⟨n,a,hn,hle,hg,he⟩ :=
    reduced_approximation α (Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1/c).trans hH))
  refine ⟨n,a,?_,hg,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
    (abs_nonneg _)).trans he⟩
  by_contra! hl
  exact hH'.not_ge ((mul_le_mul_of_nonneg_left (sep n hn hl a)
    (Nat.cast_nonneg _)).trans he)

/-- For exponents up to half the denominator, the nonzero integral
determinant has absolute value at least one. -/
theorem separation_of_approximation {α : ℝ} {n j : ℕ} {a : ℤ}
    (hg : Int.gcd (n:ℤ) a = 1) (ha : (n:ℝ)*|(n:ℝ)*α-a| ≤ 1)
    (hj : 0 < j) (hle : 2*j ≤ n) (v : ℤ) :
    1 ≤ 2*(n:ℝ)*|(j:ℝ)*α-v| := by
  have hne : (j:ℤ)*a - n*v ≠ 0 := by
    intro he
    have hd : (n:ℤ) ∣ a*j := ⟨v, by rw [mul_comm,sub_eq_zero.mp he]⟩
    have hh := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
    omega
  have hint : (1:ℤ) ≤ |(j:ℤ)*a-n*v| := by
    have := abs_pos.mpr hne
    omega
  have hreal : (1:ℝ) ≤ |(j:ℝ)*a-n*v| := by exact_mod_cast hint
  rw [show (j:ℝ)*a-n*v = n*(j*α-v) - j*(n*α-a) by ring] at hreal
  have h := hreal.trans (abs_sub _ _)
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)] at h
  have hle' : 2*(j:ℝ) ≤ n := by exact_mod_cast hle
  linarith [(mul_le_mul_of_nonneg_right hle' (abs_nonneg _)).trans ha]

theorem log_ratio_powers {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (j k : ℕ) :
    log ((p:ℝ)^j/(q:ℝ)^k) = ((j:ℝ)*(log p/log q)-k)*log q := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,
    sub_mul,mul_assoc,div_mul_cancel₀ _ (log_pos hq').ne']

theorem log_ratio_irrational {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hc : Nat.Coprime p q) (j : ℕ) (hj : 0 < j) (a : ℤ) :
    (j:ℝ)*(log p/log q) ≠ a := by
  intro he
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have ha : 0 < (a:ℝ) := he ▸ mul_pos (Nat.cast_pos.mpr hj)
    (div_pos (log_pos hp') (log_pos hq'))
  let k := a.toNat
  have hk : (k:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg (Int.cast_nonneg_iff.mp ha.le)
  have hz := log_ratio_powers hp hq j k
  rw [hk,he,sub_self,zero_mul] at hz
  have heq : (p:ℝ)^j/(q:ℝ)^k = 1 := by
    rw [← exp_log (show 0 < (p:ℝ)^j/(q:ℝ)^k by positivity), hz,exp_zero]
  have hnat : p^j = q^k := by
    exact_mod_cast (div_eq_one_iff_eq (by positivity : (q:ℝ)^k ≠ 0)).mp heq
  exact no_resonance (a:=1) (b:=1) (j:=j) (k:=k) hc (by decide)
    (one_lt_pow₀ hp hj.ne') (by rw [hnat])

private theorem abs_log_bound {x : ℝ} (hx : 1/2 ≤ x) : |log x| ≤ 2*|x-1| := by
  have hx' : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hx')
    rw [log_inv] at h
    have hm := mul_le_mul_of_nonneg_right hx (abs_nonneg (x-1))
    have hn := (neg_le_abs (x-1))
    have ht : x⁻¹ ≤ 2*|x-1|+1 := by
      rw [inv_le_iff_one_le_mul₀ hx']
      linarith
    linarith
  · linarith [log_le_sub_one_of_pos hx',le_abs_self (x-1),abs_nonneg (x-1)]

private theorem relative_gap {p q n j : ℕ} {a : ℤ} (hp : 1 < p) (hq : 1 < q)
    (hg : Int.gcd (n:ℤ) a = 1) (ha : (n:ℝ)*|(n:ℝ)*(log p/log q)-a| ≤ 1)
    (hj : 0 < j) (hle : 2*j ≤ n) (k : ℕ) :
    min 1 (log q) ≤ 4*(n:ℝ)*|(p:ℝ)^j/(q:ℝ)^k-1| := by
  have hL := log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  let x := (p:ℝ)^j/(q:ℝ)^k
  change _ ≤ 4*(n:ℝ)*|x-1|
  by_cases hx : 1/2 ≤ x
  · have ht := separation_of_approximation hg ha hj hle (k:ℤ)
    rw [Int.cast_natCast] at ht
    have hl : |x.log| = |(j:ℝ)*(log p/log q)-k| * log q := by
      rw [log_ratio_powers hp hq j k, abs_mul,abs_of_pos hL]
    refine (min_le_right _ _).trans ?_
    calc
      log q ≤ 2*(n:ℝ)*|(j:ℝ)*(log p/log q)-k| * log q :=
        le_mul_of_one_le_left hL.le ht
      _ = 2*(n:ℝ)*|x.log| := by rw [mul_assoc,hl]
      _ ≤ 2*(n:ℝ)*(2*|x-1|) := mul_le_mul_of_nonneg_left (abs_log_bound hx) (by positivity)
      _ = _ := by ring
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    refine (min_le_left _ _).trans ?_
    linarith [neg_le_abs (x-1),mul_le_mul_of_nonneg_right hn (abs_nonneg (x-1))]

private theorem dyadic_fit {K n N : ℕ} (hK : 0 < K) (hN : 2^N*K ≤ n) :
    ∃ t ≥ N, 2^t*K ≤ n ∧ n < 2^(t+1)*K := by
  have he : 2^N ≤ n/K := (Nat.le_div_iff_mul_le hK).mpr hN
  refine ⟨Nat.log 2 (n/K), Nat.le_log_of_pow_le (by decide) he,
    (Nat.le_div_iff_mul_le hK).mp (Nat.pow_log_le_self _
      (ne_of_gt ((by positivity : 0 < 2^N).trans_le he))), ?_⟩
  by_contra! h
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/K)).not_ge
    ((Nat.le_div_iff_mul_le hK).mpr h)

private theorem exponential_budget {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (t : ℕ) :
    exp (-((log A + log 2) * B * (2*((t:ℝ)+1)))) * (A * 2^t) ≤ 1 := by
  have ha : 0 < A := by linarith
  have hc : 0 ≤ log A := log_nonneg hA
  have hd : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hu : (t:ℝ)+1 ≤ B*(2*((t:ℝ)+1)) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) t]
  rw [← exp_log (show 0 < A * 2^t by positivity), ← exp_add, exp_le_one_iff,
    log_mul ha.ne' (by positivity),log_pow]
  linarith [mul_le_mul_of_nonneg_left hu (add_nonneg hc hd),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hc]

/-- The selected dyadic indices are unbounded. The separation estimate
has precisely the exponential form used by the finite upper count. -/
theorem good_scales {p q : ℕ} {D B : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hc : Nat.Coprime p q) (hD : 0 < D) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ good : ℕ → Prop, (∀ N : ℕ, ∃ t ≥ N, good t) ∧
      ∀ t, good t → ∀ j k : ℕ, 0 < j → (j:ℝ) ≤ D * (2:ℝ)^t →
        exp (-(C * B * (2*((t:ℝ)+1)))) ≤ |(p:ℝ)^j/(q:ℝ)^k - 1| := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*D)
  have hK' : 0 < K := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 2*D).trans hK)
  let c := min 1 (log q)
  have hcp : 0 < c := lt_min one_pos (log_pos (by exact_mod_cast hq))
  let A := 8*K/c
  have hA : 1 ≤ A := by
    rw [show A = 8*K/c from rfl, le_div_iff₀ hcp]
    have hkl : (1:ℝ) ≤ K := by exact_mod_cast hK'
    linarith [show c ≤ 1 from min_le_left _ _]
  let good (t : ℕ) := ∃ (n : ℕ) (a : ℤ), 2^t*K ≤ n ∧ n < 2^(t+1)*K ∧
    Int.gcd (n:ℤ) a = 1 ∧ (n:ℝ)*|(n:ℝ)*(log p/log q)-a| ≤ 1
  refine ⟨log A + log 2,add_nonneg (log_nonneg hA) (log_nonneg (by norm_num)),good,?_,?_⟩
  · intro N
    obtain ⟨n,a,hn,hg,ha⟩ :=
      arbitrarily_large_denominator (log_ratio_irrational hp hq hc) (2^N*K)
    obtain ⟨t,ht,hl,hu⟩ := dyadic_fit hK' hn.le
    exact ⟨t,ht,n,a,hl,hu,hg,ha⟩
  intro t ht j k hj hle
  obtain ⟨n,a,hl,hu,hg,ha⟩ := ht
  have hjn : 2*j ≤ n := by
    have hl' : (2:ℝ)^t*K ≤ n := by exact_mod_cast hl
    have h := mul_le_mul_of_nonneg_right hK.le (show (0:ℝ) ≤ 2^t by positivity)
    exact_mod_cast (show 2*(j:ℝ) ≤ n by linarith)
  have hgap := relative_gap hp hq hg ha hj hjn k
  have hu' : (n:ℝ) < (2:ℝ)^(t+1)*K := by exact_mod_cast hu
  rw [pow_succ] at hu'
  let z := |(p:ℝ)^j/(q:ℝ)^k-1|
  have hz : 1 ≤ z * (A * 2^t) := by
    rw [show z * (A * 2^t) = (8*K*2^t*z)/c by unfold A; ring, le_div_iff₀ hcp,one_mul]
    exact hgap.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  exact (mul_le_mul_iff_left₀ (show 0 < A * 2^t by positivity)).mp
    ((exponential_budget hA hB t).trans hz)

end Erdos1110.TwoStart

end GoodScales

section IslandDefs

/-!
Finite weighted bootstrap on a fixed candidate list. Every rank interval
inherits an upper bound at the current rate. The decomposition furnishes
disjoint subintervals covering a positive proportion of its ranks. Each
has either a direct local bound or a short tag followed by two injective
projections with little overlap.
-/

open Finset Erdos1110.Extraction
open scoped Classical

namespace Erdos1110.Island

variable {Ω Α : Type*}

/-- Disjoint rank intervals of length at least L in the interval [a,b). -/
structure Cover (family : Finset (ℕ × ℕ)) (a b L : ℕ) (ρ : ℝ) : Prop where
  inside : ∀ I ∈ family, a ≤ I.1 ∧ I.2 ≤ b
  length : ∀ I ∈ family, L ≤ I.2 - I.1
  disjoint : (family : Set (ℕ × ℕ)).PairwiseDisjoint (fun I => Ico I.1 I.2)
  total : ρ * ((b-a : ℕ) : ℝ) ≤ ∑ I ∈ family, ((I.2-I.1 : ℕ) : ℝ)

/-- A small direct pressure bound at every fixed past. -/
def Dense (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (a b : ℕ) (δ : ℝ) : Prop :=
  LocalBound W c w a b (Real.exp (δ * ((b-a : ℕ) : ℝ)))

/-- At a fixed tag the prefix and suffix projections are both injective. -/
def Cuts (V : Finset Ω) (c : Ω → ℕ → Α) (a b : ℕ) (δ : ℝ) : Prop :=
  ∃ u v : ℕ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ ((v-u : ℕ) : ℝ) ≤ δ * ((b-a : ℕ) : ℝ) ∧
    Separated c a v V ∧ Separated c u b V

/-- A tag of small cost can be fixed before choosing the cuts. -/
def Split (W : Finset Ω) (c : Ω → ℕ → Α) (a b : ℕ) (δ : ℝ) : Prop :=
  ∀ V : Finset Ω, V ⊆ W → V.Nonempty →
    (∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y) → Separated c a b V →
    ∃ tag : Ω → ℕ, ((V.image tag).card : ℝ) ≤ Real.exp (δ * ((b-a : ℕ) : ℝ)) ∧
      ∀ k ∈ V.image tag, Cuts (V.filter (fun x => tag x = k)) c a b δ

/-- The geometric input. K bounds the mean cost of the gaps, δ controls
the rate of both kinds of intervals, and ρ is independent of L. -/
def Decomposes (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (m : ℕ) (g : ℕ → ℝ) (δ K ρ : ℝ) (L N : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ m → N ≤ b - a →
    (∑ i ∈ Ico a b, g i) ≤ K * ((b-a : ℕ) : ℝ) →
    ∃ family : Finset (ℕ × ℕ), Cover family a b L ρ ∧ ∀ I ∈ family,
      Dense W c w I.1 I.2 δ ∨ Split W c I.1 I.2 δ

/-- Uniform estimate on every rank interval and every earlier prefix. -/
def Flat (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ) (m : ℕ)
    (g : ℕ → ℝ) (r z C : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ m →
    LocalBound W c w a b (Real.exp (C + r * ((b-a : ℕ) : ℝ) + z * ∑ i ∈ Ico a b, g i))

/-- Arbitrary tag alphabets suffice. Use the finite image to give the
tags numerical labels before summing over them. -/
theorem split_of_tag {τ : Type*} {W : Finset Ω} {c : Ω → ℕ → Α}
    {a b : ℕ} {δ : ℝ}
    (h : ∀ V : Finset Ω, V ⊆ W → V.Nonempty →
      (∀ x ∈ V, ∀ y ∈ V, Agrees c 0 a x y) → Separated c a b V →
      ∃ tag : Ω → τ, ((V.image tag).card : ℝ) ≤ Real.exp (δ * ((b-a : ℕ) : ℝ)) ∧
        ∀ U : Finset Ω, U ⊆ V → U.Nonempty →
          (∀ x ∈ U, ∀ y ∈ U, tag x = tag y) → Cuts U c a b δ) :
    Split W c a b δ := by
  intro V hs hv past sep
  obtain ⟨tag, cost, cuts⟩ := h V hs hv past sep
  let P := V.image tag
  let e := Fintype.equivFin P
  let f : τ → ℕ := fun x => if hx : x ∈ P then (e ⟨x, hx⟩).val else 0
  have inj (x y : τ) (hx : x ∈ P) (hy : y ∈ P) (eq : f x = f y) : x = y := by
    simp only [f, dite_eq_left hx, dite_eq_left hy] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  refine ⟨f ∘ tag, ?_, ?_⟩
  · rw [← image_image]
    exact le_trans (Nat.cast_le.mpr card_image_le) cost
  intro k hk
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
  apply cuts (V.filter (fun y => f (tag y) = f (tag x))) (filter_subset _ _)
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  intro y hy z hz
  exact inj _ _ (mem_image_of_mem _ (mem_filter.mp hy).1)
    (mem_image_of_mem _ (mem_filter.mp hz).1)
    ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)

end Erdos1110.Island

end IslandDefs

section ConcentricDefs

/-! Separated clusters in a rank interval, with a prescribed tail. -/

namespace Erdos1110.Island

open Finset

/-- The first rank of each cluster of good ranks in S. -/
def leaders (x : ℕ → ℕ) (S : Finset ℕ) (l : ℕ) : Finset ℕ :=
  S.filter fun i => ∀ j ∈ S, j < i → x j + l ≤ x i

/-- Good ranks in the cluster starting at i. -/
def members (x : ℕ → ℕ) (S : Finset ℕ) (l i : ℕ) : Finset ℕ :=
  S.filter fun j => i ≤ j ∧ x j < x i + l

/-- On ranks [a,b), the good positions lie in an interval of length L.
The rank b witnesses a long following interval. Exceptional symbols,
including all the ones in that tail, are paid for. -/
structure Frame (x : ℕ → ℕ) (m a b C l L : ℕ) (η : ℝ) (S : Finset ℕ) : Prop where
  end_lt : b < m
  pos : 0 < l
  scale : (C+1) * l ≤ L
  inside : S ⊆ Ico a b
  first : a ∈ S
  short : ∀ i ∈ S, x i < x a + L
  tail : x a + (C+1) * L ≤ x b
  gap : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j < x i + l ∨ x i + (C+1) * l ≤ x j
  small : ∀ i ∈ S, ((members x S l i).card : ℝ) ≤ η * ((b-a : ℕ) : ℝ)
  few : ((leaders x S l).card : ℝ) ≤ η * ((b-a : ℕ) : ℝ)
  exceptions : ((b-a-S.card : ℕ) : ℝ) ≤ η * ((b-a : ℕ) : ℝ)

end Erdos1110.Island

end ConcentricDefs

section ConcentricPlan

/-! Interfaces for the finite choice of the two radii. -/

namespace Erdos1110.Island

open Finset

/-- A chosen width and a threshold for the local pressure bound. -/
def DenseAt {Ω Α : Type*} (W : Finset Ω) (c : Ω → ℕ → Α) (w : Ω → ℕ → ℝ)
    (x : ℕ → ℕ) (m j U : ℕ) (δ K' : ℝ) : Prop :=
  ∀ a b, a ≤ b → b ≤ m → U ≤ b - a → x (b-1) - x a ≤ 2^j →
    (∑ i ∈ Ico a (b-1), Packing.gapCost x i) ≤ K' * ((b-a : ℕ) : ℝ) →
      Dense W c w a b δ

def Framed {Ω Α : Type*} (W : Finset Ω) (c : Ω → ℕ → Α)
    (x : ℕ → ℕ) (m C : ℕ) (η δ : ℝ) : Prop :=
  ∀ a b l L S, Frame x m a b C l L η S → Split W c a b δ

/-- There are arbitrarily large admissible scales with arbitrarily small
ratio between the log threshold and the scale index. -/
def GoodScales (P : ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ j₀ : ℕ, ∃ j U : ℕ, j₀ ≤ j ∧ j ≤ U ∧
    Real.log (U : ℝ) ≤ ε * j ∧ P j U

/-- The two scales need only a common interpretation of the data. -/
def Plans (P : ℕ → ℕ → Prop) (C : ℕ) (η δ K ρ K' : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ N : ℕ, ∀ {Ω Α : Type*} (W : Finset Ω) (c : Ω → ℕ → Α)
    (w : Ω → ℕ → ℝ) (x : ℕ → ℕ) (m : ℕ) (g : ℕ → ℝ),
    StrictMonoOn x (↑(range m) : Set ℕ) →
    (∀ i < m, 0 ≤ g i) →
    (∀ i, i+1 < m → Packing.gapCost x i ≤ g i) →
    Framed W c x m C η δ →
    (∀ j U, P j U → DenseAt W c w x m j U δ K') →
    Decomposes W c w m g δ K ρ L N

end Erdos1110.Island

end ConcentricPlan

section ConcentricBalls

/-!
# Selection of a scale by the sizes of concentric intervals

At a centre whose population does not double, another such centre must
be close or far away. Most of the centres satisfy this at one common
scale if the logarithm of the maximum population grows slowly enough.
-/

namespace Erdos1110.Island
open Finset Real

variable {x : ℕ → ℕ} {I S : Finset ℕ} {i j r R C U t h : ℕ}

/-- Closed ball of radius r on the given finite list of ranks. -/
def ball (x : ℕ → ℕ) (I : Finset ℕ) (i r : ℕ) : Finset ℕ :=
  I.filter fun j => x j ≤ x i + r ∧ x i ≤ x j + r

@[simp] theorem mem_ball : j ∈ ball x I i r ↔
    j ∈ I ∧ x j ≤ x i + r ∧ x i ≤ x j + r := mem_filter

theorem ball_pos (hi : i ∈ I) : 0 < (ball x I i r).card :=
  card_pos.mpr ⟨i, mem_ball.mpr ⟨hi, by omega, by omega⟩⟩

theorem ball_mono (x : ℕ → ℕ) (I : Finset ℕ) (i : ℕ) {r s : ℕ} (h : r ≤ s) :
    ball x I i r ⊆ ball x I i s := by
  intro j hj
  obtain ⟨hm,h₁,h₂⟩ := mem_ball.mp hj
  exact mem_ball.mpr ⟨hm, by omega, by omega⟩

/-- A gap in distances follows just from two inclusions and disjointness. -/
theorem gap_of_lt_double {s : ℕ}
    (hi : (ball x I i s).card < 2 * (ball x I i r).card)
    (hj : (ball x I j s).card < 2 * (ball x I j r).card)
    (hle : x i ≤ x j) (hrs : r ≤ s) :
    x j ≤ x i + 2 * r ∨ x i + s < x j + r := by
  by_contra! h
  have hd : Disjoint (ball x I i r) (ball x I j r) := by
    apply disjoint_left.mpr
    intro k h₁ h₂
    simp only [mem_ball] at h₁ h₂
    omega
  have hs : ball x I i r ∪ ball x I j r ⊆ ball x I i s := by
    intro k hk
    simp only [mem_union, mem_ball] at hk ⊢
    rcases hk with hk | hk <;> exact ⟨hk.1, by omega, by omega⟩
  have ht : ball x I i r ∪ ball x I j r ⊆ ball x I j s := by
    intro k hk
    simp only [mem_union, mem_ball] at hk ⊢
    rcases hk with hk | hk <;> exact ⟨hk.1, by omega, by omega⟩
  have hx := card_le_card hs
  have hy := card_le_card ht
  rw [card_union_of_disjoint hd] at hx hy
  omega

def doubles (x : ℕ → ℕ) (I S : Finset ℕ) (R t : ℕ) : Finset ℕ :=
  S.filter fun i => 2 * (ball x I i (R ^ t)).card ≤ (ball x I i (R ^ (t+1))).card

noncomputable def population (x : ℕ → ℕ) (I S : Finset ℕ) (R t : ℕ) : ℝ :=
  ∑ i ∈ S, log ((ball x I i (R ^ t)).card : ℝ)

theorem doubling_cost (hs : S ⊆ I) (hR : 1 ≤ R) (t : ℕ) :
    ((doubles x I S R t).card : ℝ) * log 2 ≤
      population x I S R (t+1) - population x I S R t := by
  unfold population
  rw [← sum_sub_distrib]
  have eq : ((doubles x I S R t).card : ℝ) * log 2 =
      ∑ _i ∈ doubles x I S R t, log 2 := by simp
  rw [eq, doubles, sum_filter]
  refine sum_le_sum fun i hi => ?_
  have h₀ : 0 < ((ball x I i (R ^ t)).card : ℝ) :=
    Nat.cast_pos.mpr (ball_pos (hs hi))
  split_ifs with he
  · apply le_sub_iff_add_le.mpr
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) h₀.ne']
    apply log_le_log (by positivity)
    exact_mod_cast he
  · apply sub_nonneg.mpr
    exact log_le_log h₀ (Nat.cast_le.mpr
      (card_le_card (ball_mono x I i (Nat.pow_le_pow_right hR (Nat.le_succ t)))))

theorem slow_scale (hs : S ⊆ I) (hR : 1 ≤ R) {z : ℝ} (hh : 0 < h)
    (hu : ∀ i ∈ S, (ball x I i (R ^ (h + h))).card ≤ U)
    (hlog : log (U : ℝ) ≤ z * log 2 * h) :
    ∃ t : ℕ, h ≤ t ∧ t < h + h ∧
      ((doubles x I S R t).card : ℝ) ≤ z * S.card := by
  by_contra! he
  have pos : 0 < log 2 := log_pos (by norm_num)
  have hsum : (∑ _k ∈ range h, z * S.card * log 2) <
      ∑ k ∈ range h, (population x I S R (h + k + 1) - population x I S R (h + k)) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hh.ne')
    intro k hk
    have hk' := mem_range.mp hk
    exact (mul_lt_mul_of_pos_right (he (h+k) (by omega) (by omega)) pos).trans_le
      (doubling_cost hs hR _)
  have tel : (∑ k ∈ range h, (population x I S R (h + k + 1) -
      population x I S R (h + k))) = population x I S R (h+h) - population x I S R h := by
    simpa only [Nat.add_assoc, Nat.add_zero] using
      sum_range_sub (fun k => population x I S R (h+k)) h
  rw [tel, sum_const, card_range, nsmul_eq_mul] at hsum
  have hpn : 0 ≤ population x I S R h := by
    apply sum_nonneg
    intro i hi
    apply log_nonneg
    exact_mod_cast (show 1 ≤ (ball x I i (R^h)).card from ball_pos (hs hi))
  have hup : population x I S R (h+h) ≤ (S.card : ℝ) * (z * log 2 * h) := by
    calc
      _ ≤ ∑ _i ∈ S, z * log 2 * h := by
        refine sum_le_sum fun i hi => ?_
        exact (log_le_log (Nat.cast_pos.mpr (ball_pos (hs hi)))
          (Nat.cast_le.mpr (hu i hi))).trans hlog
      _ = _ := by simp
  linarith

/-- A simultaneous separation condition for all the surviving centres. -/
def Spaced (x : ℕ → ℕ) (S : Finset ℕ) (C l : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≤ j → x j < x i + l ∨ x i + (C+1) * l ≤ x j

theorem Spaced.mono {T : Finset ℕ} {l : ℕ}
    (h : Spaced x S C l) (hs : T ⊆ S) : Spaced x T C l :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem select_spaced (hs : S ⊆ I) (hx : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → x i ≤ x j)
    (hR : 3*(C+1)+1 ≤ R) {z : ℝ} (hh : 0 < h)
    (hu : ∀ i ∈ S, (ball x I i (R ^ (h + h))).card ≤ U)
    (hlog : log (U : ℝ) ≤ z * log 2 * h) :
    ∃ l : ℕ, ∃ T : Finset ℕ, R^h ≤ l ∧ l ≤ R^(h+h) ∧ T ⊆ S ∧
      ((S.card - T.card : ℕ) : ℝ) ≤ z * S.card ∧ Spaced x T C l := by
  have h₁ : 1 ≤ R := by omega
  obtain ⟨t,ht,he,hc⟩ := slow_scale hs h₁ hh hu hlog
  let T := S \ doubles x I S R t
  have htS : T ⊆ S := sdiff_subset
  have nd : ∀ i ∈ T, (ball x I i (R^(t+1))).card < 2 * (ball x I i (R^t)).card := by
    intro i hi
    have hi' := mem_sdiff.mp hi
    exact lt_of_not_ge fun h => hi'.2 (mem_filter.mpr ⟨hi'.1,h⟩)
  have hp : 1 ≤ R^t := Nat.pow_pos h₁
  have hsize : (C+1)*(2*R^t+1) + R^t ≤ R^(t+1) := by
    rw [pow_succ']
    refine le_trans ?_ (Nat.mul_le_mul_right _ hR)
    rw [Nat.add_mul (3*(C+1)) 1, Nat.one_mul, Nat.mul_comm 3 (C+1), Nat.mul_assoc (C+1) 3]
    exact Nat.add_le_add (Nat.mul_le_mul_left (C+1) (by omega)) le_rfl
  have hle : R^t ≤ R^(t+1) := Nat.pow_le_pow_right h₁ (by omega)
  refine ⟨2 * R^t + 1,T,?_,?_,htS,?_,?_⟩
  · exact (Nat.pow_le_pow_right h₁ ht).trans (by omega)
  · refine le_trans ?_ (Nat.pow_le_pow_right h₁ (show t+1 ≤ h+h from he))
    have hbig : 2 * R^t + 1 ≤ (C+1)*(2*R^t+1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hsub : doubles x I S R t ⊆ S := filter_subset _ _
    have htcard : T.card = S.card - (doubles x I S R t).card := card_sdiff_of_subset hsub
    rw [htcard]
    apply le_trans _ hc
    exact Nat.cast_le.mpr (by omega)
  · intro i hi j hj hij
    rcases gap_of_lt_double (nd i hi) (nd j hj)
      (hx i (hs (htS hi)) j (hs (htS hj)) hij) hle with ha | ha
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Erdos1110.Island

end ConcentricBalls

section ConcentricDense

/-! A maximal disjoint family of short blocks of U ranks either
provides a dense cover or controls every large ball by the union of
the blocks with their lengths tripled. -/

namespace Erdos1110.Island
open Finset
open scoped Classical

variable {Ω Α : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
    {x : ℕ → ℕ} {g : ℕ → ℝ} {m a b U D L : ℕ} {K ζ δ : ℝ}

def shortStarts (x : ℕ → ℕ) (a b U D : ℕ) : Finset ℕ :=
  (Ico a b).filter fun r => r+U ≤ b ∧ x (r+U-1)-x r ≤ D

private theorem large_ball_block (hbm : b ≤ m) (hx : StrictMonoOn x ↑(range m))
    (hU : 1 ≤ U) {i : ℕ} (hi : i ∈ Ico a b)
    (hsize : 4*U < (ball x (Ico a b) i D).card) :
    ∃ r ∈ shortStarts x a b U D, r ≤ i ∧ i < r+U := by
  obtain ⟨hai,hib⟩ := mem_Ico.mp hi
  have he : ∃ j ∈ ball x (Ico a b) i D, i+U ≤ j ∨ j+U ≤ i := by
    by_contra! he
    have hs : ball x (Ico a b) i D ⊆ Ico (i-U) (i+U) := by
      intro j hj
      have h := he j hj
      rw [mem_Ico]
      omega
    have hh := card_le_card hs
    rw [Nat.card_Ico] at hh
    omega
  obtain ⟨j,hj,hgap⟩ := he
  obtain ⟨hij,h₁,h₂⟩ := mem_ball.mp hj
  obtain ⟨haj,hjb⟩ := mem_Ico.mp hij
  rcases hgap with h|h
  · have hh : x (i+U-1) ≤ x j := hx.monotoneOn (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)) (by omega)
    exact ⟨i,mem_filter.mpr ⟨hi,by omega,by omega⟩,le_rfl,by omega⟩
  · let r := i+1-U
    have hr : r+U = i+1 := by unfold r; omega
    have hh : x j ≤ x r := hx.monotoneOn (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)) (by omega)
    refine ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,?_⟩,by omega,by omega⟩
    rw [hr,Nat.add_sub_cancel]
    omega

private theorem block_net (s : Finset ℕ) (hU : 1 ≤ U) :
    ∃ T ⊆ s, (T : Set ℕ).PairwiseDisjoint (fun i => Ico i (i+U)) ∧
      ∀ i ∈ s, ∃ j ∈ T, i < j+U ∧ j < i+U := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T,hT,hpair,hcover⟩ := ih
    by_cases h : ∃ j ∈ T, i < j+U ∧ j < i+U
    · refine ⟨T,hT.trans (subset_insert _ _),hpair,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact h
      · exact hcover j hj
    refine ⟨insert i T,insert_subset_insert i hT,?_,?_⟩
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with hej|hjT <;> rcases mem_insert.mp hk with hek|hkT
      · exact (hjk (hej.trans hek.symm)).elim
      · refine disjoint_left.mpr fun u hu hv => h ⟨k,hkT,?_⟩
        simp only [mem_Ico] at hu hv
        omega
      · refine disjoint_left.mpr fun u hu hv => h ⟨j,hjT,?_⟩
        simp only [mem_Ico] at hu hv
        omega
      · exact hpair hjT hkT hjk
    · intro j hj
      rcases mem_insert.mp hj with he|hj
      · exact ⟨i,mem_insert_self _ _,by omega,by omega⟩
      obtain ⟨k,hk,hk'⟩ := hcover j hj
      exact ⟨k,mem_insert_of_mem hk,hk'⟩

private theorem small_balls_of_few_blocks
    (hbm : b ≤ m) (hx : StrictMonoOn x ↑(range m)) (hU : 1 ≤ U)
    {T : Finset ℕ} (hnet : ∀ i ∈ shortStarts x a b U D, ∃ j ∈ T, i < j+U ∧ j < i+U)
    (hfew : (T.card:ℝ)*U ≤ ζ*((b-a:ℕ):ℝ)) :
    ∃ S ⊆ Ico a b, ((b-a-S.card:ℕ):ℝ) ≤ 3*ζ*((b-a:ℕ):ℝ) ∧
      ∀ i ∈ S, (ball x (Ico a b) i D).card ≤ 4*U := by
  let B := (Ico a b).filter fun i => 4*U < (ball x (Ico a b) i D).card
  have hb : B ⊆ T.biUnion (fun j => Ico (j-U) (j+2*U)) := by
    intro i hi
    obtain ⟨hi,hsize⟩ := mem_filter.mp hi
    obtain ⟨r,hr,hl,hu⟩ := large_ball_block hbm hx hU hi hsize
    obtain ⟨j,hj,h₁,h₂⟩ := hnet r hr
    exact mem_biUnion.mpr ⟨j,hj,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have hc : B.card ≤ T.card * (3*U) := by
    refine (card_le_card hb).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ T, 3*U := sum_le_sum fun j _ => by rw [Nat.card_Ico]; omega
      _ = _ := by simp
  have hsub : B ⊆ Ico a b := filter_subset _ _
  refine ⟨Ico a b \ B,sdiff_subset,?_,fun i hi => ?_⟩
  · rw [card_sdiff_of_subset hsub,Nat.card_Ico]
    refine (Nat.cast_le.mpr (show b-a-(b-a-B.card) ≤ T.card*(3*U) by omega)).trans ?_
    push_cast
    linarith
  · exact le_of_not_gt fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hh⟩)

private theorem cheap_blocks {T : Finset ℕ} (hT : T ⊆ shortStarts x a b U D)
    (hpair : (T : Set ℕ).PairwiseDisjoint (fun i => Ico i (i+U)))
    (hbm : b ≤ m) (hg : ∀ i < m, 0 ≤ g i) (hK : 0 ≤ K) (hζ : 0 < ζ)
    (hcost : (∑ i ∈ Ico a b, g i) ≤ K*((b-a:ℕ):ℝ))
    (hmany : ζ*((b-a:ℕ):ℝ) ≤ (T.card:ℝ)*U) :
    ∃ V ⊆ T, (ζ/2)*((b-a:ℕ):ℝ) ≤ (V.card:ℝ)*U ∧
      ∀ i ∈ V, (∑ j ∈ Ico i (i+U), g j) ≤ (2*K/ζ)*U := by
  let V := T.filter fun i => (∑ j ∈ Ico i (i+U), g j) ≤ (2*K/ζ)*U
  let E := T \ V
  have hv : V ⊆ T := filter_subset _ _
  have he : E ⊆ T := sdiff_subset
  have hpe : (E : Set ℕ).PairwiseDisjoint (fun i => Ico i (i+U)) := by
    intro i hi j hj hij
    exact hpair (he hi) (he hj) hij
  have hi : E.biUnion (fun i => Ico i (i+U)) ⊆ Ico a b := by
    intro j hj
    obtain ⟨i,hi,hji⟩ := mem_biUnion.mp hj
    obtain ⟨hi',hu,_⟩ := mem_filter.mp (hT (he hi))
    simp only [mem_Ico] at hi' hji ⊢
    omega
  have hc : (E.card:ℝ)*U ≤ (ζ/2)*((b-a:ℕ):ℝ) := by
    by_cases hen : E.Nonempty
    · have htotal : (E.card:ℝ)*((2*K/ζ)*U) < K*((b-a:ℕ):ℝ) := by
        calc
          _ = ∑ _i ∈ E, (2*K/ζ)*U := by simp
          _ < ∑ i ∈ E, ∑ j ∈ Ico i (i+U), g j := by
            refine sum_lt_sum_of_nonempty hen fun i hi => lt_of_not_ge fun h => ?_
            exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨he hi,h⟩)
          _ = ∑ j ∈ E.biUnion (fun i => Ico i (i+U)), g j := by rw [sum_biUnion hpe]
          _ ≤ ∑ j ∈ Ico a b, g j := sum_le_sum_of_subset_of_nonneg hi
            (fun j hj _ => hg j ((mem_Ico.mp hj).2.trans_le hbm))
          _ ≤ _ := hcost
      by_contra! h
      apply htotal.not_ge
      calc
        _ = (2*K/ζ)*((ζ/2)*((b-a:ℕ):ℝ)) := by field_simp
        _ ≤ (2*K/ζ)*((E.card:ℝ)*U) := mul_le_mul_of_nonneg_left h.le (by positivity)
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hen,card_empty,Nat.cast_zero,zero_mul]
      positivity
  refine ⟨V,hv,?_,fun i hi => (mem_filter.mp hi).2⟩
  have hcount : (E.card:ℝ) + V.card = T.card := by
    exact_mod_cast (show E.card + V.card = T.card by
      unfold E
      rw [card_sdiff_of_subset hv,Nat.sub_add_cancel (card_le_card hv)])
  rw [← hcount,add_mul] at hmany
  linarith

theorem dense_or_small_balls (_hab : a ≤ b) (hbm : b ≤ m)
    (hx : StrictMonoOn x ↑(range m)) (hg : ∀ i < m, 0 ≤ g i) (hK : 0 ≤ K)
    (hcost : (∑ i ∈ Ico a b, g i) ≤ K*((b-a:ℕ):ℝ))
    (hU : 1 ≤ U) (hL : L ≤ U) (hζ : 0 < ζ)
    (hd : ∀ r s : ℕ, a ≤ r → r ≤ s → s ≤ b → U ≤ s-r → x (s-1)-x r ≤ D →
      (∑ i ∈ Ico r s, g i) ≤ (2*K/ζ)*((s-r:ℕ):ℝ) → Dense W c w r s δ) :
    (∃ family, Cover family a b L (ζ/2) ∧ ∀ I ∈ family, Dense W c w I.1 I.2 δ) ∨
    ∃ S ⊆ Ico a b, ((b-a-S.card:ℕ):ℝ) ≤ 3*ζ*((b-a:ℕ):ℝ) ∧
      ∀ i ∈ S, (ball x (Ico a b) i D).card ≤ 4*U := by
  obtain ⟨T,hT,hpair,hnet⟩ := block_net (shortStarts x a b U D) hU
  rcases le_total (ζ*((b-a:ℕ):ℝ)) ((T.card:ℝ)*U) with hmany|hfew
  · obtain ⟨V,hV,hcount,hcheap⟩ := cheap_blocks hT hpair hbm hg hK hζ hcost hmany
    let F (i : ℕ) := (i,i+U)
    have hinj : Set.InjOn F ↑V := fun _ _ _ _ h => congrArg Prod.fst h
    refine Or.inl ⟨V.image F,⟨?_,?_,?_,?_⟩,?_⟩
    · intro I hI
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hI
      obtain ⟨h,h',_⟩ := mem_filter.mp (hT (hV hi))
      exact ⟨(mem_Ico.mp h).1,h'⟩
    · intro I hI
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hI
      simpa only [F,Nat.add_sub_cancel_left] using hL
    · intro I hI J hJ hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hI
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hJ
      exact hpair (hV hi) (hV hj) (fun he => hne (congrArg F he))
    · rw [sum_image hinj]
      simpa [F] using hcount
    · intro I hI
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hI
      obtain ⟨h,h',hx'⟩ := mem_filter.mp (hT (hV hi))
      exact hd i (i+U) (mem_Ico.mp h).1 (by omega) h' (by omega) hx'
        (by simpa using hcheap i hi)
  · exact Or.inr (small_balls_of_few_blocks hbm hx hU hnet hfew)

/-- One application of the covering dichotomy and the concentric-ball
argument. The population bound survives restriction to any subset. -/
theorem dense_or_spaced {h R C : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    (hx : StrictMonoOn x ↑(range m)) (hg : ∀ i < m, 0 ≤ g i) (hK : 0 ≤ K)
    (hcost : (∑ i ∈ Ico a b, g i) ≤ K*((b-a:ℕ):ℝ))
    (hU : 1 ≤ U) (hL : L ≤ U) (hζ : 0 < ζ)
    (hd : ∀ r s : ℕ, a ≤ r → r ≤ s → s ≤ b → U ≤ s-r → x (s-1)-x r ≤ D →
      (∑ i ∈ Ico r s, g i) ≤ (2*K/ζ)*((s-r:ℕ):ℝ) → Dense W c w r s δ)
    (hlog : Real.log ((4*U:ℕ):ℝ) ≤ ζ * Real.log 2 * h)
    (hh : 0 < h) (hR : 3*(C+1)+1 ≤ R) (hD : R^(h+h) ≤ D) :
    (∃ family, Cover family a b L (ζ/2) ∧ ∀ I ∈ family, Dense W c w I.1 I.2 δ) ∨
    ∃ l : ℕ, ∃ T : Finset ℕ, R^h ≤ l ∧ l ≤ R^(h+h) ∧ T ⊆ Ico a b ∧
      ((b-a-T.card:ℕ):ℝ) ≤ 4*ζ*((b-a:ℕ):ℝ) ∧ Spaced x T C l ∧
      ∀ i ∈ T, (ball x (Ico a b) i D).card ≤ 4*U := by
  rcases dense_or_small_balls hab hbm hx hg hK hcost hU hL hζ hd with hcov|⟨S,hS,h₁,hb⟩
  · exact Or.inl hcov
  have hmon : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≤ j → x i ≤ x j := by
    intro i hi j hj hij
    exact hx.monotoneOn (mem_range.mpr ((mem_Ico.mp hi).2.trans_le hbm))
      (mem_range.mpr ((mem_Ico.mp hj).2.trans_le hbm)) hij
  have hball (i : ℕ) (hi : i ∈ S) : (ball x (Ico a b) i (R^(h+h))).card ≤ 4*U :=
    (card_le_card (ball_mono x (Ico a b) i hD)).trans (hb i hi)
  obtain ⟨l,T,hl,hu,hT,h₂,hspace⟩ := select_spaced hS hmon hR hh hball hlog
  refine Or.inr ⟨l,T,hl,hu,hT.trans hS,?_,hspace,fun i hi => hb i (hT hi)⟩
  have hs : S.card ≤ b-a := by simpa using card_le_card hS
  have ht := card_le_card hT
  rw [Nat.cast_sub hs] at h₁
  rw [Nat.cast_sub ht] at h₂
  rw [Nat.cast_sub (ht.trans hs)]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hζ.le]

open Filter Real in
/-- Fix the rate before selecting either dyadic scale. The exponent h
of the smallest radius can subsequently be required as large as needed. -/
theorem spaced_parameters (R : ℕ) (hR : 0 < R) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, ∀ U : ℕ, j ≤ U →
      log U ≤ ε*j → ∃ h : ℕ, N ≤ h ∧ 0 < h ∧ R^(h+h) ≤ 2^j ∧
        log ((4*U:ℕ):ℝ) ≤ ζ*log 2*h := by
  let B := 2*R
  have hB : 0 < B := by unfold B; positivity
  let ε := ζ*log 2/(4*B)
  have hε : 0 < ε := div_pos (mul_pos hζ (log_pos (by norm_num))) (by positivity)
  have he : ε*(4*B) = ζ*log 2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,hε,fun N => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (log 4/ε)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop ((N+1)*B)] with j hj hj'
  intro U hu hlog
  let h := j/B
  have hn : N+1 ≤ h := (Nat.le_div_iff_mul_le hB).mpr hj'
  have hpos : 0 < U := lt_of_lt_of_le (by positivity : 0 < (N+1)*B) (hj'.trans hu)
  refine ⟨h,by omega,by omega,?_,?_⟩
  · calc
      _ ≤ (2^R)^(h+h) := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=R)).le _
      _ = 2^(h*B) := by rw [← pow_mul,show R*(h+h) = h*B by unfold B; ring]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self j B)
  · have hs : log 4 ≤ ε*j := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (hM.le.trans (Nat.cast_le.mpr hj))
    have hle : (j:ℝ) ≤ (B:ℝ)*(2*h) := by
      exact_mod_cast (Nat.lt_mul_div_succ j hB).le.trans
        (Nat.mul_le_mul_left B (show h+1 ≤ 2*h by omega))
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity),← he]
    linarith [mul_le_mul_of_nonneg_left hle hε.le]

end Erdos1110.Island

end ConcentricDense

section ConcentricGroups

/-!
# Consecutive leaders and the price of large gaps

Every good rank belongs to a short cluster. Except for the last cluster
we can use the next leader as a witness for the end of a quiet tail.
-/

namespace Erdos1110.Island
open Finset Real

variable {x : ℕ → ℕ} {a b m C l L i j : ℕ} {S T : Finset ℕ}

/-- Rank intervals between consecutive entries of T. -/
def cells (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter fun p => p.1 < p.2 ∧ ∀ k ∈ T, p.1 < k → p.2 ≤ k

theorem mem_cells {u : ℕ × ℕ} : u ∈ cells T ↔
    (u.1 ∈ T ∧ u.2 ∈ T) ∧ u.1 < u.2 ∧ ∀ k ∈ T, u.1 < k → u.2 ≤ k := by
  rw [cells, mem_filter, mem_product]

theorem cell_exists (hi : i ∈ T) (hj : j ∈ T) (hij : i < j) :
    ∃ k, (i,k) ∈ cells T := by
  let P := T.filter fun k => i < k
  have hP : P.Nonempty := ⟨j,mem_filter.mpr ⟨hj,hij⟩⟩
  obtain ⟨hm,hl⟩ := mem_filter.mp (min'_mem P hP)
  exact ⟨_,mem_cells.mpr ⟨⟨hi,hm⟩,hl,fun k hk hik =>
    min'_le _ k (mem_filter.mpr ⟨hk,hik⟩)⟩⟩

theorem cells_disjoint (T : Finset ℕ) :
    (cells T : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => Ico p.1 p.2) := by
  intro u hu v hv hne
  obtain ⟨⟨ha,hb⟩,hab,hu⟩ := mem_cells.mp hu
  obtain ⟨⟨hc,hd⟩,hcd,hv⟩ := mem_cells.mp hv
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hj
  rcases lt_trichotomy u.1 v.1 with he | he | he
  · exact (hu _ hc he).not_gt (lt_of_le_of_lt h₃ h₂)
  · apply hne
    exact Prod.ext he (le_antisymm (hu _ hd (he.trans_lt hcd)) (hv _ hb (he.symm.trans_lt hab)))
  · exact (hv _ ha he).not_gt (lt_of_le_of_lt h₁ h₄)

theorem card_le_cells (T : Finset ℕ) : T.card ≤ (cells T).card + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | h
  · simp
  have sub : T ⊆ insert (T.max' h) ((cells T).image Prod.fst) := by
    intro i hi
    rcases (le_max' _ i hi).eq_or_lt with eq | hl
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨j,hj⟩ := cell_exists hi (max'_mem _ h) hl
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨_,hj,rfl⟩))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

theorem local_span {g : ℕ → ℝ} (h : ∀ i, i+1 < m → Packing.gapCost x i ≤ g i)
    (hab : a ≤ b) (hb : b < m) :
    log (1 + ((x b - x a : ℕ) : ℝ)) ≤ ∑ i ∈ Ico a b, g i := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    refine le_trans ?_ (add_le_add (ih (by omega)) (h b hb))
    unfold Packing.gapCost
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    have hdist : ((x (b+1) - x a : ℕ) : ℝ) ≤ ((x b - x a : ℕ) : ℝ) +
        ((x (b+1) - x b : ℕ) : ℝ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (x b - x a))
      (Nat.cast_nonneg (α := ℝ) (x (b+1) - x b))]

@[simp] theorem mem_leaders :
    i ∈ leaders x S l ↔ i ∈ S ∧ ∀ j ∈ S, j < i → x j + l ≤ x i := mem_filter

theorem leaders_subset (x : ℕ → ℕ) (S : Finset ℕ) (l : ℕ) :
    leaders x S l ⊆ S := filter_subset _ _

theorem sum_cells_le {g : ℕ → ℝ} {F : Finset (ℕ × ℕ)}
    (sub : F ⊆ cells T) (hT : T ⊆ Ico a b) (hg : ∀ i ∈ Ico a b, 0 ≤ g i) :
    (∑ p ∈ F, ∑ i ∈ Ico p.1 p.2, g i) ≤ ∑ i ∈ Ico a b, g i := by
  have hd : (F : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => Ico p.1 p.2) :=
    fun _ h _ h' hne => cells_disjoint T (sub h) (sub h') hne
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => hg i hi)
  intro i hi
  obtain ⟨p,hp,hpi⟩ := mem_biUnion.mp hi
  obtain ⟨⟨hl,hr⟩,_,_⟩ := mem_cells.mp (sub hp)
  obtain ⟨ha,_⟩ := mem_Ico.mp (hT hl)
  obtain ⟨_,hb⟩ := mem_Ico.mp (hT hr)
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hpi
  exact mem_Ico.mpr ⟨ha.trans hl',hr'.trans hb⟩

theorem leaders_charge {g : ℕ → ℝ} (hs : S ⊆ Ico a b)
    (hbm : b ≤ m) (hg : ∀ i < m, 0 ≤ g i)
    (h : ∀ i, i+1 < m → Packing.gapCost x i ≤ g i) (l : ℕ) :
    ((leaders x S l).card : ℝ) * log (1 + (l:ℝ)) ≤
      (∑ i ∈ Ico a b, g i) + log (1 + (l:ℝ)) := by
  let T := leaders x S l
  have hT : T ⊆ Ico a b := (leaders_subset ..).trans hs
  have hc : (T.card : ℝ) ≤ ((cells T).card : ℝ) + 1 := by exact_mod_cast card_le_cells T
  have hn : 0 ≤ log (1 + (l : ℝ)) := log_nonneg (by simp)
  have hl : ((cells T).card : ℝ) * log (1 + (l:ℝ)) ≤ ∑ i ∈ Ico a b, g i := by
    refine le_trans ?_ (sum_cells_le (Subset.rfl : cells T ⊆ cells T) hT
      (fun i hi => hg i ((mem_Ico.mp hi).2.trans_le hbm)))
    rw [show ((cells T).card : ℝ) * log (1 + (l : ℝ)) =
      ∑ _i ∈ cells T, log (1 + (l : ℝ)) by simp]
    apply sum_le_sum
    intro u hu
    obtain ⟨⟨ha,hb⟩,hu',_⟩ := mem_cells.mp hu
    have hd := (mem_leaders.mp hb).2 u.1 (mem_leaders.mp ha).1 hu'
    have hb' := (mem_Ico.mp (hT hb)).2.trans_le hbm
    refine le_trans ?_ (local_span h hu'.le hb')
    apply log_le_log (by positivity)
    exact add_le_add le_rfl (Nat.cast_le.mpr (by omega))
  change (T.card : ℝ) * _ ≤ _
  linarith [mul_le_mul_of_nonneg_right hc hn]

theorem leader_before (hi : i ∈ S) (hC : 1 ≤ C) (hL : 0 < L)
    (hs : Spaced x S C L) :
    ∃ k ∈ leaders x S L, k ≤ i ∧ x i < x k + L := by
  let A := S.filter fun k => k ≤ i ∧ x i < x k + L
  have hi' : A.Nonempty := ⟨i,mem_filter.mpr ⟨hi,le_rfl,by omega⟩⟩
  let k := A.min' hi'
  obtain ⟨hk,hle,hx⟩ := mem_filter.mp (A.min'_mem hi')
  refine ⟨k,mem_leaders.mpr ⟨hk,?_⟩,hle,hx⟩
  intro j hj hjk
  by_contra! h
  have hjx : x i < x j + L := by
    rcases hs j hj i hi (hjk.le.trans hle) with h₀ | h₀
    · exact h₀
    have hstep : 2 * L ≤ (C+1)*L := Nat.mul_le_mul_right _ (by omega)
    change x i < x k + L at hx
    omega
  have hkj : k ≤ j := A.min'_le j (mem_filter.mpr ⟨hj,hjk.le.trans hle,hjx⟩)
  omega

theorem cell_short {p : ℕ × ℕ} (hx : MonotoneOn x (S : Set ℕ)) (hC : 1 ≤ C) (hL : 0 < L)
    (hs : Spaced x S C L) (hp : p ∈ cells (leaders x S L))
    (hi : i ∈ S) (hr : i ∈ Ico p.1 p.2) :
    x i < x p.1 + L := by
  obtain ⟨⟨hu,_⟩,_,hnext⟩ := mem_cells.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
  obtain ⟨k,hk,hki,hnear⟩ := leader_before hi hC hL hs
  have h₃ : k ≤ p.1 := le_of_not_gt fun h => (hnext k hk h).not_gt (hki.trans_lt h₂)
  exact hnear.trans_le (Nat.add_le_add_right
    (hx (mem_leaders.mp hk).1 (mem_leaders.mp hu).1 h₃) L)

theorem local_leaders {p : ℕ × ℕ} (hx : MonotoneOn x (S : Set ℕ)) (hl : l ≤ L) (hp : p ∈ cells (leaders x S L)) :
    leaders x (S ∩ Ico p.1 p.2) l ⊆ (leaders x S l) ∩ Ico p.1 p.2 := by
  intro i hi
  obtain ⟨hi,hr⟩ := mem_leaders.mp hi
  obtain ⟨hs,hI⟩ := mem_inter.mp hi
  obtain ⟨ha,hb⟩ := mem_Ico.mp hI
  have hu := mem_leaders.mp (mem_cells.mp hp).1.1
  refine mem_inter.mpr ⟨mem_leaders.mpr ⟨hs,?_⟩,hI⟩
  intro j hj hji
  rcases lt_or_ge j p.1 with h | h
  · have hlead := hu.2 j hj h
    have hmon := hx hu.1 hs ha
    omega
  exact hr j (mem_inter.mpr ⟨hj,mem_Ico.mpr ⟨h,hji.trans hb⟩⟩) hji

theorem cells_cover {U : ℕ} (hx : MonotoneOn x (S : Set ℕ)) (hC : 1 ≤ C)
    (hL : 0 < L) (hs : Spaced x S C L)
    (hsize : ∀ i ∈ S, (members x S L i).card ≤ U) :
    S.card ≤ (∑ p ∈ cells (leaders x S L), (p.2 - p.1)) + U := by
  let T := leaders x S L
  rcases S.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · simp [he]
  obtain ⟨k,hk,_⟩ := leader_before hi hC hL hs
  have hT : T.Nonempty := ⟨k,hk⟩
  let last := T.max' hT
  have hlast : last ∈ T := max'_mem _ _
  let F := fun p : ℕ × ℕ => Ico p.1 p.2
  have sub : S ⊆ (cells T).biUnion F ∪ members x S L last := by
    intro j hj
    obtain ⟨u,hu,huj,hnear⟩ := leader_before hj hC hL hs
    rcases (le_max' T u hu).eq_or_lt with eq | lt
    · change u = last at eq
      subst u
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,huj,hnear⟩))
    obtain ⟨v,hv⟩ := cell_exists hu hlast lt
    have hlt : j < v := by
      by_contra! h
      have hv' : v ∈ leaders x S L := (mem_cells.mp hv).1.2
      obtain ⟨hm,hle⟩ := mem_leaders.mp hv'
      have hstep := hle u (mem_leaders.mp hu).1 (mem_cells.mp hv).2.1
      have hh := hx hm hj h
      omega
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨(u,v),hv,mem_Ico.mpr ⟨huj,hlt⟩⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ?_ (hsize last (mem_leaders.mp hlast).1)))
  exact card_biUnion_le.trans (by simp [F,T])

theorem members_bound {D U : ℕ} (hx : MonotoneOn x (S : Set ℕ)) (hs : S ⊆ T)
    (hl : l ≤ D) (hi : i ∈ S) (bound : (ball x T i D).card ≤ U) :
    (members x S l i).card ≤ U := by
  refine (card_le_card ?_).trans bound
  intro j hj
  obtain ⟨hj,hle,h₁⟩ := mem_filter.mp hj
  have h₂ := hx hi hj hle
  exact mem_ball.mpr ⟨hs hj,by omega,by omega⟩

end Erdos1110.Island

end ConcentricGroups

section ConcentricScales

/-!
# A sparse scale supplied by the upper count

We can require a lower bound on the first length as well as an
arbitrarily small bound on the fraction of cluster leaders. The bounds
are selected before the finite list of observations.
-/

namespace Erdos1110.Island
open Finset Filter Real

variable {P : ℕ → ℕ → Prop} {C R L : ℕ} {ζ K α : ℝ}

structure Scale (P : ℕ → ℕ → Prop) (R L : ℕ) (ζ K α : ℝ) where
  j : ℕ
  U : ℕ
  h : ℕ
  pos : 0 < h
  enough : L ≤ U
  radius : R^(h+h) ≤ 2^j
  slow : log ((4*U:ℕ):ℝ) ≤ ζ * log 2 * h
  charge : K ≤ α * log ((R^h:ℕ):ℝ)
  good : P j U

theorem exists_scale (hP : GoodScales P) (hR : 2 ≤ R) (hz : 0 < ζ) (ha : 0 < α)
    (K : ℝ) (L M : ℕ) :
    ∃ t : Scale P R L ζ K α, M ≤ R ^ t.h := by
  obtain ⟨ε,he,large⟩ := spaced_parameters R (by omega) hz
  have hlog : 0 < log (R:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < R))
  obtain ⟨n,hn⟩ := exists_nat_gt (K / (α * log R))
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (large (M+n))
  obtain ⟨j,U,hj,hU,hu,hp⟩ := hP ε he (L+j₀)
  obtain ⟨h,hh,hpos,hD,hs⟩ := hj₀ j (by omega) U hU hu
  have hch : K ≤ α * log ((R^h:ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    have h₀ : K < (n:ℝ)*(α*log R) := (div_lt_iff₀ (by positivity)).mp hn
    have h₁ : (n:ℝ) ≤ h := by exact_mod_cast (by omega : n ≤ h)
    exact h₀.le.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (le_of_eq (by ring)))
  refine ⟨⟨j,U,h,hpos,by omega,hD,hs,hch,hp⟩,?_⟩
  change M ≤ R^h
  exact (by omega : M ≤ h).trans
    ((Nat.lt_two_pow_self (n:=h)).le.trans (Nat.pow_le_pow_left hR h))

variable {Ω Α : Type*} {W : Finset Ω} {c : Ω → ℕ → Α} {w : Ω → ℕ → ℝ}
  {x : ℕ → ℕ} {g : ℕ → ℝ} {m a b : ℕ} {δ : ℝ}

theorem Scale.choose (s : Scale P R L ζ K α)
    (hR : 3 * (C+1) + 1 ≤ R) (hz : 0 < ζ) (hk : 0 ≤ K) (hl : 0 < L)
    (hab : a ≤ b) (hb : b ≤ m) (hx : StrictMonoOn x (↑(range m) : Set ℕ))
    (hg : ∀ i < m, 0 ≤ g i) (hg' : ∀ i, i+1 < m → Packing.gapCost x i ≤ g i)
    (hcost : (∑ i ∈ Ico a b, g i) ≤ K * ((b-a:ℕ):ℝ))
    (hd : ∀ j U, P j U → DenseAt W c w x m j U δ (2*K/ζ)) :
    (∃ F, Cover F a b L (ζ/2) ∧ ∀ p ∈ F, Dense W c w p.1 p.2 δ) ∨
    ∃ l : ℕ, ∃ T : Finset ℕ, R^s.h ≤ l ∧ l ≤ 2^s.j ∧ T ⊆ Ico a b ∧
      ((b-a-T.card:ℕ):ℝ) ≤ 4*ζ*((b-a:ℕ):ℝ) ∧ Spaced x T C l ∧
      ∀ i ∈ T, (ball x (Ico a b) i (2^s.j)).card ≤ 4*s.U := by
  have hd' (r u : ℕ) (hr : a ≤ r) (hu : r ≤ u) (hub : u ≤ b)
      (hn : s.U ≤ u - r) (hs : x (u-1) - x r ≤ 2^s.j)
      (gc : (∑ i ∈ Ico r u, g i) ≤ 2*K/ζ*((u-r:ℕ):ℝ)) :
      Dense W c w r u δ := by
    apply hd s.j s.U s.good r u hu (hub.trans hb) hn hs
    refine le_trans ?_ gc
    calc
      _ ≤ ∑ i ∈ Ico r (u-1), g i := by
        refine sum_le_sum fun i hi => hg' i ?_
        have hh := (mem_Ico.mp hi).2
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨hi,hk'⟩ := mem_Ico.mp hi
          exact mem_Ico.mpr ⟨hi, by omega⟩
        · exact fun i hi _ => hg i ((mem_Ico.mp hi).2.trans_le (hub.trans hb))
  rcases dense_or_spaced hab hb hx hg hk hcost (hl.trans_le s.enough) s.enough
    hz hd' s.slow s.pos hR s.radius with hc | ⟨l,T,h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact Or.inl hc
  · exact Or.inr ⟨l,T,h₁,h₂.trans s.radius,h₃,h₄,h₅,h₆⟩

theorem Scale.count (s : Scale P R L ζ K α) {S : Finset ℕ} {l : ℕ}
    (hR : 2 ≤ R) (ha : 0 < α) (hl : R ^ s.h ≤ l)
    (hs : S ⊆ Ico a b) (hb : b ≤ m)
    (hg : ∀ i < m, 0 ≤ g i) (hg' : ∀ i, i+1 < m → Packing.gapCost x i ≤ g i)
    (hcost : (∑ i ∈ Ico a b, g i) ≤ K*((b-a:ℕ):ℝ)) :
    ((leaders x S l).card : ℝ) ≤ α * ((b-a:ℕ):ℝ) + 1 := by
  have hp : 0 < R^s.h := Nat.pow_pos (by omega)
  have hp' : (0:ℝ) < l := Nat.cast_pos.mpr (hp.trans_le hl)
  have ht : 0 < log (1 + (l:ℝ)) := log_pos (by linarith)
  have he : K ≤ α * log (1 + (l:ℝ)) :=
    s.charge.trans (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hp)
      ((Nat.cast_le.mpr hl).trans (le_add_of_nonneg_left zero_le_one))) ha.le)
  apply le_of_mul_le_mul_right _ ht
  refine le_trans (leaders_charge hs hb hg hg' l) ?_
  rw [add_mul,one_mul]
  exact add_le_add (hcost.trans ((mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))) le_rfl

end Erdos1110.Island

end ConcentricScales

section ConcentricFrames

/-!
# Cutting out a positive proportion of framed intervals

The two sparse scales are already chosen. We discard the last island,
small islands and those with a high concentration of exceptional ranks.
-/

namespace Erdos1110.Island

open Finset Real

variable {x : ℕ → ℕ} {a b m C l L i j : ℕ} {S T : Finset ℕ}

theorem cells_card_le (T : Finset ℕ) : (cells T).card ≤ T.card := by
  apply card_le_card_of_injOn (fun p => p.1)
  · exact fun _ hp => (mem_cells.mp hp).1.1
  intro p hp q hq he
  change p.1 = q.1 at he
  obtain ⟨⟨_,hr⟩,hlt,hn⟩ := mem_cells.mp hp
  obtain ⟨⟨_,hr'⟩,hlt',hn'⟩ := mem_cells.mp hq
  exact Prod.ext he (le_antisymm (hn _ hr' (he.trans_lt hlt')) (hn' _ hr (he.symm.trans_lt hlt)))

theorem cells_inter_le (hT : T ⊆ Ico a b) (P : Finset ℕ) :
    (∑ p ∈ cells T, ((P ∩ Ico p.1 p.2).card : ℝ)) ≤ (P.card : ℝ) := by
  let f := fun i => if i ∈ P then (1:ℝ) else 0
  have eq (A : Finset ℕ) : (∑ i ∈ A, f i) = ((P ∩ A).card : ℝ) := by
    simp [f,inter_comm]
  have hn : ∀ i ∈ Ico a b, 0 ≤ f i := fun i _ => by unfold f; split <;> norm_num
  have h := sum_cells_le (Subset.rfl : cells T ⊆ cells T) hT hn
  simp_rw [eq] at h
  exact h.trans (Nat.cast_le.mpr (card_le_card inter_subset_left))

theorem cells_excess (hT : T ⊆ Ico a b) (hS : S ⊆ Ico a b) :
    (∑ p ∈ cells T, ((p.2-p.1-(S ∩ Ico p.1 p.2).card : ℕ) : ℝ)) ≤
       ((b-a-S.card : ℕ) : ℝ) := by
  let P := Ico a b \ S
  have hc : P.card = b-a-S.card := by
    unfold P
    rw [card_sdiff_of_subset hS,Nat.card_Ico]
  rw [← hc]
  refine le_trans (le_of_eq ?_) (cells_inter_le hT P)
  apply sum_congr rfl
  intro p hp
  obtain ⟨⟨hm,hn⟩,_,_⟩ := mem_cells.mp hp
  have ha := (mem_Ico.mp (hT hm)).1
  have hb := (mem_Ico.mp (hT hn)).2
  have ee : P ∩ Ico p.1 p.2 = Ico p.1 p.2 \ (S ∩ Ico p.1 p.2) := by
    ext i
    by_cases hi : i ∈ S <;> simp [P,hi]
    omega
  rw [ee,card_sdiff_of_subset inter_subset_right,Nat.card_Ico]

def EligibleCell (S D : Finset ℕ) (M : ℕ) (η : ℝ) (p : ℕ × ℕ) : Prop :=
  M ≤ p.2 - p.1 ∧
  ((D ∩ Ico p.1 p.2).card : ℝ) ≤ η * ((p.2 - p.1 : ℕ) : ℝ) ∧
  ((p.2-p.1-(S ∩ Ico p.1 p.2).card : ℕ) : ℝ) ≤ η * ((p.2 - p.1 : ℕ) : ℝ)

open scoped Classical in
noncomputable def useful (S T D : Finset ℕ) (M : ℕ) (η : ℝ) : Finset (ℕ × ℕ) :=
  (cells T).filter (EligibleCell S D M η)

theorem charge_cells (hT : T ⊆ Ico a b) (hS : S ⊆ Ico a b)
    (D : Finset ℕ) (M : ℕ) {η : ℝ} (hη : 0 < η) :
    η * (∑ p ∈ cells T, ((p.2-p.1 : ℕ) : ℝ)) ≤
      η * (∑ p ∈ useful S T D M η, ((p.2-p.1 : ℕ) : ℝ)) +
      T.card * (η * M) + D.card + ((b-a-S.card : ℕ) : ℝ) := by
  classical
  have hct : ∑ _p ∈ cells T, η * M ≤ (T.card:ℝ) * (η * M) := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cells_card_le T)) (by positivity)
  refine le_trans ?_ (add_le_add (add_le_add
    (add_le_add le_rfl hct) (cells_inter_le hT D)) (cells_excess hT hS))
  rw [useful,sum_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  let n := p.2 - p.1
  let d := (D ∩ Ico p.1 p.2).card
  let e := p.2-p.1-(S ∩ Ico p.1 p.2).card
  have hm : 0 ≤ η * M := by positivity
  have hd : (0:ℝ) ≤ d := by positivity
  have he : (0:ℝ) ≤ e := by positivity
  split_ifs with hy
  · exact ((le_add_of_nonneg_right hm).trans (le_add_of_nonneg_right hd)).trans
      (le_add_of_nonneg_right he)
  · rw [mul_zero,zero_add]
    change η * (n : ℝ) ≤ η * M + d + e
    change ¬(M ≤ n ∧ (d:ℝ) ≤ η * n ∧ (e:ℝ) ≤ η * n) at hy
    by_cases hmn : M ≤ n
    · by_cases hdn : (d:ℝ) ≤ η * n
      · have hx := lt_of_not_ge (fun h => hy ⟨hmn,hdn,h⟩)
        linarith
      · linarith
    · have hx := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((lt_of_not_ge hmn).le : n ≤ M)) hη.le
      linarith

private theorem enough_length {n s A d f M T η ζ : ℝ}
    (hn : 0 ≤ n) (ht : 0 < η) (ht' : η ≤ 1) (hz : 100*ζ ≤ η) (hz' : 0 < ζ)
    (hs : n-s ≤ 8*ζ*n)
    (hd : d ≤ 2*ζ*n) (hT : T*M ≤ 2*ζ*n)
    (ha : s ≤ A + ζ*n)
    (hf : η * A ≤ η * f + T * (η * M) + d + (n-s)) :
    ζ/2 * n ≤ f := by
  have en : 0 ≤ ζ * n := mul_nonneg hz'.le hn
  have et : η * (ζ*n) ≤ ζ*n := mul_le_of_le_one_left en ht'
  have hn' := mul_le_mul_of_nonneg_right hz hn
  have hT' := mul_le_mul_of_nonneg_left hT ht.le
  have hA := mul_le_mul_of_nonneg_left ha ht.le
  have hs' := mul_le_mul_of_nonneg_left hs ht.le
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem frame_cover {M : ℕ} {η ζ : ℝ}
    (hS : S ⊆ Ico a b) (hbm : b ≤ m) (hx : StrictMonoOn x (↑(range m) : Set ℕ))
    (hη : 0 < η) (hη' : η ≤ 1) (hz : 100 * ζ ≤ η) (hz' : 0 < ζ)
    (hC : 2 ≤ C) (hl : 0 < l) (hscale : (C+1) * l ≤ L)
    (sep : Spaced x S C l) (out : Spaced x S C L)
    (loss : ((b-a-S.card : ℕ) : ℝ) ≤ 8*ζ*((b-a:ℕ):ℝ))
    (inner : ((leaders x S l).card : ℝ) ≤ 2*ζ*((b-a:ℕ):ℝ))
    (outer : ((leaders x S L).card : ℝ)*M ≤ 2*ζ*((b-a:ℕ):ℝ))
    (small : ∀ i ∈ S, ((members x S l i).card : ℝ) ≤ η * M)
    (last : ∃ U : ℕ, (U : ℝ) ≤ ζ*((b-a:ℕ):ℝ) ∧ ∀ i ∈ S, (members x S L i).card ≤ U) :
    ∃ F, Cover F a b M (ζ/2) ∧
      ∀ p ∈ F, ∃ V, Frame x m p.1 p.2 C l L η V := by
  classical
  let T := leaders x S L
  let D := leaders x S l
  let F := useful S T D M η
  have ll : l ≤ L := (Nat.le_mul_of_pos_left l (Nat.succ_pos C)).trans hscale
  have hL := hl.trans_le ll
  have hT : T ⊆ Ico a b := (leaders_subset ..).trans hS
  have hmono : MonotoneOn x (S : Set ℕ) := by
    intro i hi j hj hij
    exact hx.monotoneOn (mem_range.mpr ((mem_Ico.mp (hS hi)).2.trans_le hbm))
      (mem_range.mpr ((mem_Ico.mp (hS hj)).2.trans_le hbm)) hij
  have hf : ∀ p ∈ F, p ∈ cells T ∧ EligibleCell S D M η p :=
    fun _ hp => mem_filter.mp hp
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨⟨ha,hb⟩,_,_⟩ := mem_cells.mp (hf p hp).1
    exact ⟨(mem_Ico.mp (hT ha)).1,(mem_Ico.mp (hT hb)).2.le⟩
  · exact fun p hp => (hf p hp).2.1
  · exact fun _ h _ h' hne => cells_disjoint T (hf _ h).1 (hf _ h').1 hne
  · obtain ⟨U,hU,hsize⟩ := last
    have hcast : S.card ≤ b - a := by simpa using card_le_card hS
    have hc := charge_cells hT hS D M hη
    rw [Nat.cast_sub hcast] at loss hc
    refine enough_length (Nat.cast_nonneg _) hη hη' hz hz' loss inner outer ?_ hc
    have hcov : (S.card : ℝ) ≤ (∑ p ∈ cells T, ((p.2-p.1:ℕ):ℝ)) + U := by
      exact_mod_cast cells_cover hmono (by omega : 1 ≤ C) hL out hsize
    exact hcov.trans (add_le_add le_rfl hU)
  · intro p hp
    obtain ⟨hm,hsize,hfew,hex⟩ := hf p hp
    obtain ⟨⟨ha,hb⟩,hlt,_⟩ := mem_cells.mp hm
    have ha' : p.1 ∈ S := (mem_leaders.mp ha).1
    have hb' : p.2 ∈ S := (mem_leaders.mp hb).1
    let V := S ∩ Ico p.1 p.2
    have hV : V ⊆ S := inter_subset_left
    refine ⟨V, (mem_Ico.mp (hT hb)).2.trans_le hbm,hl,hscale,inter_subset_right,
      mem_inter.mpr ⟨ha',mem_Ico.mpr ⟨le_rfl,hlt⟩⟩,
      ?_,?_,sep.mono hV,?_,?_,hex⟩
    · intro i hi
      exact cell_short hmono (by omega : 1 ≤ C) hL out hm
        (hV hi) (mem_inter.mp hi).2
    · exact (out _ ha' _ hb' hlt.le).resolve_left
        (not_lt.mpr ((mem_leaders.mp hb).2 _ ha' hlt))
    · intro i hi
      have hsub : members x V l i ⊆ members x S l i := filter_subset_filter _ hV
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((small i (hV hi)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) hη.le))
    · exact (Nat.cast_le.mpr (card_le_card (local_leaders hmono ll hm))).trans hfew

end Erdos1110.Island

end ConcentricFrames

section Concentric

/-!
# Uniform choices for the two-scale pressure bound

The fraction covered and the cost tolerance in the upper count are chosen
before its sequence of good indices. All subsequent choices are finite.
-/

namespace Erdos1110.Island
open Finset Real

private theorem frame_weaken {x : ℕ → ℕ} {m a b C l L : ℕ} {η η' : ℝ} {S : Finset ℕ}
    (hf : Frame x m a b C l L η S) (he : η ≤ η') : Frame x m a b C l L η' S := by
  have h := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (b-a))
  exact ⟨hf.end_lt,hf.pos,hf.scale,hf.inside,hf.first,hf.short,hf.tail,hf.gap,
    fun i hi => (hf.small i hi).trans h,hf.few.trans h,hf.exceptions.trans h⟩

private theorem intersect_loss {a b : ℕ} {A B : Finset ℕ} {v : ℝ}
    (ha : A ⊆ Ico a b) (hb : B ⊆ Ico a b)
    (h₁ : ((b-a-A.card:ℕ):ℝ) ≤ 4*v*((b-a:ℕ):ℝ))
    (h₂ : ((b-a-B.card:ℕ):ℝ) ≤ 4*v*((b-a:ℕ):ℝ)) :
    ((b-a-(A ∩ B).card:ℕ):ℝ) ≤ 8*v*((b-a:ℕ):ℝ) := by
  have hu : (A ∪ B).card ≤ b - a := by simpa using card_le_card (union_subset ha hb)
  have h := card_union_add_card_inter A B
  have hc : ((b-a-(A ∩ B).card:ℕ):ℝ) ≤ ((b-a-A.card:ℕ):ℝ) + ((b-a-B.card:ℕ):ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  linarith

variable {P : ℕ → ℕ → Prop} {C R L M : ℕ} {η δ ζ K : ℝ}

/-- Given the chosen scales, determine the covering property on every
sufficiently large rank interval of bounded average log gap. -/
private theorem two_scales
    (hC : 2 ≤ C) (hR : 3*(C+1)+1 ≤ R) (hl : 0 < L) (hk : 0 < K)
    (hz : 0 < ζ) (hη : 100*ζ ≤ η) (hη' : η ≤ 1)
    (s : Scale P R L ζ K ζ) (hM : L ≤ M) (hmass : ((4*s.U:ℕ):ℝ) ≤ η * M)
    (t : Scale P R L ζ K (ζ/M)) (hwide : (C+1) * 2^s.j ≤ R^t.h) :
    ∃ N : ℕ, ∀ {Ω Α : Type*} (W : Finset Ω) (c : Ω → ℕ → Α)
    (w : Ω → ℕ → ℝ) (x : ℕ → ℕ) (m : ℕ) (g : ℕ → ℝ),
    StrictMonoOn x (↑(range m) : Set ℕ) →
    (∀ i < m, 0 ≤ g i) →
    (∀ i, i+1 < m → Packing.gapCost x i ≤ g i) →
    Framed W c x m C η δ →
    (∀ j U, P j U → DenseAt W c w x m j U δ (2*K/ζ)) →
    Decomposes W c w m g δ K (ζ/2) L N := by
  have hR' : 2 ≤ R := by omega
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr (hl.trans_le hM)
  have hp : 0 < η := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((M + ((4*t.U:ℕ):ℝ) + 1)/ζ)
  refine ⟨N,?_⟩
  intro Ω Α W c w x m g hx hg hg' hs hd a b hab hb hn hc
  have he : M + ((4*t.U:ℕ):ℝ) + 1 ≤ ζ*((b-a:ℕ):ℝ) := by
    rw [mul_comm ζ]
    exact (div_le_iff₀ hz).mp (hN.le.trans (Nat.cast_le.mpr hn))
  rcases s.choose hR hz hk.le hl hab hb hx hg hg' hc hd with
    ⟨F,hcov,hf⟩ | ⟨l,A,hl₁,hl₂,ha,h₁,hsep,hu⟩
  · exact ⟨F,hcov,fun p h => Or.inl (hf p h)⟩
  rcases t.choose hR hz hk.le hl hab hb hx hg hg' hc hd with
    ⟨F,hcov,hf⟩ | ⟨l',B,hl₃,hl₄,hb',h₂,hout,hv⟩
  · exact ⟨F,hcov,fun p h => Or.inl (hf p h)⟩
  let S := A ∩ B
  have sa : S ⊆ A := inter_subset_left
  have sb : S ⊆ B := inter_subset_right
  have hS : S ⊆ Ico a b := sa.trans ha
  have hmono : MonotoneOn x (S : Set ℕ) := by
    intro i hi j hj hij
    exact hx.monotoneOn (mem_range.mpr ((mem_Ico.mp (hS hi)).2.trans_le hb))
      (mem_range.mpr ((mem_Ico.mp (hS hj)).2.trans_le hb)) hij
  have hl' : 0 < l := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < R)) hl₁
  have scale : (C+1)*l ≤ l' := (Nat.mul_le_mul_left _ hl₂).trans (hwide.trans hl₃)
  have hsmall := Nat.cast_nonneg (α:=ℝ) (4*t.U)
  have inner : ((leaders x S l).card : ℝ) ≤ 2*ζ*((b-a:ℕ):ℝ) := by
    have h := s.count hR' hz hl₁ hS hb hg hg' hc
    linarith
  have outer : ((leaders x S l').card : ℝ) * M ≤ 2*ζ*((b-a:ℕ):ℝ) := by
    calc
      _ ≤ (ζ/M*((b-a:ℕ):ℝ)+1) * M := mul_le_mul_of_nonneg_right
        (t.count hR' (by positivity) hl₃ hS hb hg hg' hc) hM'.le
      _ = ζ*((b-a:ℕ):ℝ) + M := by field_simp
      _ ≤ _ := by linarith
  have small : ∀ i ∈ S, ((members x S l i).card : ℝ) ≤ η * M := by
    intro i hi
    exact (Nat.cast_le.mpr (members_bound hmono hS hl₂ hi (hu _ (sa hi)))).trans hmass
  have last : ∀ i ∈ S, (members x S l' i).card ≤ 4*t.U :=
    fun i hi => members_bound hmono hS hl₄ hi (hv _ (sb hi))
  obtain ⟨F,hcov,hframe⟩ := frame_cover hS hb hx hp hη' hη hz hC hl' scale
    (hsep.mono sa) (hout.mono sb) (intersect_loss ha hb' h₁ h₂)
    inner outer small ⟨4*t.U, by linarith, last⟩
  refine ⟨F,⟨hcov.inside,fun p h => hM.trans (hcov.length _ h),hcov.disjoint,hcov.total⟩,?_⟩
  intro p h
  obtain ⟨V,hV⟩ := hframe p h
  exact Or.inr (hs _ _ _ _ _ hV)

theorem plans {C : ℕ} {η δ K : ℝ} (hc : 2 ≤ C) (he : 0 < η) (hk : 0 < K) :
    ∃ ρ K' : ℝ, 0 < ρ ∧ 0 < K' ∧ ∀ P : ℕ → ℕ → Prop, GoodScales P →
      Plans P C η δ K ρ K' := by
  let η' := min η 1
  let z := η'/100
  have hp : 0 < η' := lt_min he one_pos
  have hz : 0 < z := by unfold z; positivity
  have he' : 100*z ≤ η' := by unfold z; linarith
  let R := 3*(C+1)+1
  have hR : 2 ≤ R := by unfold R; omega
  refine ⟨z/2,2*K/z,by positivity,by positivity,?_⟩
  intro P hP L hL
  obtain ⟨s,_⟩ := exists_scale hP hR hz hz K L 0
  obtain ⟨M,hM⟩ := exists_nat_gt (max (L:ℝ) (((4*s.U:ℕ):ℝ)/η'))
  have hLM : L ≤ M := Nat.cast_le.mp ((le_max_left _ _).trans hM.le)
  have hmp : 0 < M := hL.trans_le hLM
  have hmass : ((4*s.U:ℕ):ℝ) ≤ η' * M := by
    rw [mul_comm η']
    exact (div_le_iff₀ hp).mp ((le_max_right _ _).trans hM.le)
  obtain ⟨t,hw⟩ := exists_scale hP hR hz (show 0 < z / M by positivity)
    K L ((C+1)*2^s.j)
  obtain ⟨N,run⟩ := two_scales (δ:=δ) hc le_rfl hL hk hz he' (min_le_right _ _)
    s hLM hmass t hw
  refine ⟨N,?_⟩
  intro Ω Α W c w x m g hx hg hg' hs hd
  exact run W c w x m g hx hg hg' (fun _ _ _ _ _ hf =>
    hs _ _ _ _ _ (frame_weaken hf (min_le_left _ _))) hd

end Erdos1110.Island

end Concentric
