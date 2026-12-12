module

public import Erdos1110.Fourier
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section LocalScale

/-! Explicit finite scale arithmetic for the local collision bound. -/
open Real
noncomputable section
namespace Erdos1110.Local

variable {q : ℕ} {γ c : ℝ}

theorem rounding_cost {k : ℝ} (hk : 0 ≤ k) (hγ : γ ≤ 1)
    (hc : 0 < c) (hq : 0 < q) (hgrid : c * exp (4*k) ≤ q) :
    exp (2*k) / q ≤ exp (-γ*k)/c := by
  rw [div_le_div_iff₀ (by positivity) hc]
  calc
    _ ≤ exp ((4-γ)*k) * c := by
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hc.le
      nlinarith
    _ = exp (-γ*k)*(c*exp (4*k)) := by
      rw [mul_left_comm, ← exp_add, mul_comm c]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hgrid (exp_pos _).le

/-- Choose one smoothing parameter once the target entropy loss is known.
Both the depth and the rotation denominator can now stay fixed. -/
theorem fixed_depth {δ C ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k : ℝ, 1 ≤ k ∧ ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      exp (k + C * H * exp (-δ*k)) ≤ exp (ε*H) := by
  let k := max 1 (2*C/(δ*ε))
  have hk : 1 ≤ k := le_max_left _ _
  have hcost : 2*C ≤ ε*exp (δ*k) := by
    have hle : 2*C/(δ*ε) ≤ k := le_max_right _ _
    have he : δ*k ≤ exp (δ*k) := by linarith [add_one_le_exp (δ*k)]
    linarith [(div_le_iff₀ (by positivity : 0 < δ*ε)).mp hle,
      mul_le_mul_of_nonneg_left he hε.le]
  have hs : 2*C*exp (-δ*k) ≤ ε := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr hcost
  obtain ⟨N,hN⟩ := exists_nat_gt (2*k/ε)
  refine ⟨k,hk,N,fun H hH => exp_le_exp.mpr ?_⟩
  have ht := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hH))
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) H)]

end Erdos1110.Local

end
end LocalScale

section LocalKernel

/-! Integer changes of scale for triangular kernels. All sums are finite. -/
open Finset
noncomputable section

namespace Erdos1110.Local

def triangle (h x : ℝ) := max (h - |x|) 0 / h ^ 2

def increment (h : ℝ) (P : ℕ) (x : ℝ) := triangle h x - triangle (P * h) x

theorem triangle_nonneg (h x : ℝ) : 0 ≤ triangle h x :=
  div_nonneg (le_max_right _ _) (sq_nonneg _)

theorem triangle_neg (h x : ℝ) : triangle h (-x) = triangle h x := by
  simp [triangle]

theorem triangle_zero {h x : ℝ} (hx : h ≤ |x|) : triangle h x = 0 := by
  simp [triangle, max_eq_right (sub_nonpos.mpr hx)]

theorem triangle_rescale {B : ℝ} (h x : ℝ) (hB : 0 < B) :
    triangle (B * h) (B * x) = triangle h x / B := by
  unfold triangle
  rw [abs_mul, abs_of_pos hB, ← mul_sub, show max (B * (h - |x|)) 0 = B * max (h - |x|) 0 by
    rw [mul_max_of_nonneg _ _ hB.le,mul_zero]]
  rw [mul_pow]
  by_cases hz : h = 0
  · simp [hz]
  field_simp

private theorem pp_tent {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    max (h - |x|) 0 =
      (max (x+h) 0 - max x 0) - (max x 0 - max (x-h) 0) := by
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_right (by linarith : x - h ≤ 0)]
    ring_nf
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_left (by linarith : 0 ≤ x+h)]
    rcases le_total x h with hx'|hx'
    · rw [max_eq_right (by linarith : x-h ≤ 0), max_eq_left (by linarith : 0 ≤ h-x)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ x-h), max_eq_right (by linarith : h-x ≤ 0)]
      ring

/-- Exact subdivision of a tent into the pair differences of a regular grid. -/
theorem triangle_subdivide {h : ℝ} (hh : 0 < h) (P : ℕ) (x : ℝ) :
    (∑ a ∈ range P, ∑ b ∈ range P, triangle h (x + ((a:ℝ)-b)*h)) =
    (P:ℝ)^2 * triangle (P*h) x := by
  by_cases hP : P = 0
  · simp [hP]
  let f (a b : ℕ) := max (x + ((a:ℝ)-b)*h) 0
  have h₁ (a b : ℕ) :
      max (h - |x + ((a:ℝ)-b)*h|) 0 =
        (f (a+1) b - f a b) - (f (a+1) (b+1) - f a (b+1)) := by
    rw [pp_tent hh.le]
    unfold f
    push_cast
    ring_nf
  have h₂ : (∑ a ∈ range P, ∑ b ∈ range P, max (h - |x + ((a:ℝ)-b)*h|) 0) =
      max ((P:ℝ)*h - |x|) 0 := by
    calc
      _ = ∑ a ∈ range P, ((f (a+1) 0 - f a 0) - (f (a+1) P - f a P)) := by
        refine sum_congr rfl fun a _ => ?_
        simp only [h₁]
        exact sum_range_sub' (fun b => f (a+1) b - f a b) P
      _ = (f P 0 - f 0 0) - (f P P - f 0 P) := by
        rw [sum_sub_distrib, sum_range_sub (fun a => f a 0), sum_range_sub (fun a => f a P)]
      _ = _ := by
        rw [pp_tent (mul_nonneg (Nat.cast_nonneg P) hh.le)]
        simp [f, sub_eq_add_neg]
  unfold triangle
  simp only [← Finset.sum_div]
  rw [h₂, mul_pow]
  field_simp

theorem increment_expand {h : ℝ} (hh : 0 < h) (P : ℕ) (x : ℝ) :
    (P:ℝ)^2 * increment h P x =
      ∑ a ∈ range P, ∑ b ∈ range P, (triangle h x - triangle h (x + ((a:ℝ)-b)*h)) := by
  unfold increment
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, triangle_subdivide hh P x]
  ring

private theorem exact_lengths (s : Finset ℝ) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧
      ∀ a ∈ s, ∀ b ∈ s, (∑ t ∈ s, if a ≤ t ∧ t < b then w t else 0) =
        max (b-a) 0 := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨w, hw, hlen⟩ := ih
    by_cases hs : s.Nonempty
    · let m := s.min' hs
      have hm : m ∈ s := s.min'_mem hs
      have xm := hx _ hm
      have hnot : x ∉ s := fun h => lt_irrefl x (hx x h)
      let v (t : ℝ) := if t = x then m-x else w t
      have veq (t : ℝ) (ht : t ∈ s) : v t = w t := ite_eq_right (hx _ ht).ne'
      refine ⟨v, ?_, ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · simpa [v] using sub_nonneg.mpr xm.le
        rw [veq t ht]
        exact hw t ht
      intro a ha b hb
      rw [sum_insert hnot]
      have hv : (∑ t ∈ s, if a ≤ t ∧ t < b then v t else 0) =
          ∑ t ∈ s, if a ≤ t ∧ t < b then w t else 0 :=
        sum_congr rfl fun t ht => by rw [veq t ht]
      rw [hv]
      rcases mem_insert.mp hb with hbx|hbs
      · subst b
        have hxa : x ≤ a := by
          rcases mem_insert.mp ha with rfl|ha
          · exact le_rfl
          exact (hx _ ha).le
        have he : (∑ t ∈ s, if a ≤ t ∧ t < x then w t else 0) = 0 := by
          refine sum_eq_zero fun t ht => ite_eq_right ?_
          exact fun h => (hx t ht).not_ge h.2.le
        rw [he]
        simp [max_eq_right (sub_nonpos.mpr hxa)]
      rcases mem_insert.mp ha with hax|has'
      · subst a
        have hmb : m ≤ b := s.min'_le _ hbs
        have hsub : (∑ t ∈ s, if x ≤ t ∧ t < b then w t else 0) =
            ∑ t ∈ s, if m ≤ t ∧ t < b then w t else 0 :=
          sum_congr rfl fun t ht => by
            simp only [(hx _ ht).le, show m ≤ t from s.min'_le _ ht]
        rw [hsub, hlen m hm b hbs, max_eq_left (sub_nonneg.mpr hmb),
          max_eq_left (sub_nonneg.mpr (hx _ hbs).le)]
        simp [v, hx _ hbs]
      rw [hlen _ has' _ hbs, ite_eq_right (fun h => (hx _ has').not_ge h.1), zero_add]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp

/-- All interval overlaps in a finite family are a Gram matrix with positive weights. -/
private theorem gram (s : Finset ℝ) (h : ℝ) :
    ∃ (t : Finset ℝ) (w : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      (∀ z ∈ t, 0 ≤ w z) ∧ ∀ a ∈ s, ∀ b ∈ s,
        triangle h (a-b) = ∑ z ∈ t, w z * (u a z * u b z) := by
  let t := s ∪ s.image (fun x => x+h)
  obtain ⟨w,hw,hlen⟩ := exact_lengths t
  let u (a z : ℝ) := if a ≤ z ∧ z < a + h then (1:ℝ)/h else 0
  have le_case (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s) (hle : a ≤ b) :
      triangle h (a-b) = ∑ z ∈ t, w z * (u a z * u b z) := by
    have hb' : b ∈ t := mem_union_left _ hb
    have ha' : a + h ∈ t := mem_union_right _ (mem_image_of_mem _ ha)
    rw [triangle, abs_of_nonpos (sub_nonpos.mpr hle), show h - -(a-b) = a+h-b by ring,
      ← hlen b hb' _ ha', Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : b ≤ z ∧ z < a+h
    · have hza : a ≤ z ∧ z < a+h := ⟨hle.trans hz.1, hz.2⟩
      have hzb : b ≤ z ∧ z < b+h := ⟨hz.1, hz.2.trans_le (add_le_add_left hle _)⟩
      simp only [ite_eq_left hz,u,ite_eq_left hza,ite_eq_left hzb]
      rw [div_mul_div_comm, one_mul, ← sq, ← mul_div_assoc, mul_one]
    rw [ite_eq_right hz, zero_div]
    unfold u
    by_cases hv : a ≤ z ∧ z < a+h
    · have hzb : ¬ (b ≤ z ∧ z < b+h) := fun h' => hz ⟨h'.1,hv.2⟩
      simp [hzb]
    simp [hv]
  refine ⟨t,w,u,hw,?_⟩
  intro a ha b hb
  rcases le_total a b with hle | hle
  · exact le_case a b ha hb hle
  rw [← neg_sub, triangle_neg, le_case b a hb ha hle]
  exact sum_congr rfl fun z _ => by rw [mul_comm (u b z)]

variable {ι κ : Type*}

def form (K : ℝ → ℝ) (s : Finset ι) (x f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, f i * f j * K (x i - x j)

private theorem form_gram (K : ℝ → ℝ) (s : Finset ι) (x f : ι → ℝ)
    (t : Finset ℝ) (w : ℝ → ℝ) (u v : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ∀ j ∈ s, K (x i - x j) = ∑ z ∈ t, w z * (u i z * v j z)) :
    form K s x f = ∑ z ∈ t, w z * ((∑ i ∈ s, f i * u i z) * ∑ i ∈ s, f i * v i z) := by
  unfold form
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s:=t)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s:=t)]
  refine sum_congr rfl fun j hj => ?_
  rw [hg i hi j hj, mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem triangle_psd (s : Finset ι) (x f : ι → ℝ) (h : ℝ) :
    0 ≤ form (triangle h) s x f := by
  obtain ⟨t,w,u,hw,hg⟩ := gram (s.image x) h
  rw [form_gram (triangle h) s x f t w (fun i => u (x i)) (fun i => u (x i))
    (fun i hi j hj => hg _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj))]
  exact sum_nonneg fun z hz => mul_nonneg (hw z hz) (mul_self_nonneg _)

theorem shifted_triangle_le (s : Finset ι) (x f : ι → ℝ) (h d : ℝ) :
    form (fun v => triangle h (v+d)) s x f ≤ form (triangle h) s x f := by
  obtain ⟨t,w,u,hw,hg⟩ := gram ((s.image x) ∪ s.image (fun i => x i+d)) h
  let a (i : ι) := u (x i)
  let b (i : ι) := u (x i+d)
  have ha (i : ι) (hi : i ∈ s) := mem_union_left (s.image (fun i => x i+d)) (mem_image_of_mem x hi)
  have hb (i : ι) (hi : i ∈ s) := mem_union_right (s.image x) (mem_image_of_mem (fun i => x i+d) hi)
  have f₁ := form_gram (triangle h) s x f t w a a
    (fun i hi j hj => hg _ (ha i hi) _ (ha j hj))
  have f₂ := form_gram (triangle h) s x f t w b b
    (fun i hi j hj => by simpa [b] using hg _ (hb i hi) _ (hb j hj))
  have f₃ := form_gram (fun v => triangle h (v+d)) s x f t w b a
    (fun i hi j hj => by simpa only [b,a,sub_add_eq_add_sub] using hg _ (hb i hi) _ (ha j hj))
  have est : 2 * form (fun v => triangle h (v+d)) s x f ≤
      form (triangle h) s x f + form (triangle h) s x f := by
    conv_rhs => lhs; rw [f₁]
    conv_rhs => rhs; rw [f₂]
    rw [f₃, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    rw [mul_left_comm, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw z hz)
    nlinarith [sq_nonneg ((∑ i ∈ s, f i * a i z) - ∑ i ∈ s, f i * b i z)]
  linarith

/-- Summing the integer subdivision identity against signed masses proves
the ordering of the two discrete collision energies. -/
theorem triangle_integer_le (s : Finset ι) (x f : ι → ℝ) {h : ℝ} (hh : 0 < h)
    {P : ℕ} (hP : 0 < P) :
    form (triangle (P*h)) s x f ≤ form (triangle h) s x f := by
  apply le_of_mul_le_mul_left _ (show 0 < (P:ℝ)^2 by positivity)
  calc
    _ = ∑ a ∈ range P, ∑ b ∈ range P,
          form (fun v => triangle h (v + ((a:ℝ)-b)*h)) s x f := by
      unfold form
      rw [show (∑ a ∈ range P, ∑ b ∈ range P, ∑ i ∈ s, ∑ j ∈ s,
            f i * f j * triangle h (x i - x j + ((a:ℝ)-b)*h)) =
          ∑ r ∈ range P ×ˢ range P, ∑ d ∈ s ×ˢ s,
            f d.1 * f d.2 * triangle h (x d.1 - x d.2 + ((r.1:ℝ)-r.2)*h)
            by simp only [sum_product]]
      rw [sum_comm (s:=range P ×ˢ range P)]
      simp only [sum_product]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [← mul_sum, triangle_subdivide hh P]
      ring
    _ ≤ ∑ _a ∈ range P, ∑ _b ∈ range P, form (triangle h) s x f :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => shifted_triangle_le s x f h _
    _ = _ := by simp [sq,mul_assoc]

theorem increment_psd (s : Finset ι) (x f : ι → ℝ) {h : ℝ} (hh : 0 < h)
    {P : ℕ} (hP : 0 < P) : 0 ≤ form (increment h P) s x f := by
  have he : form (increment h P) s x f =
      form (triangle h) s x f - form (triangle (P*h)) s x f := by
    simp only [form, increment, mul_sub, sum_sub_distrib]
  rw [he]
  exact sub_nonneg.mpr (triangle_integer_le s x f hh hP)

def cross (K : ℝ → ℝ) (s : Finset ι) (x f : ι → ℝ)
    (t : Finset κ) (y g : κ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, f i * g j * K (x i - y j)

theorem cross_comm (K : ℝ → ℝ) (hk : ∀ z, K (-z) = K z)
    (s : Finset ι) (x f : ι → ℝ) (t : Finset κ) (y g : κ → ℝ) :
    cross K s x f t y g = cross K t y g s x f := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm (f i), ← neg_sub, hk]

theorem increment_cross_le (s : Finset ι) (x f : ι → ℝ)
    (t : Finset κ) (y g : κ → ℝ) {h : ℝ} (hh : 0 < h) {P : ℕ} (hP : 0 < P) :
    2 * cross (increment h P) s x f t y g ≤
      form (increment h P) s x f + form (increment h P) t y g := by
  let K := increment h P
  have hk : ∀ z, K (-z) = K z := by
    intro z
    simp only [K,increment,triangle_neg]
  let a : ι ⊕ κ → ℝ := Sum.elim x y
  let b : ι ⊕ κ → ℝ := Sum.elim f (fun i => -g i)
  have hsum : form K (s.disjSum t) a b =
      (form K s x f + -cross K s x f t y g) +
      (-cross K t y g s x f + form K t y g) := by
    simp only [form,cross,a,b,sum_disjSum,Sum.elim_inl,Sum.elim_inr,
      neg_mul,mul_neg,sum_add_distrib,sum_neg_distrib]
    ring
  have hp : 0 ≤ form K (s.disjSum t) a b := increment_psd _ _ _ hh hP
  rw [hsum, cross_comm K hk t y g s x f] at hp
  change 2 * cross K s x f t y g ≤ form K s x f + form K t y g
  linarith

end Erdos1110.Local

end
end LocalKernel

section LocalSlopes

/-! Cancellation on a finite grid of slopes. Only shifts by integer numbers
of grid steps and the two short endpoint intervals remain. -/

noncomputable section
open Finset
namespace Erdos1110.Local

theorem triangle_cap {h : ℝ} (hh : 0 < h) (x : ℝ) : triangle h x ≤ 1/h := by
  unfold triangle
  rw [div_le_div_iff₀ (by positivity) hh, one_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (abs_nonneg _)) hh.le) hh.le

theorem triangle_lip (h x y : ℝ) : |triangle h x - triangle h y| ≤ |x-y|/h^2 := by
  rw [triangle, triangle, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg h)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (h-|x|)-(h-|y|)=|y|-|x| by ring, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub _ _

private theorem discrete_shift (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (J t : ℕ) :
    (∑ j ∈ range J, (f j - f (t+j))) ≤ ∑ j ∈ range t, f j := by
  rw [sum_sub_distrib, sub_le_iff_le_add, ← sum_range_add]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left J t))
    fun j _ _ => hf j

private theorem discrete_edge {r h δ : ℝ} {t : ℕ} (x : ℝ)
    (hh : 0 < h) (hr : h ≤ r) (ht : (t:ℝ)*|δ| ≤ r) :
    |δ| * (∑ j ∈ range t, triangle h (x+(j:ℝ)*δ)) ≤
      if |x| ≤ 2*r then r/h else 0 := by
  by_cases hx : |x| ≤ 2*r
  · rw [ite_eq_left hx]
    calc
      _ ≤ |δ| * (∑ _j ∈ range t, (1:ℝ)/h) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => triangle_cap hh _) (abs_nonneg _)
      _ = ((t:ℝ)*|δ|)/h := by rw [sum_const,card_range,nsmul_eq_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right ht hh.le
  rw [ite_eq_right hx]
  have hz : ∑ j ∈ range t, triangle h (x+(j:ℝ)*δ) = 0 := by
    refine sum_eq_zero fun j hj => triangle_zero ?_
    have hb : |(j:ℝ)*δ| ≤ r := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le)
        (abs_nonneg _)).trans ht
    have ha := abs_add_le (x+(j:ℝ)*δ) (-((j:ℝ)*δ))
    rw [add_neg_cancel_right,abs_neg] at ha
    linarith
  rw [hz,mul_zero]

private theorem slope_forward {r h δ q : ℝ} (x : ℝ) (J : ℕ)
    (hh : 0 < h) (hr : h ≤ r) (hq : 0 ≤ q) (hd : |q*δ| ≤ r) :
    |δ| * (∑ j ∈ range (J+1), (triangle h (x+(j:ℝ)*δ) - triangle h (x+j*δ+q*δ))) ≤
      (if |x| ≤ 2*r then r/h else 0) + |δ| * ((J+1:ℝ)*(|δ|/h^2)) := by
  let t : ℕ := ⌊q⌋₊
  have ht : (t:ℝ) ≤ q := Nat.floor_le hq
  have ht' : q < (t:ℝ) + 1 := Nat.lt_floor_add_one q
  have htr : (t:ℝ)*|δ| ≤ r := by
    rw [abs_mul,abs_of_nonneg hq] at hd
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans hd
  let f (j : ℕ) := triangle h (x+(j:ℝ)*δ)
  have hpoint (j : ℕ) : triangle h (x+(j:ℝ)*δ) - triangle h (x+j*δ+q*δ) ≤
      f j - f (t+j) + |δ|/h^2 := by
    have ha : |x+((t+j:ℕ):ℝ)*δ - (x+j*δ+q*δ)| ≤ |δ| := by
      rw [Nat.cast_add,show x+((t:ℝ)+j)*δ - (x+j*δ+q*δ)=(t-q)*δ by ring,
        abs_mul,abs_of_nonpos (sub_nonpos.mpr ht)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have hb := (le_abs_self _).trans ((triangle_lip h _ _).trans
      (div_le_div_of_nonneg_right ha (sq_nonneg _)))
    unfold f
    linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hpoint j)) (abs_nonneg _)).trans ?_
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_add]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left (discrete_shift f (fun _ => triangle_nonneg _ _) (J+1) t)
    (abs_nonneg _)).trans (discrete_edge x hh hr htr)

/-- A single real shift, in either direction. Rounding towards zero gives
the same boundary width even if there are fewer points than the shift. -/
theorem slope_shift {r h δ d : ℝ} (x : ℝ) (J : ℕ)
    (hh : 0 < h) (hr : h ≤ r) (hd : |d| ≤ r) :
    |δ| * (∑ j ∈ range (J+1), (triangle h (x+(j:ℝ)*δ) - triangle h (x+j*δ+d))) ≤
      (if |x| ≤ 2*r ∨ |x+J*δ| ≤ 2*r then r/h else 0) + |δ| * ((J+1:ℝ)*(|δ|/h^2)) := by
  have h0 : 0 ≤ r/h := div_nonneg (hh.le.trans hr) hh.le
  by_cases hz : δ = 0
  · subst δ
    simp only [abs_zero, zero_mul, add_zero]
    split <;> simp [h0]
  let q := d/δ
  have he : q*δ = d := div_mul_cancel₀ _ hz
  rcases le_total 0 q with hq|hq
  · have h₁ := slope_forward (δ:=δ) x J hh hr hq (by rwa [he])
    rw [he] at h₁
    refine h₁.trans (add_le_add ?_ le_rfl)
    by_cases hleft : |x| ≤ 2*r
    · rw [ite_eq_left hleft, ite_eq_left (Or.inl hleft)]
    rw [ite_eq_right hleft]
    split <;> first | exact h0 | exact le_rfl
  have hd' : |(-q)*δ| ≤ r := by rwa [neg_mul,he,abs_neg]
  have h₁ := slope_forward (δ:=δ) (-(x+J*δ)) J hh hr (neg_nonneg.mpr hq) hd'
  have hreflect :
      (∑ j ∈ range (J+1), (triangle h (x+(j:ℝ)*δ) - triangle h (x+j*δ+d))) =
      ∑ j ∈ range (J+1), (triangle h (-(x+J*δ)+j*δ) - triangle h (-(x+J*δ)+j*δ+(-q)*δ)) := by
    rw [← sum_range_reflect _ (J+1)]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.cast_sub hj', neg_mul,he,
      show x+((J:ℝ)-j)*δ = -(-(x+J*δ)+j*δ) by ring, triangle_neg,
      show -(-(x+J*δ)+j*δ) + d = -((-(x+J*δ)+j*δ)+(-d)) by ring,triangle_neg]
  rw [hreflect]
  rw [abs_neg] at h₁
  refine h₁.trans (add_le_add ?_ le_rfl)
  by_cases hright : |x+J*δ| ≤ 2*r
  · rw [ite_eq_left hright, ite_eq_left (Or.inr hright)]
  rw [ite_eq_right hright]
  split <;> first | exact h0 | exact le_rfl

/-- The grid average before conditioning on the two coordinate differences.
The step is δ = y/N and the comparison width is r = P*h. -/
theorem slope_grid {h : ℝ} {P : ℕ} (hh : 0 < h) (hP : 0 < P) (x δ : ℝ) (J : ℕ) :
    |δ| * (∑ j ∈ range (J+1), increment h P (x+(j:ℝ)*δ)) ≤
      (if |x| ≤ 2*(P*h) ∨ |x+J*δ| ≤ 2*(P*h) then (P:ℝ) else 0) +
        |δ| * ((J+1:ℝ)*(|δ|/h^2)) := by
  have hr : h ≤ P*h := le_mul_of_one_le_left hh.le (by exact_mod_cast hP)
  apply le_of_mul_le_mul_left _ (show 0 < (P:ℝ)^2 by positivity)
  have hsum :
      (P:ℝ)^2 * (|δ| * (∑ j ∈ range (J+1), increment h P (x+(j:ℝ)*δ))) =
      ∑ a ∈ range P, ∑ b ∈ range P,
        |δ| * (∑ j ∈ range (J+1),
          (triangle h (x+(j:ℝ)*δ) - triangle h (x+j*δ+((a:ℝ)-b)*h))) := by
    rw [mul_left_comm, mul_sum]
    simp only [increment_expand hh, ← mul_sum]
    congr 1
    rw [sum_comm (s:=range (J+1))]
    exact sum_congr rfl fun a _ => sum_comm
  rw [hsum]
  refine le_trans (b:=∑ _a ∈ range P, ∑ _b ∈ range P,
      ((if |x| ≤ 2*(P*h) ∨ |x+J*δ| ≤ 2*(P*h) then (P:ℝ) else 0) +
        |δ| * ((J+1:ℝ)*(|δ|/h^2)))) ?_ ?_
  · refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    have hab : |((a:ℝ)-b)*h| ≤ P*h := by
      rw [abs_mul, abs_of_pos hh]
      apply mul_le_mul_of_nonneg_right _ hh.le
      have ha' : (a:ℝ) ≤ P := Nat.cast_le.mpr (mem_range.mp ha).le
      have hb' : (b:ℝ) ≤ P := Nat.cast_le.mpr (mem_range.mp hb).le
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]
    simpa only [mul_div_cancel_right₀ _ hh.ne'] using slope_shift (δ:=δ) x J hh hr hab
  simp only [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc,le_refl]

end Erdos1110.Local

end
end LocalSlopes

section LocalBands

/-! Explicit finite bounds for averaging the increment over a slope grid.
The two probabilities needed are an initial short box and a list of
short endpoint strips of doubling heights. -/

noncomputable section
open Finset
namespace Erdos1110.Local

variable {ι : Type*}

private theorem inverse_bands {r y : ℝ} (hr : 0 < r) (hy : r < y) {M : ℕ}
    (hM : y ≤ 2^M*r) :
    1/y ≤ ∑ a ∈ range M, if y ≤ 2^(a+1)*r then 1/(2^a*r) else (0:ℝ) := by
  induction M with
  | zero =>
    rw [pow_zero,one_mul] at hM
    exact (not_le.mpr hy hM).elim
  | succ M ih =>
    rw [sum_range_succ,ite_eq_left hM]
    by_cases hb : y ≤ 2^M*r
    · exact (ih hb).trans (le_add_of_nonneg_right (by positivity))
    have hn : 0 ≤ ∑ a ∈ range M, if y ≤ 2^(a+1)*r then 1/(2^a*r) else (0:ℝ) := by
      refine sum_nonneg fun a _ => ?_
      split <;> positivity
    exact (one_div_le_one_div_of_le (by positivity) (le_of_not_ge hb)).trans
      (le_add_of_nonneg_left hn)

/-- Sum an inverse absolute difference against arbitrary nonnegative masses
on an endpoint set. For exponent d₂ one takes ρ = 2^(d₂-1). -/
theorem inverse_mass (s : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {r A ρ : ℝ} {M : ℕ} (hr : 0 < r) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hM : ∀ i ∈ s, |y i| ≤ 2^M*r)
    (hc : ∀ a ∈ range M,
      (∑ i ∈ s, if |y i| ≤ 2^(a+1)*r then w i else 0) ≤ A*(2*ρ)^a) :
    (∑ i ∈ s, if r < |y i| then w i / |y i| else 0) ≤ A/r/(1-ρ) := by
  have hsum : (∑ a ∈ range M, ρ^a)*(1-ρ) ≤ 1 := by
    have hg := geom_sum_mul ρ M
    linarith [pow_nonneg hρ M]
  calc
    _ ≤ ∑ i ∈ s, ∑ a ∈ range M,
        (if |y i| ≤ 2^(a+1)*r then w i else 0) / (2^a*r) := by
      refine sum_le_sum fun i hi => ?_
      by_cases hy : r < |y i|
      · rw [ite_eq_left hy]
        have h := mul_le_mul_of_nonneg_left (inverse_bands hr hy (hM i hi)) (hw i hi)
        rw [← mul_div_assoc, mul_one, mul_sum] at h
        refine h.trans_eq (sum_congr rfl fun a _ => ?_)
        split <;> simp only [mul_zero,zero_div,← mul_div_assoc,mul_one]
      rw [ite_eq_right hy]
      refine sum_nonneg fun a _ => ?_
      split
      · exact div_nonneg (hw i hi) (by positivity)
      simp
    _ = ∑ a ∈ range M,
        (∑ i ∈ s, if |y i| ≤ 2^(a+1)*r then w i else 0) / (2^a*r) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => (Finset.sum_div _ _ _).symm
    _ ≤ ∑ a ∈ range M, A/r*ρ^a := by
      refine sum_le_sum fun a ha => ?_
      refine (div_le_div_of_nonneg_right (hc a ha) (by positivity : 0 ≤ (2:ℝ)^a*r)).trans_eq ?_
      rw [mul_pow]
      field_simp
    _ ≤ _ := by
      rw [← mul_sum, le_div_iff₀ (by linarith : 0 < 1-ρ),mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hsum

def edge (x y r N : ℝ) (J : ℕ) : Prop := |x| ≤ 2*r ∨ |x+(J:ℝ)*(y/N)| ≤ 2*r

open scoped Classical

private theorem short_grid {x y r N D h : ℝ} {P J : ℕ}
    (hh : 0 < h) (hr : h ≤ r) (hN : 0 < N) (hJ : (J:ℝ)+1 ≤ D*N)
    (hy : |y| ≤ r) :
    (∑ j ∈ range (J+1), increment h P (x+j*(y/N))) / N ≤
      if |x| ≤ (1+D)*r then D/h else 0 := by
  have hD : 0 < D := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hJ) hN.le
  by_cases hx : |x| ≤ (1+D)*r
  · rw [ite_eq_left hx]
    calc
      _ ≤ (∑ _j ∈ range (J+1), (1:ℝ)/h)/N := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ?_) hN.le
        exact (sub_le_self _ (triangle_nonneg (P*h) _)).trans (triangle_cap hh _)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        rw [div_le_iff₀ hN]
        refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (1:ℝ)/h)).trans_eq ?_
        ring
  rw [ite_eq_right hx]
  apply div_nonpos_of_nonpos_of_nonneg _ hN.le
  refine sum_nonpos fun j hj => ?_
  have hj' : (j:ℝ) / N ≤ D := by
    rw [div_le_iff₀ hN]
    have ht : (j:ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))
    linarith
  have hv : |(j:ℝ)*(y/N)| ≤ D*r := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hN,
      show (j:ℝ) * (|y| / N) = ((j:ℝ)/N)*|y| by ring]
    exact mul_le_mul hj' hy (abs_nonneg _) hD.le
  have hz : h ≤ |x+(j:ℝ)*(y/N)| := by
    have h' := abs_add_le (x+(j:ℝ)*(y/N)) (-((j:ℝ)*(y/N)))
    rw [add_neg_cancel_right,abs_neg] at h'
    linarith
  rw [increment, triangle_zero hz, zero_sub]
  exact neg_nonpos.mpr (triangle_nonneg _ _)

private theorem long_grid {x y r N D h Y : ℝ} {P J : ℕ}
    (hh : 0 < h) (hP : 0 < P) (hr : r = P*h) (hN : 0 < N) (hJ : (J:ℝ)+1 ≤ D*N)
    (hy : r < |y|) (hY : |y| ≤ Y) :
    (∑ j ∈ range (J+1), increment h P (x+j*(y/N))) / N ≤
      (if edge x y r N J then (P:ℝ)/|y| else 0) + D*Y/(N*h^2) := by
  have hy' : 0 < |y| := by rw [hr] at hy; exact lt_trans (by positivity) hy
  have hd : 0 < D := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hJ) hN.le
  have hs := slope_grid hh hP x (y/N) J
  rw [abs_div,abs_of_pos hN, ← hr] at hs
  apply le_of_mul_le_mul_left _ hy'
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, mul_add]
  refine hs.trans (add_le_add ?_ ?_)
  · unfold edge
    split
    · rw [mul_div_cancel₀ _ hy'.ne']
    simp
  calc
    _ ≤ |y|/N * (D*N * (Y/N / h^2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hJ (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hY hN.le) (sq_nonneg _)) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by field_simp

/-- The endpoint bounds are stated in their unnormalised probabilistic
form. This allows the same statement for any finite mixture of tapes. -/
theorem slope_average (s : Finset ι) (x y w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {N D h Y A B ρ r : ℝ} {M P J : ℕ} (hh : 0 < h) (hP : 0 < P) (hr : r = P*h)
    (hN : 0 < N) (hJ : (J:ℝ)+1 ≤ D*N) (hY : 0 ≤ Y)
    (hy : ∀ i ∈ s, |y i| ≤ Y) (hM : Y ≤ 2^M*r)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hbox : (∑ i ∈ s, if |y i| ≤ r ∧ |x i| ≤ (1+D)*r then w i else 0) ≤ B)
    (hedge : ∀ a ∈ range M, (∑ i ∈ s, if |y i| ≤ 2^(a+1)*r then
       if edge (x i) (y i) r N J then w i else 0 else 0) ≤ A*(2*ρ)^a) :
    (∑ j ∈ range (J+1), ∑ i ∈ s,
        w i * increment h P (x i+(j:ℝ)*(y i/N))) / N ≤
      B*(D/h) + (A/r/(1-ρ))*P + D*Y/(N*h^2) := by
  have hp : h ≤ r := by rw [hr]; exact le_mul_of_one_le_left hh.le (by exact_mod_cast hP)
  have hD : 0 < D := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hJ) hN.le
  let b (i : ι) := if |y i| ≤ r ∧ |x i| ≤ (1+D)*r then w i else 0
  let v (i : ι) := if edge (x i) (y i) r N J then w i else 0
  let c (i : ι) := if r < |y i| then v i / |y i| else 0
  have hv (i : ι) (hi : i ∈ s) : 0 ≤ v i := by
    unfold v
    split
    · exact hw i hi
    exact le_rfl
  have hc : ∑ i ∈ s, c i ≤ A/r/(1-ρ) :=
    inverse_mass s v y hv (hh.trans_le hp) hA hρ hl (fun i hi => (hy i hi).trans hM) hedge
  let E := D*Y/(N*h^2)
  have hE : 0 ≤ E := by unfold E; positivity
  have hi₁ (i : ι) (hi : i ∈ s) : (∑ j ∈ range (J+1),
      w i * increment h P (x i+(j:ℝ)*(y i/N))) / N ≤
      b i*(D/h) + c i*P + w i*E := by
    rw [← mul_sum,mul_div_assoc]
    rcases le_or_gt (abs (y i)) r with hi'|hi'
    · refine (mul_le_mul_of_nonneg_left (short_grid (x:=x i) (P:=P) hh hp hN hJ hi')
        (hw i hi)).trans ?_
      unfold b c
      simp only [ite_eq_right (not_lt.mpr hi'),zero_mul,add_zero, hi',true_and]
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (hw i hi) hE)
      split <;> simp
    · refine (mul_le_mul_of_nonneg_left (long_grid (x:=x i) hh hP hr hN hJ hi' (hy i hi))
        (hw i hi)).trans ?_
      unfold b c v E
      simp only [hi'.not_ge,false_and,ite_false,zero_mul,zero_add,ite_eq_left hi',mul_add]
      split <;> apply le_of_eq <;> ring
  rw [sum_comm,Finset.sum_div]
  refine (sum_le_sum hi₁).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hw1, one_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbox (by positivity))
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))) le_rfl

end Erdos1110.Local

end
end LocalBands

section LocalRotation

/-! Finite rotation sampling. The integer comparison labels determine the
visit multiplicity, without introducing a periodic test function. -/

open Finset
namespace Erdos1110.Local

/-- The denominator supplied by Dirichlet must be large under a polynomial
lower bound. The exponent may be rounded up to a natural number. -/
theorem large_denominator {α c : ℝ} {τ H : ℕ} (hH : 0 < H)
    (sep : ∀ q : ℕ, 0 < q → ∀ a : ℤ, c ≤ (q:ℝ)^τ * |(q:ℝ)*α-(a:ℝ)|) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ≤ H ∧ Int.gcd (q:ℤ) a = 1 ∧
      c*H ≤ (q:ℝ)^τ ∧ (q:ℝ)*|(q:ℝ)*α-a| ≤ 1 := by
  obtain ⟨r,hr,hle⟩ := Real.exists_rat_abs_sub_le_and_den_le α hH
  have hq : (0:ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hsmall : (H:ℝ) * |(r.den:ℝ)*α-r.num| ≤ 1 := by
    rw [Rat.cast_def, le_div_iff₀ (by positivity)] at hr
    have hc : |(r.den:ℝ)*α-r.num| = |α-(r.num:ℝ)/r.den| * r.den := by
      rw [show (r.den:ℝ)*α-r.num=(α-(r.num:ℝ)/r.den)*r.den by
            rw [sub_mul,div_mul_cancel₀ _ hq.ne',mul_comm],abs_mul,abs_of_pos hq]
    rw [hc]
    calc
      _ ≤ ((H:ℝ)+1) * (|α-(r.num:ℝ)/r.den| * r.den) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = |α-(r.num:ℝ)/r.den| * (((H:ℝ)+1)*r.den) := by ring
      _ ≤ 1 := hr
  refine ⟨r.den,r.num,r.pos,hle,?_,?_,?_⟩
  · rw [Int.gcd_comm,Int.gcd,Int.natAbs_natCast]
    exact r.reduced
  · calc
      _ ≤ ((r.den:ℝ)^τ * |(r.den:ℝ)*α-r.num|) * H :=
        mul_le_mul_of_nonneg_right (sep _ r.pos _) hH'.le
      _ = (r.den:ℝ)^τ * (H * |(r.den:ℝ)*α-r.num|) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (abs_nonneg _)).trans hsmall

variable {ι : Type*} {α : ℝ} {q : ℕ} {a : ℤ}

private theorem residual_injective (hq : Int.gcd (q:ℤ) a = 1)
    {u v : ℕ} {b d : ℤ} (hu : u < v + q) (hv : v < u + q)
    (he : a*(u:ℤ)-q*b = a*(v:ℤ)-q*d) : u=v := by
  have hd : (q:ℤ) ∣ a*((u:ℤ)-v) := by
    refine ⟨b-d,?_⟩
    rw [mul_sub,mul_sub]
    linarith
  have hh := Int.dvd_of_dvd_mul_right_of_gcd_one hd hq
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
  omega

private theorem residual_bound (ha : (q:ℝ)*|(q:ℝ)*α-a| ≤ 1)
    {u v W : ℕ} {b d : ℤ} (hu : u < v + q) (hv : v < u + q)
    (he : (q:ℝ)*|((u:ℝ)*α-b) - ((v:ℝ)*α-d)| ≤ W) :
    |(a*(u:ℤ)-q*b) - (a*(v:ℤ)-q*d)| ≤ (W:ℤ)+1 := by
  have hub : |(u:ℝ) - v| ≤ q := by
    have hu' : (u:ℝ) < v + q := by exact_mod_cast hu
    have hv' : (v:ℝ) < u + q := by exact_mod_cast hv
    rw [abs_le]
    constructor <;> linarith
  have hreal : |((a:ℝ)*u-q*b) - ((a:ℝ)*v-q*d)| ≤ (W:ℝ)+1 := by
    rw [show (a:ℝ)*u-q*b - ((a:ℝ)*v-q*d) =
        q * (((u:ℝ)*α-b) - ((v:ℝ)*α-d)) + ((u:ℝ)-v) * (a-q*α) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),abs_sub_comm (a:ℝ)]
    exact add_le_add he ((mul_le_mul_of_nonneg_right hub (abs_nonneg _)).trans ha)
  exact_mod_cast hreal

/-- Within a block of q consecutive exponents only boundedly many slope
exponents can lie in any interval of length W/q, even with arbitrary
integer translations. -/
theorem rotation_window (s : Finset ι) (b : ι → ℕ) (d : ι → ℤ) {W : ℕ}
    (hq : Int.gcd (q:ℤ) a = 1) (ha : (q:ℝ)*|(q:ℝ)*α-a| ≤ 1)
    (hinj : Set.InjOn b s) (hblock : ∀ i ∈ s, ∀ j ∈ s, b i < b j + q)
    (hshort : ∀ i ∈ s, ∀ j ∈ s,
      (q:ℝ)*|((b i:ℝ)*α-d i) - ((b j:ℝ)*α-d j)| ≤ W) : s.card ≤ 2*W+3 := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨k,hk⟩ := hs
    let z (i : ι) := a*(b i:ℤ)-q*d i
    have hzi : Set.InjOn z s := by
      intro i hi j hj he
      exact hinj hi hj (residual_injective hq (hblock i hi j hj) (hblock j hj i hi) he)
    have hsub : s.image z ⊆ Icc (z k - ((W:ℤ)+1)) (z k + ((W:ℤ)+1)) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have he : |z i-z k| ≤ (W:ℤ)+1 := residual_bound ha (hblock i hi k hk)
          (hblock k hk i hi) (hshort i hi k hk)
      rw [abs_le] at he
      rw [mem_Icc]
      omega
    rw [← card_image_of_injOn hzi]
    refine (card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  simp [not_nonempty_iff_eq_empty.mp hs]

/-- A multiplicity bound followed by a nonnegative sum. `g` is the index
of the rounded slope and `E` may include a Lipschitz rounding error. -/
theorem rotation_sum (s : Finset ι) (b : ι → ℕ) (d : ι → ℤ) (g : ι → ℕ)
    {W m J : ℕ} (f : ℕ → ℝ) (y : ι → ℝ) (E : ℝ)
    (hq0 : 0 < q) (hq : Int.gcd (q:ℤ) a = 1) (ha : (q:ℝ)*|(q:ℝ)*α-a| ≤ 1)
    (hinj : Set.InjOn b s) (hblock : ∀ i ∈ s, b i < m*q)
    (hg : ∀ i ∈ s, g i ≤ J)
    (hshort : ∀ i ∈ s, ∀ j ∈ s, g i = g j →
      (q:ℝ)*|((b i:ℝ)*α-d i) - ((b j:ℝ)*α-d j)| ≤ W)
    (hf : ∀ j ∈ range (J+1), 0 ≤ f j) (hy : ∀ i ∈ s, y i ≤ f (g i) + E) :
    ∑ i ∈ s, y i ≤ (m:ℝ)*(2*W+3:ℝ)*(∑ j ∈ range (J+1), f j) + s.card*E := by
  classical
  let key (i : ι) := (b i / q, g i)
  have hkey (i : ι) (hi : i ∈ s) : key i ∈ range m ×ˢ range (J+1) :=
    mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq0).mpr (hblock i hi)),
      mem_range.mpr (Nat.lt_succ_of_le (hg i hi))⟩
  have hcard (r : ℕ × ℕ) : (s.filter (fun i => key i = r)).card ≤ 2*W+3 := by
    refine rotation_window _ b d hq ha (hinj.mono (filter_subset _ _)) ?_ ?_
    · intro i hi j hj
      have hqeq : b i / q = b j / q :=
        congrArg Prod.fst ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      have hi' := Nat.mod_add_div (b i) q
      have hj' := Nat.mod_add_div (b j) q
      rw [hqeq] at hi'
      have hmod := Nat.mod_lt (b i) hq0
      omega
    intro i hi j hj
    exact hshort i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (congrArg Prod.snd ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  refine (sum_le_sum hy).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  change (∑ i ∈ s, f (key i).2) ≤ _
  rw [← sum_fiberwise_of_maps_to' hkey (fun r => f r.2)]
  calc
    _ ≤ ∑ r ∈ range m ×ˢ range (J+1), (2*W+3:ℝ)*f r.2 := by
      refine sum_le_sum fun r hr => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard r) (hf _ (mem_product.mp hr).2)
    _ = _ := by
      simp only [sum_product,sum_const,card_range,nsmul_eq_mul, ← mul_sum,mul_assoc]
      exact mul_left_comm _ _ _

end Erdos1110.Local

end LocalRotation

section LocalGrowth

/-! From the grid estimates to a bound for all adaptive scales. -/
noncomputable section
open Finset

namespace Erdos1110.Local

/-- Coupling two finite suffixes, including truncation and a change of slope. -/
theorem increment_lip {h : ℝ} {P : ℕ} (hh : 0 < h) (hP : 0 < P) (x y : ℝ) :
    |increment h P x - increment h P y| ≤ 2 * (|x-y| / h^2) := by
  have hp : h ≤ P*h := le_mul_of_one_le_left hh.le (by exact_mod_cast hP)
  have hq : |triangle (P*h) x - triangle (P*h) y| ≤ |x-y|/h^2 :=
    (triangle_lip (P*h) x y).trans (div_le_div_of_nonneg_left (abs_nonneg _)
      (by positivity) (pow_le_pow_left₀ hh.le hp 2))
  unfold increment
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (triangle_lip h _ _) hq)

/-- A finite weighted difference expectation is stable under a pointwise
perturbation of its projected argument. -/
theorem perturbed_sum {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {h E : ℝ} {P : ℕ} (hh : 0 < h) (hP : 0 < P)
    (he : ∀ i ∈ s, |x i-y i| ≤ E) :
    (∑ i ∈ s, w i * increment h P (x i)) ≤
      (∑ i ∈ s, w i * increment h P (y i)) + 2*(E/h^2) := by
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, w i * (2*(E/h^2)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hw _ hi)
      exact (le_abs_self _).trans ((increment_lip hh hP _ _).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (he _ hi) (sq_nonneg _))
          (by norm_num)))
    _ = _ := by rw [← sum_mul,hw1,one_mul]

private theorem exp_gap_aux {x y A S : ℝ} {W : ℕ} (hxy : x ≤ y) (hS : 0 ≤ S)
    (hbase : 1 ≤ W*(S*Real.exp (A*x))*A) :
    y-x ≤ W*((S*Real.exp (A*y))-(S*Real.exp (A*x))) := by
  have h := Real.add_one_le_exp (A*(y-x))
  have h' := mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg W) (mul_nonneg hS (Real.exp_pos (A*x)).le))
  rw [mul_assoc (W:ℝ) _ (Real.exp _),mul_assoc S (Real.exp _) (Real.exp _),
    ← Real.exp_add,show A*x+A*(y-x)=A*y by ring] at h'
  have ht := mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr hxy)
  nlinarith

/-- Rounding exponential slopes into one grid bin implies a short
exponent interval, with a constant independent of its location. -/
theorem exp_window {x y A S : ℝ} {W q : ℕ} (_hq : 0 < q) (hS : 0 ≤ S)
    (hx : 1 ≤ W*(S*Real.exp (A*x))*A) (hy : 1 ≤ W*(S*Real.exp (A*y))*A)
    (hg : ⌊q*(S*Real.exp (A*x))⌋₊ = ⌊q*(S*Real.exp (A*y))⌋₊) :
    q*|x-y| ≤ (W:ℝ) := by
  have hx₀ := Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg q) (mul_nonneg hS (Real.exp_pos (A*x)).le))
  have hy₀ := Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg q) (mul_nonneg hS (Real.exp_pos (A*y)).le))
  have hx₁ := Nat.lt_floor_add_one (q*(S*Real.exp (A*x)))
  have hy₁ := Nat.lt_floor_add_one (q*(S*Real.exp (A*y)))
  rw [hg] at hx₀ hx₁
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
    refine (mul_le_mul_of_nonneg_left (exp_gap_aux hxy hS hx) (Nat.cast_nonneg q)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by rw [mul_sub]; linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  refine (mul_le_mul_of_nonneg_left (exp_gap_aux hyx hS hy) (Nat.cast_nonneg q)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by rw [mul_sub]; linarith)

theorem multiply_steps {n : ℕ} (H y : ℕ → ℝ) {C : ℝ}
    (hH : ∀ i ≤ n, 0 ≤ H i)
    (step : ∀ i ∈ range n, H (i+1) ≤ (1 + C*y i) * H i) :
    H n ≤ H 0 * Real.exp (C * ∑ i ∈ range n, y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun i hi => hH _ (Nat.le_succ_of_le hi))
      (fun i hi => step i (range_mono (Nat.le_succ _) hi))
    have h₁ : 1 + C*y n ≤ Real.exp (C*y n) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    calc
      _ ≤ _ := step n (mem_range.mpr (Nat.lt_succ_self _))
      _ ≤ Real.exp (C*y n) * (H 0 * Real.exp (C * ∑ i ∈ range n, y i)) :=
        mul_le_mul h₁ h₀ (hH _ (Nat.le_succ n)) (Real.exp_pos _).le
      _ = _ := by rw [sum_range_succ,mul_add,Real.exp_add]; ring

/-- The sum over all possible stopped profiles replaces the maximum.
The rounding error is paid just once at each cut. -/
theorem adaptive_bound {κ : Type*} (profiles : Finset κ)
    (F : κ → ℕ → ℝ) (which : ℕ → κ) (b g : ℕ → ℕ) (d : ℕ → ℤ)
    (H y : ℕ → ℝ) {α E C B : ℝ} {W m J n q : ℕ} {a : ℤ}
    (hq0 : 0 < q) (hq : Int.gcd (q:ℤ) a = 1) (ha : (q:ℝ)*|(q:ℝ)*α-a| ≤ 1)
    (hinj : Set.InjOn b (range n)) (hblock : ∀ i ∈ range n, b i < m*q)
    (hg : ∀ i ∈ range n, g i ≤ J)
    (hs : ∀ i ∈ range n, ∀ j ∈ range n, g i = g j →
      (q:ℝ)*|((b i:ℝ)*α-d i) - ((b j:ℝ)*α-d j)| ≤ W)
    (hf : ∀ p ∈ profiles, ∀ j ∈ range (J+1), 0 ≤ F p j)
    (hgrid : ∀ p ∈ profiles, ∑ j ∈ range (J+1), F p j ≤ B)
    (hp : ∀ i ∈ range n, which i ∈ profiles)
    (hy : ∀ i ∈ range n, y i ≤ F (which i) (g i) + E)
    (hC : 0 ≤ C) (hH : ∀ i ≤ n, 0 ≤ H i)
    (step : ∀ i ∈ range n, H (i+1) ≤ (1 + C*y i) * H i) :
    H n ≤ H 0 * Real.exp (C*((m:ℝ)*(2*W+3:ℝ)*(profiles.card*B) + n*E)) := by
  let f (j : ℕ) := ∑ p ∈ profiles, F p j
  have hfn (j : ℕ) (hj : j ∈ range (J+1)) : 0 ≤ f j :=
    sum_nonneg fun p hp => hf p hp j hj
  have hround (i : ℕ) (hi : i ∈ range n) : y i ≤ f (g i) + E := by
    refine (hy i hi).trans (add_le_add ?_ le_rfl)
    exact single_le_sum (f:=fun p => F p (g i))
      (fun p hp => hf p hp (g i) (mem_range.mpr (Nat.lt_succ_of_le (hg i hi)))) (hp i hi)
  have hf₁ : ∑ j ∈ range (J+1), f j ≤ profiles.card*B := by
    unfold f
    rw [sum_comm]
    refine (sum_le_sum hgrid).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have hrs := rotation_sum (range n) b d g f y E hq0 hq ha hinj hblock hg hs hfn hround
  rw [card_range] at hrs
  refine (multiply_steps H y hH step).trans (mul_le_mul_of_nonneg_left ?_ (hH 0 (Nat.zero_le _)))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hrs.trans (add_le_add (mul_le_mul_of_nonneg_left hf₁ (by positivity)) le_rfl)) hC)

end Erdos1110.Local

end
end LocalGrowth

section LocalAdvance

/-!
A conditional step with fresh suffix marginals. The prefix weights and centres
are fixed. Suffix laws can depend on the prefix and the fresh tape, and that
same tape is used in both slots of a conditional collision.
-/

noncomputable section
open Finset

namespace Erdos1110.Local

variable {ι κ τ : Type*}

/-- The degree-two pairing for the finite mixture, including the average
over the common fresh parameter. -/
def collision (K : ℝ → ℝ) (s : Finset ι) (p : ι → ℝ)
    (t : Finset τ) (w : τ → ℝ) (k : Finset κ) (x f : ι → τ → κ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, p i * p j *
    ∑ a ∈ t, w a * cross K k (x i a) (f i a) k (x j a) (f j a)

theorem collision_eq (K : ℝ → ℝ) (s : Finset ι) (p : ι → ℝ)
    (t : Finset τ) (w : τ → ℝ) (k : Finset κ) (x f : ι → τ → κ → ℝ) :
    collision K s p t w k x f =
      ∑ a ∈ t, w a * form K (s ×ˢ k) (fun v => x v.1 a v.2)
        (fun v => p v.1 * f v.1 a v.2) := by
  unfold collision cross form
  simp only [sum_product,mul_sum]
  rw [sum_comm (s:=t)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s:=s) (t:=t)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s:=k) (t:=s)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

variable {s : Finset ι} {p : ι → ℝ} {t : Finset τ} {w : τ → ℝ}
    {k : Finset κ} {x f : ι → τ → κ → ℝ} {h : ℝ} {P Q L : ℕ}

theorem collision_integer_le (hw : ∀ a ∈ t, 0 ≤ w a) (hh : 0 < h) (hP : 0 < P) :
    collision (triangle (P*h)) s p t w k x f ≤ collision (triangle h) s p t w k x f := by
  rw [collision_eq,collision_eq]
  exact sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (triangle_integer_le _ _ _ hh hP) (hw a ha)

theorem collision_sub (K J : ℝ → ℝ) :
    collision (fun z => K z-J z) s p t w k x f =
    collision K s p t w k x f - collision J s p t w k x f := by
  simp only [collision,cross,mul_sub,sum_sub_distrib]

theorem collision_nonneg (hw : ∀ a ∈ t, 0 ≤ w a) :
    0 ≤ collision (triangle h) s p t w k x f := by
  rw [collision_eq]
  exact sum_nonneg fun a ha => mul_nonneg (hw a ha) (triangle_psd _ _ _ _)

theorem triangle_near {u : ℝ} (hh : 0 < h) (hu : |u| ≤ h/2) :
    1/(2*h) ≤ triangle h u := by
  unfold triangle
  have hm : h/2 ≤ max (h-|u|) 0 := le_max_of_le_left (by linarith)
  exact (show 1/(2*h) = h/2 / h^2 by field_simp).le.trans
    (div_le_div_of_nonneg_right hm (sq_nonneg _))

private theorem near_bound {u v : κ → ℝ} {g r : κ → ℝ} (hh : 0 < h)
    (hu : ∀ a ∈ k, 0 ≤ g a) (hv : ∀ b ∈ k, 0 ≤ r b)
    (hg : ∑ a ∈ k, g a = 1) (hr : ∑ b ∈ k, r b = 1)
    (hn : ∀ a ∈ k, ∀ b ∈ k, |u a - v b| ≤ h/2) :
    1/(2*h) ≤ cross (triangle h) k u g k v r := by
  calc
    _ = ((∑ a ∈ k, g a) * (∑ b ∈ k, r b)) * (1/(2*h)) := by rw [hg,hr,one_mul,one_mul]
    _ ≤ _ := by
      rw [sum_mul_sum,sum_mul]
      refine sum_le_sum fun a ha => ?_
      rw [sum_mul]
      exact sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (triangle_near hh (hn a ha b hb))
          (mul_nonneg (hu a ha) (hv b hb))

private theorem far_zero {u v : κ → ℝ} (g r : κ → ℝ) (hh : 0 < h) (hP : 0 < P)
    (hn : ∀ a ∈ k, ∀ b ∈ k, P*h ≤ |u a - v b|) :
    cross (increment h P) k u g k v r = 0 := by
  have hle : h ≤ (P:ℝ)*h := le_mul_of_one_le_left hh.le (by exact_mod_cast hP)
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  rw [increment,triangle_zero (hle.trans (hn a ha b hb)),triangle_zero (hn a ha b hb)]
  ring

/-- A fixed pair of prefixes is either outside the support of the increment
for all completions or close at a coarser scale for all completions. -/
private theorem dichotomy {u v r c d H : ℝ} (hc : |u-c| ≤ r) (hd : |v-d| ≤ r)
    (hl : 4*r + h ≤ H/2) :
    (h + 2*r ≤ |c-d| → h ≤ |u-v|) ∧ (|c-d| ≤ h + 2*r → |u-v| ≤ H/2) := by
  have h₁ : |c-d| ≤ |c-u| + |u-v| + |v-d| := by
    have h₀ := abs_add_le ((c-u)+(u-v)) (v-d)
    rw [show c-u+(u-v)+(v-d)=c-d by ring] at h₀
    exact h₀.trans (add_le_add (abs_add_le _ _) le_rfl)
  have h₂ : |u-v| ≤ |u-c| + |c-d| + |d-v| := by
    have h₀ := abs_add_le ((u-c)+(c-d)) (d-v)
    rw [show u-c+(c-d)+(d-v)=u-v by ring] at h₀
    exact h₀.trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm c u] at h₁
  rw [abs_sub_comm d v] at h₂
  constructor <;> intro <;> linarith

/-- Relative pressure increment at a pair of cuts. No independence between
the tails for distinct prefixes is needed. The hypothesis `diag` is tested
on each prefix separately. -/
theorem relative_step (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ a ∈ t, 0 ≤ w a)
    (hw1 : ∑ a ∈ t, w a = 1)
    (hf : ∀ i ∈ s, ∀ a ∈ t, ∀ u ∈ k, 0 ≤ f i a u)
    (hf1 : ∀ i ∈ s, ∀ a ∈ t, ∑ u ∈ k, f i a u = 1)
    {r F : ℝ} (hF : 0 ≤ F) (hh : 0 < h) (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L)
    (hl : 4*r + P*h ≤ L*(P*h)/2)
    (c : ι → ℝ) (spread : ∀ i ∈ s, ∀ a ∈ t, ∀ u ∈ k, |x i a u-c i| ≤ r)
    (diag : ∀ i ∈ s, (∑ a ∈ t, w a * form (increment h P) k (x i a) (f i a)) ≤ F) :
    collision (triangle (Q*h)) s p t w k x f ≤
      (1 + 2*(L*(P*h))*F) * collision (triangle (P*h)) s p t w k x f := by
  let H : ℝ := L*(P*h)
  have hH : 0 < H := by unfold H; positivity
  have hkernel (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (∑ a ∈ t, w a * cross (increment h P) k (x i a) (f i a) k (x j a) (f j a)) ≤
      2*H*F * (∑ a ∈ t, w a * cross (triangle H) k (x i a) (f i a) k (x j a) (f j a)) := by
    rcases le_total (P*h + 2*r) (abs (c i-c j)) with hd|hd
    · have hfz (a : τ) (ha : a ∈ t) :
          cross (increment h P) k (x i a) (f i a) k (x j a) (f j a) = 0 :=
        far_zero _ _ hh hP (fun u hu v hv =>
          (dichotomy (spread i hi a ha u hu) (spread j hj a ha v hv) hl).1 hd)
      rw [sum_eq_zero (fun a ha => by rw [hfz a ha,mul_zero])]
      refine mul_nonneg (by positivity) (sum_nonneg fun a ha => mul_nonneg (hw a ha) ?_)
      exact sum_nonneg fun u hu => sum_nonneg fun v hv =>
        mul_nonneg (mul_nonneg (hf i hi a ha u hu) (hf j hj a ha v hv)) (triangle_nonneg _ _)
    have low :
        1/(2*H) ≤ ∑ a ∈ t, w a * cross (triangle H) k (x i a) (f i a) k (x j a) (f j a) := by
      calc
        _ = (∑ a ∈ t, w a) * (1/(2*H)) := by rw [hw1, one_mul]
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha)
          exact near_bound hH (hf i hi a ha) (hf j hj a ha) (hf1 i hi a ha) (hf1 j hj a ha)
            fun u hu v hv => (dichotomy (spread i hi a ha u hu) (spread j hj a ha v hv) hl).2 hd
    refine le_trans (b:=F) ?_ ?_
    · have hu :
          2 * (∑ a ∈ t, w a * cross (increment h P) k (x i a) (f i a) k (x j a) (f j a)) ≤
            (∑ a ∈ t, w a * form (increment h P) k (x i a) (f i a)) +
            (∑ a ∈ t, w a * form (increment h P) k (x j a) (f j a)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun a ha => ?_
        rw [mul_left_comm, ← mul_add]
        exact mul_le_mul_of_nonneg_left (increment_cross_le _ _ _ _ _ _ hh hP) (hw a ha)
      linarith [diag i hi, diag j hj]
    · exact (show F = 2*H*F * (1/(2*H)) by field_simp).le.trans
        (mul_le_mul_of_nonneg_left low (by positivity))
  have hc : collision (increment h P) s p t w k x f ≤
      2*H*F * collision (triangle H) s p t w k x f := by
    unfold collision
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hkernel i hi j hj) (mul_nonneg (hp _ hi) (hp _ hj))
  have hc' := hc.trans (mul_le_mul_of_nonneg_left
    (collision_integer_le (s:=s) (p:=p) (k:=k) (x:=x) (f:=f) hw
      (show (0:ℝ) < P*h by positivity) hL) (by positivity))
  unfold increment at hc'
  rw [collision_sub] at hc'
  refine (collision_integer_le hw hh hQ).trans ?_
  rw [add_mul,one_mul,add_comm]
  exact sub_le_iff_le_add.mp hc'

theorem rescale_increment (s : Finset ι) (x f : ι → ℝ) {B : ℝ} (hB : 0 < B)
    (a h : ℝ) (P : ℕ) :
    form (increment (B*h) P) s (fun i => a+B*x i) f =
      form (increment h P) s x f / B := by
  unfold form increment
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub,mul_left_comm (P:ℝ) B,
    triangle_rescale _ _ hB, triangle_rescale _ _ hB, ← sub_div,mul_div_assoc]

end Erdos1110.Local

end
end LocalAdvance

section LocalRate

/-! Quantitative estimates for the stopped profile tests and perturbations. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos1110.Local

def gridCost (A Y D ρ c P : ℝ) := A*D*P + A/(1-ρ)*P + D*Y*P^2/c

def moveCost (E c P : ℝ) := 2*E*P^2*(1+1/c)

variable {ι : Type*}
variable {h k D A Y ρ c γ E Pmax : ℝ} {q P J M : ℕ}

theorem rescaled_grid (s : Finset ι) (x y w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hk : 0 ≤ k) (hγ : γ ≤ 1) (hc : 0 < c) (hq : 0 < q)
    (hres : c * exp (4*k) ≤ q) (hh : 0 < h) (hP : 0 < P)
    (hcap : (P:ℝ) ≤ Pmax) (hr : exp (-k) = P*h)
    (hJ : (J:ℝ)+1 ≤ D*q) (hY : 0 ≤ Y)
    (hy : ∀ i ∈ s, |y i| ≤ Y) (hM : Y ≤ 2^M*exp (-k))
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hbox : (∑ i ∈ s, if |y i| ≤ exp (-k) ∧ |x i| ≤ (1+D)*exp (-k) then w i else 0)
      ≤ A*exp (-k)*exp (-γ*k))
    (hedge : ∀ a ∈ range M, (∑ i ∈ s, if |y i| ≤ 2^(a+1)*exp (-k) then
      if edge (x i) (y i) (exp (-k)) q J then w i else 0 else 0)
      ≤ A*exp (-k)*exp (-γ*k)*(2*ρ)^a) :
    (∑ j ∈ range (J+1), ∑ i ∈ s, w i * increment h P (x i+(j:ℝ)*(y i/q))) ≤
      (q:ℝ)*(gridCost A Y D ρ c Pmax * exp (-γ*k)) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hD : 0 < D := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hJ) hq'.le
  have hden : 0 < 1-ρ := sub_pos.mpr hl
  have hd : 1/h^2 = (P:ℝ)^2 * exp (2*k) := by
    rw [two_mul, Real.exp_add]
    have e : exp k = 1/(P*h) := by rw [←hr, exp_neg,one_div,inv_inv]
    rw [e]
    field_simp
  have bound := slope_average s x y w hw hw1 hh hP hr hq' hJ hY hy hM
    (show 0 ≤ A*exp (-k)*exp (-γ*k) by positivity) hρ hl hbox hedge
  rw [mul_comm (q:ℝ) (gridCost A Y D ρ c Pmax * exp (-γ*k)), ← div_le_iff₀ hq']
  refine bound.trans ?_
  unfold gridCost
  rw [add_mul _ (D*Y*Pmax^2/c),add_mul (A*D*Pmax)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · calc
      _ = A*D*(P:ℝ)*exp (-γ*k) := by rw [hr];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity))
        (by positivity)
  · rw [show A*exp (-k)*exp (-γ*k)/exp (-k) = A*exp (-γ*k) by field_simp]
    calc
      _ = A/(1-ρ)*P*exp (-γ*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity))
        (by positivity)
  calc
    _ = D*Y*(P:ℝ)^2*(exp (2*k)/q) := by
      rw [show D*Y/((q:ℝ)*h^2) = D*Y*(1/h^2)/q by ring, hd]
      ring
    _ ≤ D*Y*Pmax^2*(exp (-γ*k)/c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2) (by positivity))
        (rounding_cost hk hγ hc hq hres) (by positivity) (by positivity)
    _ = _ := by ring

theorem rescaled_move (s : Finset ι) (x y w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hk : 0 ≤ k) (hγ : γ ≤ 1) (hc : 0 < c) (hq : 0 < q)
    (hres : c * exp (4*k) ≤ q) (hh : 0 < h) (hP : 0 < P)
    (hcap : (P:ℝ) ≤ Pmax) (hr : exp (-k) = P*h)
    (hE : 0 ≤ E) (he : ∀ i ∈ s, |x i-y i| ≤ E*(exp (-(3*k))+1/q)) :
    (∑ i ∈ s, w i * increment h P (x i)) ≤
      (∑ i ∈ s, w i * increment h P (y i)) + moveCost E c Pmax * exp (-γ*k) := by
  have hd : 1/h^2 = (P:ℝ)^2 * exp (2*k) := by
    rw [two_mul,Real.exp_add]
    have e : exp k = 1/(P*h) := by rw [←hr,exp_neg,one_div,inv_inv]
    rw [e]
    field_simp
  refine (perturbed_sum s w x y hw hw1 hh hP he).trans (add_le_add le_rfl ?_)
  calc
    _ = 2*E*(P:ℝ)^2*(exp (-(3*k))*exp (2*k)+exp (2*k)/q) := by
      rw [show E*(exp (-(3*k))+1/q)/h^2 = E*(exp (-(3*k))+1/q)*(1/h^2) by ring,hd]
      ring
    _ ≤ 2*E*Pmax^2*(exp (-γ*k)+exp (-γ*k)/c) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2) (by positivity)) (add_le_add ?_
          (rounding_cost hk hγ hc hq hres)) (by positivity) (by positivity)
      rw [← exp_add,exp_le_exp]
      nlinarith
    _ = _ := by unfold moveCost; ring

end Erdos1110.Local
end

/-! Independent wing differences. A one-dimensional interval estimate
in each wing suffices for the signed grid estimate. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos1110.Local

variable {ι κ : Type*}

/-- All intervals with a prescribed radius. -/
def concentration (P : GridLaw ι) (x : ι → ℝ) (r A : ℝ) : Prop :=
  ∀ c : ℝ, (∑ i ∈ P.outcomes, if |x i-c| ≤ r then P.wt i else 0) ≤ A

theorem concentration.mono {P : GridLaw ι} {x : ι → ℝ} {r R A B : ℝ}
    (h : concentration P x R A) (hr : r ≤ R) (hA : A ≤ B) :
    concentration P x r B := by
  intro c
  refine le_trans ?_ ((h c).trans hA)
  refine sum_le_sum fun i hi => ?_
  have := P.nonneg i hi
  split_ifs <;> first | assumption | exact le_rfl | linarith

theorem concentration.centre {P : GridLaw ι} {x : ι → ℝ} {r A : ℝ}
    (h : concentration P x r A) :
    (∑ i ∈ P.outcomes, if |x i| ≤ r then P.wt i else 0) ≤ A := by
  simpa only [sub_zero] using h 0

private theorem slice (X : GridLaw ι) (Y : GridLaw κ) (f : ι → κ → Prop)
    (g : κ → Prop) [∀ i j, Decidable (f i j)] [DecidablePred g] {A B : ℝ}
    (hA : 0 ≤ A)
    (hf : ∀ j ∈ Y.outcomes, (∑ i ∈ X.outcomes, if f i j then X.wt i else 0) ≤ A)
    (hg : (∑ j ∈ Y.outcomes, if g j then Y.wt j else 0) ≤ B) :
    (∑ p ∈ (X.prod Y).outcomes, if g p.2 then
      if f p.1 p.2 then (X.prod Y).wt p else 0 else 0) ≤ A*B := by
  simp only [GridLaw.prod, sum_product]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hA)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases hj' : g j
  · simp only [ite_eq_left hj']
    simpa only [sum_mul,ite_mul,zero_mul] using
      mul_le_mul_of_nonneg_right (hf j hj) (Y.nonneg _ hj)
  simp only [ite_eq_right hj',sum_const_zero,mul_zero,le_refl]

theorem product_box (X : GridLaw ι) (Y : GridLaw κ) (x : ι → ℝ) (y : κ → ℝ)
    {R r A B : ℝ} (hA : 0 ≤ A) (hx : concentration X x R A)
    (hy : concentration Y y r B) :
    (∑ p ∈ (X.prod Y).outcomes, if |y p.2| ≤ r ∧ |x p.1| ≤ R then
      (X.prod Y).wt p else 0) ≤ A*B := by
  simp only [ite_and]
  exact slice X Y (fun i _ => |x i| ≤ R) (fun j => |y j| ≤ r) hA
    (fun _ _ => hx.centre) hy.centre

theorem product_edge (X : GridLaw ι) (Y : GridLaw κ) (x : ι → ℝ) (y : κ → ℝ)
    {R r A B : ℝ} (N : ℝ) (J : ℕ) (hA : 0 ≤ A) (hx : concentration X x (2*r) A)
    (hy : concentration Y y R B) :
    (∑ p ∈ (X.prod Y).outcomes, if |y p.2| ≤ R then
      if edge (x p.1) (y p.2) r N J then (X.prod Y).wt p else 0 else 0) ≤ (A+A)*B := by
  refine slice X Y (fun i j => edge (x i) (y j) r N J) (fun j => |y j| ≤ R)
    (add_nonneg hA hA) ?_ hy.centre
  intro j hj
  have he := hx (-(J*(y j/N)))
  simp only [sub_neg_eq_add] at he
  refine le_trans ?_ (add_le_add hx.centre he)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hw := X.nonneg i hi
  unfold edge
  split_ifs <;> first | tauto | linarith

/-- The two one-dimensional interval bounds have exponents d,e.
The factor ρ is half of the growth in the second wing per octave. -/
theorem concentration_grid (X : GridLaw ι) (Y : GridLaw κ) (x : ι → ℝ) (y : κ → ℝ)
    {k h d e A B c Pmax D Ymax ρ : ℝ} {q P J M : ℕ}
    (hk : 0 ≤ k) (hγ : d+e-1 ≤ 1) (hc : 0 < c) (hq : 0 < q)
    (hres : c * exp (4*k) ≤ q) (hh : 0 < h) (hP : 0 < P)
    (hcap : (P:ℝ) ≤ Pmax) (hr : exp (-k) = P*h)
    (hJ : (J:ℝ)+1 ≤ D*q) (hD : 1 ≤ D) (hY : 0 ≤ Ymax)
    (hy : ∀ i ∈ Y.outcomes, |y i| ≤ Ymax) (hM : Ymax ≤ 2^M*exp (-k))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hx : concentration X x ((1+D)*exp (-k)) (A*exp (-d*k)))
    (hy' : ∀ a : ℕ, concentration Y y (2^(a+1)*exp (-k)) (B*exp (-e*k)*(2*ρ)^a)) :
    (∑ j ∈ range (J+1), ∑ p ∈ (X.prod Y).outcomes, (X.prod Y).wt p *
      increment h P (x p.1+(j:ℝ)*(y p.2/q))) ≤
      (q:ℝ)*(gridCost (2*A*B) Ymax D ρ c Pmax * exp (-(d+e-1)*k)) := by
  have aux : 2*A*B*exp (-k)*exp (-(d+e-1)*k) =
      (A*exp (-d*k)+A*exp (-d*k))*(B*exp (-e*k)) := by
    rw [mul_assoc (2*A*B),← exp_add,
      show -k + -(d+e-1)*k = -d*k + -e*k by ring,exp_add]
    ring

  refine rescaled_grid _ (fun p : ι × κ => x p.1) (fun p => y p.2) _
    (X.prod Y).nonneg (X.prod Y).mass hk hγ hc hq hres hh hP hcap hr hJ hY
    (fun p hp => hy p.2 (mem_product.mp hp).2) hM (by positivity) hρ hl ?_ ?_
  · rw [aux]
    have ht := hy' 0
    rw [pow_zero,mul_one,pow_one] at ht
    exact product_box X Y x y (by positivity)
      (hx.mono le_rfl (le_add_of_nonneg_right (by positivity)))
      (ht.mono (by linarith [exp_pos (-k)]) le_rfl)
  intro a ha
  rw [aux,mul_assoc (_+_)]
  exact product_edge X Y x y q J (by positivity)
    (hx.mono (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le) le_rfl) (hy' a)

end Erdos1110.Local
end

/-! Conditional finite digit laws. Tapes are sampled uniformly. Digit
choices sharing a tape are independent given that tape. Support may
include zero-weight words. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local

structure Reading (θ ι : Type*) where
  s : Finset ι
  w : θ → ι → ℝ
  x : ι → ℝ
  nonneg : ∀ a, ∀ i ∈ s, 0 ≤ w a i
  mass : ∀ a, ∑ i ∈ s, w a i = 1

namespace Reading

variable {θ ι φ κ : Type*}

def conditional (P : Reading θ ι) (a : θ) : GridLaw ι :=
  ⟨P.s,P.w a,P.nonneg a,P.mass a⟩

/-- Two independent wings and a slope. -/
def project (P : Reading θ ι) (Q : Reading φ κ) (S : ℝ) :
    Reading (θ × φ) (ι × κ) where
  s := P.s ×ˢ Q.s
  w a i := P.w a.1 i.1 * Q.w a.2 i.2
  x i := P.x i.1 + S*Q.x i.2
  nonneg a := ((P.conditional a.1).prod (Q.conditional a.2)).nonneg
  mass a := ((P.conditional a.1).prod (Q.conditional a.2)).mass

/-- Appending a suffix permutes its tape labels, separately for each
prefix. -/
def append (P : Reading θ ι) (Q : Reading φ κ) (σ : ι → φ ≃ φ) (B : ℝ) :
    Reading (θ × φ) (ι × κ) where
  s := P.s ×ˢ Q.s
  w a i := P.w a.1 i.1 * Q.w (σ i.1 a.2) i.2
  x i := P.x i.1 + B*Q.x i.2
  nonneg a i hi := mul_nonneg (P.nonneg _ _ (mem_product.mp hi).1)
    (Q.nonneg _ _ (mem_product.mp hi).2)
  mass a := by
    rw [sum_product]
    simp only [← mul_sum,Q.mass,mul_one,P.mass]

variable [Fintype θ] [Nonempty θ] [Fintype φ] [Nonempty φ]
variable (P : Reading θ ι) (Q : Reading φ κ)

def tape (θ : Type*) [Fintype θ] [Nonempty θ] : GridLaw θ :=
  GridLaw.uniform univ univ_nonempty

def pairs : GridLaw (θ × ι × ι) where
  outcomes := univ ×ˢ (P.s ×ˢ P.s)
  wt p := (tape θ).wt p.1 * (P.w p.1 p.2.1 * P.w p.1 p.2.2)
  nonneg p hp := by
    obtain ⟨h,hu⟩ := mem_product.mp hp
    exact mul_nonneg ((tape θ).nonneg _ h)
      (mul_nonneg (P.nonneg _ _ (mem_product.mp hu).1) (P.nonneg _ _ (mem_product.mp hu).2))
  mass := by
    simp only [sum_product,← mul_sum,P.mass,mul_one]
    exact (tape θ).mass

def diff (p : θ × ι × ι) := P.x p.2.1 - P.x p.2.2

def energy (K : ℝ → ℝ) : ℝ := ∑ a, (tape θ).wt a * form K P.s P.x (P.w a)

theorem energy_pairs (K : ℝ → ℝ) :
    P.energy K = ∑ p ∈ P.pairs.outcomes, P.pairs.wt p * K (P.diff p) := by
  simp only [energy,pairs,diff,form,sum_product,mul_sum,mul_assoc]

theorem increment_nonnegative {h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    0 ≤ P.energy (increment h n) :=
  sum_nonneg fun _ ha => mul_nonneg ((tape θ).nonneg _ ha) (increment_psd _ _ _ hh hn)

theorem energy_nonnegative (h : ℝ) : 0 ≤ P.energy (triangle h) :=
  sum_nonneg fun _ ha => mul_nonneg ((tape θ).nonneg _ ha) (triangle_psd _ _ _ _)

theorem energy_cap {h : ℝ} (hh : 0 < h) : P.energy (triangle h) ≤ 1/h := by
  rw [energy_pairs]
  calc
    _ ≤ ∑ p ∈ P.pairs.outcomes, P.pairs.wt p * (1/h) := sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (triangle_cap hh _) (P.pairs.nonneg _ hp)
    _ = _ := by rw [← sum_mul,P.pairs.mass,one_mul]

theorem tape_prod (a : θ) (b : φ) :
    (tape (θ × φ)).wt (a,b) = (tape θ).wt a * (tape φ).wt b := by
  simp only [tape,GridLaw.uniform,card_univ,Fintype.card_prod,Nat.cast_mul,mul_inv]

theorem project_energy (S : ℝ) (K : ℝ → ℝ) :
    (P.project Q S).energy K =
    ∑ p ∈ (P.pairs.prod Q.pairs).outcomes, (P.pairs.prod Q.pairs).wt p *
      K (P.diff p.1 + S*Q.diff p.2) := by
  simp only [energy,project,form,GridLaw.prod,pairs,diff,Fintype.sum_prod_type,
    sum_product,tape_prod,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s:=univ) (t:=P.s)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_comm (s:=Q.s) (t:=P.s)]
  rw [sum_comm (s:=univ) (t:=P.s)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [show P.x i + S*Q.x k - (P.x j + S*Q.x l) =
    P.x i - P.x j + S*(Q.x k-Q.x l) by ring]
  ring

theorem diff_concentration {r A : ℝ}
    (h : ∀ a, concentration (P.conditional a) P.x r A) :
    concentration P.pairs P.diff r A := by
  intro c
  simp only [pairs,diff,sum_product]
  calc
    _ ≤ ∑ a, (tape θ).wt a * A := by
      refine sum_le_sum fun a ha => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ P.s, (tape θ).wt a * (A * P.w a j) := by
          refine sum_le_sum fun j hj => ?_
          have hi := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h a (P.x j+c)) (P.nonneg a j hj))
            ((tape θ).nonneg _ ha)
          simpa only [conditional,sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero,
            sub_add_eq_sub_sub] using! hi
        _ = _ := by rw [← mul_sum,← mul_sum,P.mass,mul_one]
    _ = _ := by rw [← sum_mul,show ∑ a, (tape θ).wt a = 1 from (tape θ).mass,one_mul]

end Reading
end Erdos1110.Local
end

/-! Fine energies through a single cut. Each prefix acts by a
permutation on the common suffix tape. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Reading

variable {θ ι φ κ : Type*} [Fintype θ] [Nonempty θ] [Fintype φ] [Nonempty φ]
variable (P : Reading θ ι) (Q : Reading φ κ)
variable (σ : ι → φ ≃ φ) (B : ℝ)

def atCut (a : θ) (K : ℝ → ℝ) :=
  collision K P.s (P.w a) univ (tape φ).wt Q.s (fun i _ j => P.x i+B*Q.x j)
    (fun i b j => Q.w (σ i b) j)

theorem append_eq (K : ℝ → ℝ) :
    (P.append Q σ B).energy K = ∑ a, (tape θ).wt a * P.atCut Q σ B a K := by
  simp only [atCut,collision_eq,energy,append,Fintype.sum_prod_type,tape_prod,mul_sum,mul_assoc]

omit [Fintype θ] [Nonempty θ] in
/-- A diagonal average does not depend on the prefix. -/
theorem diagonal (hB : 0 < B) (i : ι) (h : ℝ) (p : ℕ) :
    (∑ b, (tape φ).wt b * form (increment (B*h) p) Q.s
      (fun j => P.x i+B*Q.x j) (Q.w (σ i b))) =
      Q.energy (increment h p) / B := by
  simp only [rescale_increment Q.s Q.x _ hB, ← mul_div_assoc, ← sum_div]
  unfold energy
  exact congrArg (· / B) (Fintype.sum_equiv (σ i) _ _ fun _ => rfl)

theorem append_step_aux {h T : ℝ} {p q L : ℕ}
    (hB : 0 < B) (hh : 0 < h) (hp : 0 < p) (hq : 0 < q) (hL : 0 < L)
    (hbound : ∀ j ∈ Q.s, |Q.x j| ≤ T)
    (hfit : 4*T + p*h ≤ L*(p*h)/2) :
    (P.append Q σ B).energy (triangle (q*(B*h))) ≤
      (1 + 2*(L*(p*h))*Q.energy (increment h p)) *
      (P.append Q σ B).energy (triangle (p*(B*h))) := by
  rw [append_eq,append_eq,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_left_comm _ ((tape θ).wt a)]
  have he : 2*(L*(p*(B*h)))*(Q.energy (increment h p)/B) =
      2*(L*(p*h))*Q.energy (increment h p) := by field_simp
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ ((tape θ).nonneg _ ha)
  unfold atCut
  refine relative_step (P.nonneg a) (tape φ).nonneg (tape φ).mass
    (fun i _ b _ => Q.nonneg (σ i b)) (fun i _ b _ => Q.mass (σ i b))
    (div_nonneg (Q.increment_nonnegative hh hp) hB.le) (mul_pos hB hh) hp hq hL
    (r:=B*T) ?_ P.x ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hfit hB.le]
  · intro i _ b _ j hj
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left (hbound _ hj) hB.le
  · exact fun i _ => (P.diagonal Q σ B hB i h p).le

theorem append_step {h T : ℝ} {p q : ℕ}
    (hB : 0 < B) (hh : 0 < h) (hp : 0 < p) (hq : 0 < q)
    (hT : 0 ≤ T) (hbound : ∀ j ∈ Q.s, |Q.x j| ≤ T) (hr : p*h ≤ 1) :
    (P.append Q σ B).energy (triangle (q*(B*h))) ≤
      (1 + 2*(8*T+3)*Q.energy (increment h p)) *
      (P.append Q σ B).energy (triangle (p*(B*h))) := by
  have hph : 0 < p*h := by positivity
  let L := ⌈2*(4*T+p*h)/(p*h)⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hfit : 4*T + p*h ≤ L*(p*h)/2 := by
    have he : 2*(4*T+p*h)/(p*h) ≤ L := Nat.le_ceil _
    linarith [(div_le_iff₀ hph).mp he]
  have hsmall : (L:ℝ)*(p*h) ≤ 8*T+3 := by
    have he : (L:ℝ) < 2*(4*T+p*h)/(p*h) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hc := mul_lt_mul_of_pos_right he hph
    rw [add_mul,div_mul_cancel₀ _ hph.ne'] at hc
    linarith
  refine (P.append_step_aux Q σ B hB hh hp hq hL hbound hfit).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num))
      (Q.increment_nonnegative hh hp))) ((P.append Q σ B).energy_nonnegative _)

end Erdos1110.Local.Reading
end

/-! Renaming tape labels and words leaves every collision energy unchanged.
This lets us regroup the two cuts as one projected prefix and one
projected suffix. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Reading

variable {θ φ ψ χ ι κ σ τ : Type*}

structure Rename (P : Reading θ ι) (Q : Reading φ κ) where
  labels : θ ≃ φ
  words : ι ≃ κ
  support : ∀ i, i ∈ P.s ↔ words i ∈ Q.s
  prob : ∀ a i, i ∈ P.s → P.w a i = Q.w (labels a) (words i)
  read : ∀ i, i ∈ P.s → P.x i = Q.x (words i)

variable {P : Reading θ ι} {Q : Reading φ κ} {R : Reading ψ σ} {T : Reading χ τ}

def Rename.trans (a : Rename P Q) (b : Rename Q R) : Rename P R where
  labels := a.labels.trans b.labels
  words := a.words.trans b.words
  support i := (a.support i).trans (b.support _)
  prob c i hi := (a.prob c i hi).trans (b.prob _ _ ((a.support i).mp hi))
  read i hi := (a.read i hi).trans (b.read _ ((a.support i).mp hi))

def Rename.project (a : Rename P Q) (b : Rename R T) (S : ℝ) :
    Rename (P.project R S) (Q.project T S) where
  labels := a.labels.prodCongr b.labels
  words := a.words.prodCongr b.words
  support i := by
    simp only [Reading.project,Equiv.prodCongr_apply,mem_product,a.support,b.support]
    rfl
  prob c i hi := by
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact congrArg₂ (· * ·) (a.prob c.1 _ hx) (b.prob c.2 _ hy)
  read i hi := by
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact congrArg₂ (· + ·) (a.read _ hx) (congrArg (S * ·) (b.read _ hy))

/-- Projecting after cuts simply changes the order of four finite
coordinates, provided the new slope compensates for the two scales. -/
def commute (P : Reading θ ι) (Q : Reading φ κ) (R : Reading ψ σ) (T : Reading χ τ)
    (u : ι → φ ≃ φ) (v : σ → χ ≃ χ) {B C S S' : ℝ} (hs : B*S'=S*C) :
    Rename ((P.append Q u B).project (R.append T v C) S)
      ((P.project R S).append (Q.project T S') (fun i => (u i.1).prodCongr (v i.2)) B) where
  labels := Equiv.prodProdProdComm _ _ _ _
  words := Equiv.prodProdProdComm _ _ _ _
  support i := by
    change i ∈ (P.s ×ˢ Q.s) ×ˢ (R.s ×ˢ T.s) ↔
      ((i.1.1,i.2.1),(i.1.2,i.2.2)) ∈ (P.s ×ˢ R.s) ×ˢ (Q.s ×ˢ T.s)
    simp only [mem_product]
    tauto
  prob a i _ := mul_mul_mul_comm _ _ _ _
  read i _ := by
    change P.x i.1.1 + B*Q.x i.1.2 + S*(R.x i.2.1+C*T.x i.2.2) =
      P.x i.1.1 + S*R.x i.2.1 + B*(Q.x i.1.2+S'*T.x i.2.2)
    rw [mul_add S,mul_add B,← mul_assoc B S',hs]
    ring

theorem Rename.form_eq (a : Rename P Q) (t : θ) (K : ℝ → ℝ) :
    form K P.s P.x (P.w t) = form K Q.s Q.x (Q.w (a.labels t)) := by
  unfold form
  refine sum_equiv a.words a.support fun i hi => sum_equiv a.words a.support fun j hj => ?_
  rw [a.prob _ _ hi,a.prob _ _ hj,a.read _ hi,a.read _ hj]

theorem Rename.energy_eq [Fintype θ] [Nonempty θ] [Fintype φ] [Nonempty φ]
    (a : Rename P Q) (K : ℝ → ℝ) : P.energy K = Q.energy K := by
  refine Fintype.sum_equiv a.labels _ _ fun t => ?_
  rw [a.form_eq]
  simp only [tape,GridLaw.uniform,card_univ,Fintype.card_congr a.labels]

theorem Rename.concentration
    (a : Rename P Q) {r A : ℝ}
    (h : ∀ b, Local.concentration (Q.conditional b) Q.x r A) :
    ∀ b, Local.concentration (P.conditional b) P.x r A := by
  intro b c
  refine le_trans (le_of_eq ?_) (h (a.labels b) c)
  simp only [conditional]
  refine sum_equiv a.words a.support fun i hi => ?_
  rw [a.prob _ _ hi,a.read _ hi]

theorem append_concentration (P : Reading θ ι) (Q : Reading φ κ) (u : ι → φ ≃ φ)
    {B T r A : ℝ} (hB : 0 ≤ B) (ht : ∀ j ∈ Q.s, |Q.x j| ≤ T)
    (h : ∀ a, concentration (P.conditional a) P.x (r+B*T) A) :
    ∀ a, concentration ((P.append Q u B).conditional a) (P.append Q u B).x r A := by
  intro a c
  simp only [conditional,append,sum_product]
  refine le_trans ?_ (h a.1 c)
  simp only [conditional]
  refine sum_le_sum fun i hi => ?_
  by_cases hi' : |P.x i-c| ≤ r+B*T
  · rw [ite_eq_left hi']
    calc
      _ ≤ ∑ j ∈ Q.s, P.w a.1 i * Q.w (u i a.2) j := by
        refine sum_le_sum fun j hj => ?_
        have bound (b : Prop) [Decidable b] {x : ℝ} (hx : 0 ≤ x) :
            (if b then x else 0) ≤ x := by
          split
          · exact le_rfl
          exact hx
        exact bound (|(P.append Q u B).x (i,j) - c| ≤ r)
          (mul_nonneg (P.nonneg _ _ hi) (Q.nonneg _ _ hj))
      _ = _ := by rw [← mul_sum,Q.mass,mul_one]
  rw [ite_eq_right hi']
  refine sum_nonpos fun j hj => ?_
  apply le_of_eq
  apply ite_eq_right
  intro hc
  apply hi'
  rw [show P.x i-c = P.x i + B*Q.x j-c-B*Q.x j by ring]
  refine (abs_sub _ _).trans (add_le_add hc ?_)
  rw [abs_mul,abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_left (ht _ hj) hB

end Erdos1110.Local.Reading
end

/-! Dropping the suffix beyond a fixed drift and rounding the slope
both move each atom by a controlled amount. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Reading

variable {θ φ ι κ : Type*} [Fintype θ] [Nonempty θ] [Fintype φ] [Nonempty φ]
variable (P : Reading θ ι) (Q : Reading φ κ) (σ : ι → φ ≃ φ)

theorem append_zero (K : ℝ → ℝ) : (P.append Q σ 0).energy K = P.energy K := by
  have he (a : θ) (b : φ) :
      form K (P.append Q σ 0).s (P.append Q σ 0).x ((P.append Q σ 0).w (a,b)) =
        form K P.s P.x (P.w a) := by
    simp only [form,append,zero_mul,add_zero,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=Q.s) (t:=P.s)]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = (∑ k ∈ Q.s, Q.w (σ i b) k) * (∑ l ∈ Q.s, Q.w (σ j b) l) *
          (P.w a i * P.w a j * K (P.x i-P.x j)) := by
        rw [sum_mul_sum]
        simp only [sum_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Q.mass,Q.mass,one_mul,one_mul]
  simp only [energy,Fintype.sum_prod_type,tape_prod,he,← sum_mul,← mul_sum,
    show ∑ b, (tape φ).wt b = 1 from (tape φ).mass,mul_one]

def withRead (x : ι → ℝ) : Reading θ ι := { P with x := x }

theorem energy_move (x : ι → ℝ) {k h γ E Pmax : ℝ} {q p : ℕ}
    (hk : 0 ≤ k) (hγ : γ ≤ 1) (hq : 0 < q) (hres : exp (4*k) ≤ q)
    (hh : 0 < h) (hp : 0 < p) (hcap : (p:ℝ) ≤ Pmax) (hr : exp (-k) = p*h)
    (hE : 0 ≤ E) (he : ∀ i ∈ P.s, |P.x i-x i| ≤ E*(exp (-(3*k))+1/q)) :
    P.energy (increment h p) ≤
      (P.withRead x).energy (increment h p) + moveCost (2*E) 1 Pmax * exp (-γ*k) := by
  rw [energy_pairs,energy_pairs]
  refine rescaled_move P.pairs.outcomes P.diff (P.withRead x).diff P.pairs.wt
    P.pairs.nonneg P.pairs.mass hk hγ zero_lt_one hq (by simpa only [one_mul] using hres)
    hh hp hcap hr (by positivity) ?_

  intro a ha
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_product.mp ha).2
  simp only [diff,withRead]
  rw [sub_sub_sub_comm, mul_assoc (2:ℝ),two_mul]
  exact (abs_sub _ _).trans (add_le_add (he _ hi) (he _ hj))

theorem atom_close {B C S S' T U D t q x y v w : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hD : 0 ≤ D) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hB : |B| ≤ t) (hC : |C| ≤ t) (hS : |S| ≤ D) (hS' : |S-S'| ≤ q)
    (hy : |y| ≤ U) (hv : |v| ≤ T) (hw : |w| ≤ U) :
    |x+B*v+S*(y+C*w)-(x+S'*y)| ≤ (T+U+D*U)*(t+q) := by
  rw [show x+B*v+S*(y+C*w)-(x+S'*y) = B*v+(S-S')*y+S*C*w by ring]
  calc
    _ ≤ |B*v|+|(S-S')*y|+|S*C*w| := (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ t*T+q*U+D*t*U := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul hB hv (abs_nonneg _) ht)
        (mul_le_mul hS' hy (abs_nonneg _) hq))
        (mul_le_mul (mul_le_mul hS hC (abs_nonneg _) hD) hw (abs_nonneg _) (mul_nonneg hD ht))
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD hU) hq]

end Erdos1110.Local.Reading
end

end LocalRate
