module

public import Erdos1110.Profiles
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section LocalGrid

/-! Finite difference estimates for the local squared Fourier mask. -/
open Finset

namespace Erdos1110.Local

private theorem variation_aux (f : ℕ → ℂ) {i j n : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ‖f j - f i‖ ≤ ∑ k ∈ range n, ‖f (k+1) - f k‖ := by
  have hsum : ∑ k ∈ Ico i j, (f (k+1) - f k) = f j - f i := by
    rw [sum_Ico_eq_sub _ hij, sum_range_sub f j, sum_range_sub f i]
    ring
  rw [← hsum]
  refine (norm_sum_le _ _).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => norm_nonneg _)
  exact fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hj)

theorem variation (f : ℕ → ℂ) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ‖f i‖ ≤ ‖f j‖ + ∑ k ∈ range n, ‖f (k+1) - f k‖ := by
  rw [add_comm, ← sub_le_iff_le_add]
  refine (norm_sub_norm_le (f i) (f j)).trans ?_
  rcases le_total i j with hij | hij
  · rw [norm_sub_rev]
    exact variation_aux f hij hj
  exact variation_aux f hij hi

/-- The final outgoing difference may be included. Its inclusion leaves a
single consecutive grid after summing over cells. -/
theorem cell_grid (f : ℕ → ℂ) {i n : ℕ} (hi : i ≤ n) :
    (n:ℝ)*‖f i‖^2 ≤ 2 * (∑ j ∈ range n, ‖f j‖^2) +
      2*(n:ℝ)^2 * ∑ j ∈ range n, ‖f (j+1) - f j‖^2 := by
  let d (k : ℕ) := ‖f (k+1) - f k‖
  have hcs : (∑ k ∈ range n, d k)^2 ≤ (n:ℝ) * ∑ k ∈ range n, (d k)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) d
  have hpoint (j : ℕ) (hj : j ∈ range n) :
      ‖f i‖^2 ≤ 2*‖f j‖^2 + 2*((n:ℝ)* ∑ k ∈ range n, (d k)^2) := by
    have hv : ‖f i‖ ≤ ‖f j‖ + ∑ k ∈ range n, d k :=
      variation f hi (Nat.le_of_lt (mem_range.mp hj))
    have hsq := pow_le_pow_left₀ (norm_nonneg (f i)) hv 2
    nlinarith [sq_nonneg (‖f j‖ - ∑ k ∈ range n, d k)]
  have ht := sum_le_sum hpoint
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib, ← mul_sum,sum_const,card_range,
    nsmul_eq_mul] at ht
  change _ ≤ 2 * (∑ j ∈ range n, ‖f j‖^2) + 2*(n:ℝ)^2 * ∑ j ∈ range n, (d j)^2
  exact ht.trans_eq (by ring)

theorem sum_blocks (n m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range m, ∑ j ∈ range n, f (b*n+j)) = ∑ z ∈ range (m*n), f z := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

theorem block_grid (f : ℕ → ℂ) {n m : ℕ} (i : ℕ → ℕ) (hi : ∀ b ∈ range m, i b ≤ n) :
    (n:ℝ)*(∑ b ∈ range m, ‖f (b*n+i b)‖^2) ≤
      2*(∑ j ∈ range (m*n), ‖f j‖^2) +
      2*(n:ℝ)^2 * ∑ j ∈ range (m*n), ‖f (j+1)-f j‖^2 := by
  rw [← sum_blocks n m (fun j => ‖f j‖^2),
    ← sum_blocks n m (fun j => ‖f (j+1)-f j‖^2),
    mul_sum, mul_sum (range m), mul_sum (range m), ← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  simpa only [Nat.add_assoc] using cell_grid (fun j => f (b*n+j)) (hi b hb)

/-- Local estimate on the exponential, applied only on a very fine grid. -/
theorem exp_close {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖u‖ ≤ 2 * ‖Complex.exp u - 1‖ ∧ ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := by
  have hu' : ‖u‖ ≤ 1 := by linarith
  refine ⟨?_,Complex.norm_exp_sub_one_le hu'⟩
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hu'
  have h₂ := norm_sub_norm_le u (Complex.exp u - 1)
  rw [norm_sub_rev u (Complex.exp u - 1)] at h₂
  nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg u)]

/-- A geometric sum without the exceptional zero-frequency quotient.
In applications, `v` is the difference of the two angular velocities. -/
theorem geometric_grid {v N : ℝ} (hN : 0 < N) (hv : |v| ≤ N/2) (J : ℕ) :
    (1+|v|) * ‖∑ j ∈ range J, Complex.exp (((v/N:ℝ):ℂ) * Complex.I)^j‖ ≤
      J + 4*N := by
  let z := Complex.exp (((v/N:ℝ):ℂ) * Complex.I)
  let S := ∑ j ∈ range J, z^j
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ht : ‖S‖ ≤ (J:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow,hz]
  have hq : ‖(((v/N:ℝ):ℂ) * Complex.I)‖ = |v|/N := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN,
      Complex.norm_I,mul_one]
  have ha : |v| ≤ 2*‖z-1‖*N := by
    have hd : ‖(((v/N:ℝ):ℂ) * Complex.I)‖ ≤ 1/2 := by
      rw [hq,div_le_iff₀ hN]
      linarith
    have he := (exp_close hd).1
    rw [hq] at he
    exact (div_le_iff₀ hN).mp he
  have hs : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, show S*(z-1)=z^J-1 from geom_sum_mul z J]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,hz,one_pow,norm_one]
    norm_num
  change (1+|v|)*‖S‖ ≤ (J:ℝ)+4*N
  calc
    _ ≤ ‖S‖ + (2*‖z-1‖*N)*‖S‖ := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    _ = ‖S‖ + (‖S‖ * ‖z-1‖)*(2*N) := by ring
    _ ≤ (J:ℝ)+2*(2*N) := add_le_add ht (mul_le_mul_of_nonneg_right hs (by positivity))
    _ = _ := by ring

end Erdos1110.Local

end LocalGrid

section LocalWaves

/-! Conditional finite Fourier sums and the first-difference energy.
The DFT variable labels the two roots via CRT. -/
noncomputable section
open Finset ZMod
open scoped ComplexConjugate

namespace Erdos1110.Local
variable {ι : Type*}

def wave (s : Finset ι) (z c : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, c i * (z i)^j

def weightSum (s : Finset ι) (w : ι → ℝ) (b : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * b i j

theorem wave_sum (s : Finset ι) (z c : ι → ℂ) (w : ι → ℝ) (b : ι → ι → ℝ)
    (J : ℕ) (hc : ∀ i ∈ s, ‖c i‖ ≤ w i)
    (hb : ∀ i ∈ s, ∀ j ∈ s, ‖∑ k ∈ range J, (z i * conj (z j))^k‖ ≤ b i j) :
    (∑ k ∈ range J, ‖wave s z c k‖^2) ≤ weightSum s w b := by
  have he : ((∑ k ∈ range J, ‖wave s z c k‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * ∑ k ∈ range J, (z i * conj (z j))^k := by
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      wave,map_sum,map_mul,map_pow]
    simp only [sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm (s:=range J)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=range J)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  calc
    _ = ‖((∑ k ∈ range J, ‖wave s z c k‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
    _ ≤ _ := by
      rw [he]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul (mul_le_mul (hc i hi) (hc j hj) (norm_nonneg _)
        ((norm_nonneg _).trans (hc i hi))) (hb i hi j hj) (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans (hc i hi)) ((norm_nonneg _).trans (hc j hj)))

theorem difference_wave (s : Finset ι) (z c : ι → ℂ) (k : ℕ) :
    wave s z c (k+1) - wave s z c k =
      wave s z (fun i => c i * (z i - 1)) k := by
  unfold wave
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem weightSum_scale (s : Finset ι) (w : ι → ℝ) (b : ι → ι → ℝ) (C : ℝ) :
    weightSum s (fun i => w i * C) b = C^2 * weightSum s w b := by
  unfold weightSum
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem wave_both (s : Finset ι) (z c : ι → ℂ) (w : ι → ℝ) (b : ι → ι → ℝ)
    (J : ℕ) (hc : ∀ i ∈ s, ‖c i‖ ≤ w i)
    (hb : ∀ i ∈ s, ∀ j ∈ s, ‖∑ k ∈ range J, (z i * conj (z j))^k‖ ≤ b i j)
    {C : ℝ} (hz : ∀ i ∈ s, ‖z i - 1‖ ≤ C) (n : ℕ) :
    (∑ k ∈ range J, ‖wave s z c k‖^2) +
      (n:ℝ)^2 * (∑ k ∈ range J, ‖wave s z c (k+1) - wave s z c k‖^2) ≤
    (1+((n:ℝ)*C)^2)*weightSum s w b := by
  have hc' (i : ι) (hi : i ∈ s) :
      ‖c i * (z i - 1)‖ ≤ w i*C := by
    rw [norm_mul]
    exact mul_le_mul (hc i hi) (hz i hi) (norm_nonneg _) ((norm_nonneg _).trans (hc _ hi))
  simp only [difference_wave]
  refine (add_le_add (wave_sum _ _ _ _ _ _ hc hb)
    (mul_le_mul_of_nonneg_left (wave_sum _ _ _ _ _ _ hc' hb) (sq_nonneg (n:ℝ)))).trans_eq ?_
  rw [weightSum_scale]
  ring

variable {R : ℕ} [NeZero R]

def roots (f : ℕ → ZMod R → ℂ) (a : ZMod R) (j : ℕ) : ℂ :=
  dft (f j) a / R

private theorem roots_parseval (f : ℕ → ZMod R → ℂ) (j : ℕ) :
    R * (∑ a : ZMod R, ‖roots f a j‖^2) = ∑ l : ZMod R, ‖f j l‖^2 := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  simp only [roots,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div,
    fourierEnergy]
  field_simp

private theorem roots_diff_parseval (f : ℕ → ZMod R → ℂ) (j : ℕ) :
    R * (∑ a : ZMod R, ‖roots f a (j+1)-roots f a j‖^2) =
      ∑ l : ZMod R, ‖f (j+1) l - f j l‖^2 := by
  simpa only [roots,← sub_div,map_sub,Pi.sub_apply] using
    roots_parseval (fun k => f (k+1)-f k) j

theorem roots_grid (f : ℕ → ZMod R → ℂ) (m n : ℕ)
    (choice : ZMod R → ℕ → ℕ) (hchoice : ∀ a, ∀ i ∈ range m, choice a i ≤ n)
    (B : ZMod R → ℝ)
    (hb : ∀ l : ZMod R, (∑ j ∈ range (m*n), ‖f j l‖^2) +
      (n:ℝ)^2 * (∑ j ∈ range (m*n), ‖f (j+1) l - f j l‖^2) ≤ B l) :
    (R:ℝ)*n * (∑ a : ZMod R, ∑ i ∈ range m, ‖roots f a (i*n+choice a i)‖^2) ≤
      2 * ∑ l, B l := by
  have hall := sum_le_sum (s:=univ)
    (fun a _ => block_grid (roots f a) (choice a) (hchoice a))
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hall
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hall (Nat.cast_nonneg R)).trans ?_
  rw [sum_comm (s:=univ), sum_comm (s:=univ) (t:=range (m*n)),mul_add,
    mul_left_comm (R:ℝ) 2, mul_left_comm (R:ℝ) (2*(n:ℝ)^2)]
  have h₁ := sum_congr (s₁:=range (m*n)) rfl (fun j _ => roots_parseval f j)
  have h₂ := sum_congr (s₁:=range (m*n)) rfl (fun j _ => roots_diff_parseval f j)
  rw [← mul_sum] at h₁ h₂
  rw [h₁,h₂,sum_comm (s:=range (m*n)),sum_comm (s:=range (m*n)) (t:=univ)]
  have h := sum_le_sum (s:=univ) fun l _ => hb l
  rw [sum_add_distrib,← mul_sum] at h
  linarith

end Erdos1110.Local

end
end LocalWaves

section LocalSampling

/-! Finite sampling of one block of normalised masks. All frequencies are
angular frequencies, so the usual factor of 2π is included in v. -/
noncomputable section
open Finset ZMod
open scoped ComplexConjugate
namespace Erdos1110.Local

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_diff (x y : ℝ) : phase x * conj (phase y) = phase (x-y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_sub]
  congr 1
  ring

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem phase_pow (x : ℝ) (j : ℕ) : phase ((j:ℝ)*x) = phase x ^ j := by
  rw [phase,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]
  rfl

theorem phase_close {x : ℝ} (hx : |x| ≤ 1/2) : ‖phase x - 1‖ ≤ 2*|x| := by
  have he : ‖(x:ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  rw [← he]
  exact (exp_close (by rwa [he])).2

theorem phases_close {x y η : ℝ} (hxy : |x-y| ≤ η) (hη : η ≤ 1/2) :
    ‖phase x-phase y‖ ≤ 2*η := by
  have he : phase x-phase y = phase y * (phase (x-y)-1) := by
    rw [mul_sub,mul_one, ← phase_add, add_sub_cancel]
  rw [he,norm_mul,norm_phase,one_mul]
  exact (phase_close (hxy.trans hη)).trans
    (mul_le_mul_of_nonneg_left hxy (by norm_num))

variable {ι : Type*} {R : ℕ} [NeZero R]

def packet (s : Finset ι) (v : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, c i * phase (v i*t)

def sampledMask (s : Finset ι) (v : ZMod R → ι → ℝ) (c : ZMod R → ι → ℂ)
    (a : ZMod R) (t : ℝ) : ℂ :=
  dft (fun l => packet s (v l) (c l) t) a / R

def sampledWeight (s : Finset ι) (w v : ι → ℝ) : ℝ :=
  weightSum s w (fun i j => 1/(1+|v i - v j|))

private theorem roots_cap (f : ZMod R → ℂ) (a : ZMod R) {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖dft f a / R‖ ≤ B := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne R))
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hR]
  refine (dftNormBound f a).trans ((sum_le_sum fun j _ => h j).trans_eq ?_)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

private theorem round_packet (s : Finset ι) (v w : ι → ℝ) (c : ι → ℂ)
    {N V t : ℝ} (hN : 0 < N) (hV : V/N ≤ 1/2) (hv : ∀ i ∈ s, |v i| ≤ V)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    {k : ℕ} (hk : |N*t-k| ≤ 1) :
    ‖packet s v c t - wave s (fun i => phase (v i/N)) c k‖ ≤ 2*(V/N) := by
  have he (i : ι) (hi : i ∈ s) : |v i*t-(k:ℝ)*(v i/N)| ≤ V/N := by
    rw [show v i*t-(k:ℝ)*(v i/N) = v i * (N*t-k) / N by field_simp,
      abs_div, abs_of_pos hN,abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) hk).trans (hv i hi)) hN.le
  rw [packet,wave, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, w i * (2*(V/N)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← phase_pow, ← mul_sub,norm_mul]
      exact mul_le_mul (hc i hi) (phases_close (he i hi) hV) (norm_nonneg _)
        ((norm_nonneg _).trans (hc i hi))
    _ = _ := by rw [← sum_mul,hw,one_mul]

private theorem packet_weight (s : Finset ι) (v w : ι → ℝ) (c : ι → ℂ)
    (J n : ℕ) {N V : ℝ} (hN : 0 < N) (hV : 4*V ≤ N) (hv : ∀ i ∈ s, |v i| ≤ V)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ w i) :
    let f := wave s (fun i => phase (v i/N)) c
    (∑ k ∈ range J, ‖f k‖^2) +
      (n:ℝ)^2 * (∑ k ∈ range J, ‖f (k+1) - f k‖^2) ≤
      (1+((n:ℝ)*(2*(V/N)))^2) * ((J:ℝ)+4*N) * sampledWeight s w v := by
  let z (i : ι) := phase (v i/N)
  let b (i j : ι) := ((J:ℝ)+4*N)/(1+|v i-v j|)
  have hb (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖∑ k ∈ range J, (z i * conj (z j))^k‖ ≤ b i j := by
    have hij : |v i-v j| ≤ N/2 := (abs_sub _ _).trans (by linarith [hv i hi,hv j hj])
    simp only [z,phase_diff, ← sub_div]
    unfold b
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact geometric_grid hN hij J
  have hz (i : ι) (hi : i ∈ s) : ‖z i-1‖ ≤ 2*(V/N) := by
    have hx : |v i/N| ≤ V/N := by
      rw [abs_div,abs_of_pos hN]
      exact div_le_div_of_nonneg_right (hv i hi) hN.le
    exact (phase_close (hx.trans (by rw [div_le_iff₀ hN]; linarith))).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
  have he : weightSum s w b = ((J:ℝ)+4*N) * sampledWeight s w v := by
    unfold sampledWeight weightSum b
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  refine (wave_both s z c w b J hc hb hz n).trans_eq ?_
  rw [he,mul_assoc]

/-- Round independently in each cell and for each root. -/
private theorem round_in_cell {u : ℝ} {n b : ℕ} (h : ((b*n:ℕ):ℝ) ≤ u)
    (h' : u ≤ ((b*n+n:ℕ):ℝ)) :
    ∃ i : ℕ, i ≤ n ∧ |u-((b*n+i:ℕ):ℝ)| ≤ 1 := by
  let t := u - ((b*n:ℕ):ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have hl := Nat.floor_le ht
  have hu := Nat.lt_floor_add_one t
  rw [Nat.cast_add] at h'
  refine ⟨⌊t⌋₊,(Nat.cast_le (α:=ℝ)).mp (hl.trans (by unfold t; linarith)),?_⟩
  rw [Nat.cast_add, abs_le]
  unfold t at *
  constructor <;> linarith

/-- Simultaneous discrete sampling bound for an arbitrary point in each
cell for every root. The choice of the fine mesh n is entirely free. -/
theorem sample_cells (s : Finset ι) (v w : ZMod R → ι → ℝ) (c : ZMod R → ι → ℂ)
    (m n : ℕ) {N V : ℝ} (hN : 0 < N) (hV : 4*V ≤ N)
    (hv : ∀ l, ∀ i ∈ s, |v l i| ≤ V)
    (hc : ∀ l, ∀ i ∈ s, ‖c l i‖ ≤ w l i)
    (hw : ∀ l, ∑ i ∈ s, w l i = 1)
    (t : ZMod R → ℕ → ℝ)
    (ht : ∀ a, ∀ b ∈ range m,
      ((b*n:ℕ):ℝ) ≤ N*t a b ∧ N*t a b ≤ ((b*n+n:ℕ):ℝ)) :
    (R:ℝ)*n * (∑ a : ZMod R, ∑ b ∈ range m, ‖sampledMask s v c a (t a b)‖^2) ≤
       4*(1+((n:ℝ)*(2*(V/N)))^2)*(((m*n:ℕ):ℝ)+4*N) *
         (∑ l, sampledWeight s (w l) (v l)) +
       (R:ℝ)*n*(R*m:ℝ)*(2*(2*(V/N))^2) := by
  classical
  have hchoice (a : ZMod R) (b : ℕ) :
      ∃ i : ℕ, i ≤ n ∧ (b ∈ range m → |N*t a b - ((b*n+i:ℕ):ℝ)| ≤ 1) := by
    by_cases hb : b ∈ range m
    · obtain ⟨i,hi,hh⟩ := round_in_cell (ht a b hb).1 (ht a b hb).2
      exact ⟨i,hi,fun _ => hh⟩
    exact ⟨0,Nat.zero_le _,fun h => (hb h).elim⟩
  choose idx hi hround using hchoice
  let f (k : ℕ) (l : ZMod R) := wave s (fun i => phase (v l i/N)) (c l) k
  let A := (1+((n:ℝ)*(2*(V/N)))^2) * (((m*n:ℕ):ℝ)+4*N)
  have bound := roots_grid f m n idx (fun a b _ => hi a b)
    (fun l => A*sampledWeight s (w l) (v l))
    (fun l => packet_weight s (v l) (w l) (c l) (m*n) n hN hV (hv l) (hc l))
  rw [← mul_sum] at bound
  have hcl (a : ZMod R) (b : ℕ) (hb : b ∈ range m) :
      ‖sampledMask s v c a (t a b) - roots f a (b*n+idx a b)‖ ≤ 2*(V/N) := by
    rw [sampledMask,roots, ← sub_div, ← Pi.sub_apply, ← map_sub]
    exact roots_cap _ a (fun l =>
      round_packet s (v l) (w l) (c l) hN (by rw [div_le_iff₀ hN];linarith)
        (hv l) (hc l) (hw l) (hround a b hb))

  have one (a : ZMod R) (b : ℕ) (hb : b ∈ range m) :
      ‖sampledMask s v c a (t a b)‖^2 ≤
        2*‖roots f a (b*n+idx a b)‖^2 + 2*(2*(V/N))^2 := by
    have hv' := (norm_sub_norm_le _ _).trans (hcl a b hb)
    have hle := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add.mp hv') 2
    nlinarith [sq_nonneg (2*(V/N)-‖roots f a (b*n+idx a b)‖)]
  have sumone := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (one a))
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_range,card_univ,ZMod.card,
    nsmul_eq_mul] at sumone
  refine (mul_le_mul_of_nonneg_left sumone (by positivity : 0 ≤ (R:ℝ)*n)).trans ?_
  unfold A at bound
  linarith

end Erdos1110.Local

end
end LocalSampling

section MaskSamples

/-!
# The packet expansion for two normalised wings

The dft label is the ordinary CRT lift of the two root labels. The
numerator is N times the first reading plus M times the second, so a
single dft produces both root factors. We keep all digits as the index
set and assign zero weight outside the given residue.
-/

namespace Erdos1110
open Finset ZMod
open scoped Real
noncomputable section

namespace Mask

theorem phase_local (v t : ℝ) :
    Local.phase (-(2*π*v)*t) = phase (v*t) := by
  unfold Local.phase phase
  rw [neg_mul,mul_assoc]

end Mask

namespace GridLaw
open Mask

variable {α β : Type*} {n m R M N Q : ℕ}

def amplitude (P : GridLaw α) (X : α → ℕ) (c : α → ℝ) (l : ZMod R) (d : α) : ℂ :=
  (P.fibre X l d : ℂ) * phase (c d)

theorem norm_amplitude (P : GridLaw α) (X : α → ℕ) (c : α → ℝ)
    (l : ZMod R) {d : α} (hd : d ∈ P.outcomes) :
    ‖P.amplitude X c l d‖ = P.fibre X l d := by
  rw [amplitude,norm_mul,norm_phase,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (fibre_nonneg (X := X) l hd)]

theorem sampled_eq [NeZero R] (P : GridLaw α) (X : α → ℕ) (c v : α → ℝ)
    (a : ZMod R) (t : ℝ) :
    Local.sampledMask P.outcomes (fun _ d => -(2*π*v d))
      (P.amplitude X c) a t =
      ∑ d ∈ P.outcomes, (P.wt d : ℂ) *
        phase (c d + v d * t + X d * (a.val / (R:ℝ))) := by
  simp only [Local.sampledMask,dft_apply,Local.packet,smul_eq_mul,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single_of_mem (X d : ZMod R) (mem_univ _)]
  · rw [amplitude,fibre,ite_eq_left rfl,Complex.ofReal_mul,Complex.ofReal_natCast,
      phase_local,phase_add,phase_add,phase_zmod,natCast_zmod_val]
    have hR : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    apply (div_eq_iff hR).mpr
    ring
  · intro l _ hl
    rw [amplitude,fibre,ite_eq_right hl.symm,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero]

theorem score_pair_sample [NeZero M] [NeZero N] (P : GridLaw α) (P' : GridLaw β)
    (X : α → ℕ) (Y : β → ℕ) (a b s u t : ℝ)
    (k : ZMod (M*N)) {i j : ℕ} (hi : (k.val : ZMod M) = i) (hj : (k.val : ZMod N) = j) :
    P.score X M (a+s*t) i * P'.score Y N (b+u*t) j =
      Local.sampledMask (P.prod P').outcomes
        (fun _ d => -(2*π * projection M N X Y s u d))
        ((P.prod P').amplitude (fun d => N * X d.1 + M * Y d.2)
          (projection M N X Y a b)) k t := by
  rw [← P.score_congr X _ hi,← P'.score_congr Y _ hj,score_pair]
  exact (sampled_eq _ _ _ _ k t).symm

def jointNumerator (Q Q' : ℕ) (r r' : ℕ → ℕ)
    (d : (Fin n → ℕ) × (Fin m → ℕ)) : ℕ :=
  Q'^m * numerator r Q d.1 + Q^n * numerator r' Q' d.2

def projected (Q Q' : ℕ) (r r' : ℕ → ℕ) (a b : ℝ)
    (d : (Fin n → ℕ) × (Fin m → ℕ)) : ℝ :=
  projection (Q^n) (Q'^m) (numerator r Q) (numerator r' Q') a b d

namespace Switch

variable {Q' : ℕ} {P : Fin n → GridLaw ℕ} {P' : Fin m → GridLaw ℕ}
  (F : ∀ i, Switch (P i) Q) (G : ∀ i, Switch (P' i) Q')

/-- The independent digits with the bit vector held fixed. -/
def environment (b : (Fin n → Bool) × (Fin m → Bool)) :
    GridLaw ((Fin n → ℕ) × (Fin m → ℕ)) :=
  (GridLaw.pi (fun i => (F i).altered (b.1 i))).prod
    (GridLaw.pi (fun i => (G i).altered (b.2 i)))

variable [NeZero Q] [NeZero Q']

theorem environment_flat {r r' : ℕ → ℕ}
    (hp : ∀ i, (P i).Balanced 1 Q) (hp' : ∀ i, (P' i).Balanced 1 Q')
    (h : ∀ i < n, Nat.Coprime (r i) Q) (h' : ∀ i < m, Nat.Coprime (r' i) Q')
    (hc : Nat.Coprime Q Q') (b : (Fin n → Bool) × (Fin m → Bool)) :
    (environment F G b).Flat (jointNumerator Q Q' r r') (Q^n * Q'^m) :=
  (Flat.word (fun i => (F i).altered_balanced_one (hp i) (b.1 i)) h).pair
    (Flat.word (fun i => (G i).altered_balanced_one (hp' i) (b.2 i)) h') (hc.pow _ _)

/-- A joint product of altered masks is an exact average of sampled packets.
The environment is independent of the real parameter, root and slot. -/
theorem star_pair_sample (r r' : ℕ → ℕ) (a b s u t : ℝ)
    (k : ZMod (Q^n * Q'^m)) {i j : ℕ}
    (hi : (k.val : ZMod (Q^n)) = i) (hj : (k.val : ZMod (Q'^m)) = j) :
    (∏ l : Fin n, (F l).star (((a+s*t+i)*(r l.val:ℝ)) / (Q:ℝ)^(l.val+1))) *
    (∏ l : Fin m, (G l).star (((b+u*t+j)*(r' l.val:ℝ)) / (Q':ℝ)^(l.val+1))) =
      ∑ e ∈ (bits (Fin n) (Fin m)).outcomes, (bits (Fin n) (Fin m)).wt e *
        ‖Local.sampledMask (environment F G e).outcomes
          (fun _ d => -(2*π * projected Q Q' r r' s u d))
          ((environment F G e).amplitude (jointNumerator Q Q' r r')
            (projected Q Q' r r' a b)) k t‖^2 := by
  rw [star_pair_eq F G]

  refine sum_congr rfl fun e _ => ?_
  let L := fun l => (F l).altered (e.1 l)
  let R := fun l => (G l).altered (e.2 l)
  rw [← score_word (Q := Q) L r (a+s*t) i,
    ← score_word (Q := Q') R r' (b+u*t) j]
  exact congrArg (fun z : ℂ => (bits (Fin n) (Fin m)).wt e * ‖z‖^2)
    (score_pair_sample (GridLaw.pi L) (GridLaw.pi R)
      (numerator r Q) (numerator r' Q') a b s u t k hi hj)

end Switch
end GridLaw
end
end Erdos1110

end MaskSamples

section PackingPacket

/-!
The exact finite energy at the packet interface. Each wing uses its
constant digit menu, independently selecting a deletion bit at each step.
The two digit copies appearing in the energy have a common tape residue.
-/

open Finset Erdos1110.Local

namespace Erdos1110.GridLaw.Switch

noncomputable section

variable {P P' : GridLaw ℕ} {Q Q' n m : ℕ}
  (F : Switch P Q) (G : Switch P' Q')

def wordLaw (e : (Fin n → Bool) × (Fin m → Bool)) :=
  environment (fun _ : Fin n => F) (fun _ : Fin m => G) e

variable [NeZero Q] [NeZero Q']

def wordEnergy (r r' : ℕ → ℕ) (X : (Fin n → ℕ) × (Fin m → ℕ) → ℝ) (h : ℝ) :=
  ∑ e ∈ (bits (Fin n) (Fin m)).outcomes, (bits (Fin n) (Fin m)).wt e *
    ((∑ l : ZMod (Q^n * Q'^m), form (triangle h) (wordLaw F G e).outcomes X
      ((wordLaw F G e).fibre (jointNumerator Q Q' r r') l)) / ((Q^n * Q'^m : ℕ):ℝ))

/-- Projection at a fixed final slope in the contracting coordinates. -/
def wordProjection (Q Q' : ℕ) (r r' : ℕ → ℕ) (S : ℝ)
    (d : (Fin n → ℕ) × (Fin m → ℕ)) : ℝ :=
  (numerator r Q d.1 : ℝ) / r n + S * ((numerator r' Q' d.2 : ℝ) / r' m)

end

end Erdos1110.GridLaw.Switch

end PackingPacket

section LocalPair

/-! On common tape labels a physical frequency pair is exactly the
independent product of the two conditioned readings. -/
noncomputable section
open Finset Real Erdos1110.GridLaw Erdos1110.GridLaw.Switch Erdos1110.TwoStart
namespace Erdos1110.Local.Digits

variable {Q R n m : ℕ} [NeZero Q] [NeZero R]
variable {A : Digits Q} {B : Digits R} {E : Fin n → GridLaw ℕ} {D : Fin m → GridLaw ℕ}
variable {P P' : ℕ → ℕ}

theorem Reversal.energy_crt (hA : A.Reversal P E) (hB : B.Reversal P' D)
    (hc : Nat.Coprime Q R) (S h : ℝ) :
    (∑ l : ZMod (Q^n * R^m),
      form (triangle h) ((GridLaw.pi E).prod (GridLaw.pi D)).outcomes
        (wordProjection Q R (cols P) (cols P') S)
        (((GridLaw.pi E).prod (GridLaw.pi D)).fibre
          (jointNumerator Q R (cols P) (cols P')) l)) /
      ((Q^n * R^m:ℕ):ℝ) =
      ((A.read n).project (B.read m) S).energy (triangle h) := by
  have hc' := (hc.pow_left n).pow_right m
  let e := Equiv.ofBijective _ (joinLabel_bij (N:=R^m) hc'.symm)
  rw [← (hA.rename.project hB.rename S).energy_eq, sum_div]
  unfold Reading.energy
  symm
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨a,b⟩
  have hw : ((GridLaw.pi E).prod (GridLaw.pi D)).fibre
      (jointNumerator Q R (cols P) (cols P')) (e (a,b)) =
      (hA.source.project hB.source S).w (a,b) :=
    funext fun i => fibre_crt (GridLaw.pi E) (GridLaw.pi D)
      (numerator (cols P) Q) (numerator (cols P') R) hc' a b i
  rw [hw, div_eq_inv_mul]
  simp only [Reading.tape,GridLaw.uniform,card_univ,Fintype.card_prod,ZMod.card]
  rfl

theorem packet_bound {X Y : GridLaw ℕ} (F : X.Switch Q) (G : Y.Switch R)
    (hc : Nat.Coprime Q R) (P P' : ℕ → ℕ) (S h V : ℝ)
    (hh : ∀ (a : Fin n → Bool) (b : Fin m → Bool), ∃ (A : Digits Q) (B : Digits R),
      A.Reversal P (fun i => F.altered (a i)) ∧
      B.Reversal P' (fun i => G.altered (b i)) ∧
      ((A.read n).project (B.read m) S).energy (triangle h) ≤ V) :
    wordEnergy F G (cols P) (cols P')
      (wordProjection (n:=n) (m:=m) Q R (cols P) (cols P') S) h ≤ V := by
  let C := bits (Fin n) (Fin m)
  calc
    _ ≤ ∑ e ∈ C.outcomes, C.wt e * V := by
      unfold wordEnergy
      refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (C.nonneg e he)
      obtain ⟨A,B,hA,hB,hle⟩ := hh e.1 e.2
      exact (hA.energy_crt hB hc S h).trans_le hle
    _ = _ := by rw [← sum_mul,C.mass,one_mul]

end Erdos1110.Local.Digits

end
end LocalPair

section LocalPressure

/-! Summing adaptive scale losses at any depth k. In the logarithmic-form
variant take k to be a small multiple of the square root of log H. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local

variable {β γ k C B M D E : ℝ} {H m n q W J : ℕ}

/-- Dependence of the final constant on window multiplicity, number of
blocks, number of profiles, grid cost, displacement cost and step cost. -/
def pressureCost (W : ℕ) (M D B E C : ℝ) := C*((2*W+3:ℝ)*M*D*B+E)

theorem pressureCost_nonneg (W : ℕ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hC : 0 ≤ C) :
    0 ≤ pressureCost W M D B E C := by unfold pressureCost; positivity

theorem scale_losses {F : ℕ} (hk : 0 ≤ k) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hn : n ≤ H) (hblocks : (m:ℝ)*q ≤ M*H)
    (hcard : (F:ℝ) ≤ D*exp (β*k)) :
    exp k * exp (C*((m:ℝ)*(2*W+3:ℝ)*(F*((q:ℝ)*(B*exp (-γ*k)))) +
        n*(E*exp (-γ*k)))) ≤
    exp (k + pressureCost W M D B E C * H * exp (-(γ-β)*k)) := by
  let T : ℝ := 2*W+3
  have hT : 0 ≤ T := by unfold T; positivity
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg F).trans hcard) (exp_pos _)
  have h₁ : (m:ℝ)*T*(F*((q:ℝ)*(B*exp (-γ*k)))) ≤
      T*M*D*B*H*exp (-(γ-β)*k) := by
    calc
      _ ≤ (m:ℝ)*T*((D*exp (β*k))*((q:ℝ)*(B*exp (-γ*k)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
          (by positivity)
      _ = T*D*B*((m:ℝ)*q)*exp (-(γ-β)*k) := by
        rw [show -(γ-β)*k=β*k+(-γ)*k by ring,exp_add]
        ring
      _ ≤ T*D*B*(M*H)*exp (-(γ-β)*k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hblocks (by positivity)) (by positivity)
      _ = _ := by ring
  have h₂ : (n:ℝ)*(E*exp (-γ*k)) ≤ E*H*exp (-(γ-β)*k) := by
    rw [← mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hE)
      (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)
  rw [← exp_add,exp_le_exp]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC).trans_eq ?_)
  unfold T pressureCost
  ring

/-- Fine collision estimate for the adaptive schedule. B and E bound
the per-profile grid mean and the truncation cost after extracting
exp (-γ*k). No expansion or Diophantine assumption at other lengths
is needed. -/
theorem pressure {κ : Type*} (profiles : Finset κ)
    (F : κ → ℕ → ℝ) (which : ℕ → κ) (b g : ℕ → ℕ) (d : ℕ → ℤ)
    (energies y : ℕ → ℝ) {α : ℝ} {a : ℤ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hn : n ≤ H) (hblocks : (m:ℝ)*q ≤ M*H)
    (hcard : (profiles.card:ℝ) ≤ D*exp (β*k))
    (hq0 : 0 < q) (hq : Int.gcd (q:ℤ) a = 1) (ha : (q:ℝ)*|(q:ℝ)*α-a| ≤ 1)
    (hinj : Set.InjOn b (range n)) (hblock : ∀ i ∈ range n, b i < m*q)
    (hg : ∀ i ∈ range n, g i ≤ J)
    (hs : ∀ i ∈ range n, ∀ j ∈ range n, g i = g j →
      (q:ℝ)*|((b i:ℝ)*α-d i) - ((b j:ℝ)*α-d j)| ≤ W)
    (hf : ∀ p ∈ profiles, ∀ j ∈ range (J+1), 0 ≤ F p j)
    (hgrid : ∀ p ∈ profiles, ∑ j ∈ range (J+1), F p j ≤ q*(B*exp (-γ*k)))
    (hp : ∀ i ∈ range n, which i ∈ profiles)
    (hy : ∀ i ∈ range n, y i ≤ F (which i) (g i) + E*exp (-γ*k))
    (h₀ : energies 0 ≤ exp k) (hH : ∀ i ≤ n, 0 ≤ energies i)
    (step : ∀ i ∈ range n, energies (i+1) ≤ (1 + C*y i) * energies i) :
    energies n ≤ exp (k + pressureCost W M D B E C * H * exp (-(γ-β)*k)) := by
  refine (adaptive_bound profiles F which b g d energies y hq0 hq ha hinj hblock hg hs
    hf hgrid hp hy hC hH step).trans ?_
  refine (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans ?_
  exact scale_losses hk hβ hB hE hC hn hblocks hcard

end Erdos1110.Local

end
end LocalPressure

section LocalProfileGrowth

/-!
Feed the actual drift cuts into the finite pressure estimate. Slopes
are rounded on one common grid. All geometric costs depend only on
the compact slope range and the two height bounds.
-/

open Finset Real

namespace Erdos1110.Local.Rise

variable {p q n N A H r W i j : ℕ} (L : Rise p q) (R : Rise q p)
  {s k β γ C D B E P : ℝ}

/-- Clipping a fixed final suffix makes all earlier cuts eligible. -/
theorem reserve {u v : ℝ} {b : ℕ} (hb : b ≤ n)
    (hroom : D ≤ (b:ℝ)*u)
    (h : ∀ i < n, L.U i + u ≤ L.U (i+1) ∧ L.U (i+1) ≤ L.U i + v)
    (he : L.U n ≤ R.U N + D) : L.U (n-b) ≤ R.U N := by
  have hh := (L.suffix_bounds (Nat.sub_le n b) h).1
  rw [show n-(n-b)=b by omega] at hh
  linarith

theorem bin_collision (hq : 1 < q) (hr : 0 < r) (hs : 0 ≤ s)
    (hW : 1 ≤ W*s*log q)
    (hi : s ≤ L.slope R s N i) (hj : s ≤ L.slope R s N j)
    (he : L.bin R s N r i = L.bin R s N r j) :
    (r:ℝ)*|((L.b R N i:ℝ)*(log p/log q)-L.d R N i) -
      ((L.b R N j:ℝ)*(log p/log q)-L.d R N j)| ≤ W := by
  have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast hq.le)
  unfold bin at he
  rw [L.slope_rotation R hq,L.slope_rotation R hq] at he
  rw [L.slope_rotation R hq] at hi hj
  exact exp_window hr hs
    (hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) hlog))
    (hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)) hlog)) he

theorem pressure_at_cuts {κ : Type*} (profiles : Finset κ)
    (F : κ → ℕ → ℝ) (which : ℕ → κ) (energies y : ℕ → ℝ)
    {a : ℤ} {J : ℕ} {D₀ : ℝ}
    (hq : 1 < q) (hr : 0 < r) (hs : 0 ≤ s) (hW : 1 ≤ W*s*log q)
    (hc : Int.gcd (r:ℤ) a = 1)
    (ha : (r:ℝ)*|(r:ℝ)*(log p/log q)-a| ≤ 1)
    (hn : n ≤ H) (hN : N ≤ H) (hr' : r ≤ H) (hA : ∀ i < n, L.h i ≤ A)
    (hmono : ∀ i < n, L.U i ≤ L.U (i+1))
    (hend : L.U n ≤ R.U N) (hD : 0 ≤ D)
    (hstep : ∀ i < N, R.U (i+1) ≤ R.U i + D)
    (hD₀ : s*exp D ≤ D₀) (hJ : ⌊(r:ℝ)*D₀⌋₊ ≤ J)
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hcard : (profiles.card:ℝ) ≤ P*exp (β*k))
    (hf : ∀ x ∈ profiles, ∀ j ∈ range (J+1), 0 ≤ F x j)
    (hgrid : ∀ x ∈ profiles, ∑ j ∈ range (J+1), F x j ≤ r*(B*exp (-γ*k)))
    (hp : ∀ i ∈ range n, which i ∈ profiles)
    (hy : ∀ i ∈ range n, y i ≤ F (which i) (L.bin R s N r i) + E*exp (-γ*k))
    (h₀ : energies 0 ≤ exp k) (hH : ∀ i ≤ n, 0 ≤ energies i)
    (step : ∀ i ∈ range n, energies (i+1) ≤ (1 + C*y i) * energies i) :
    energies n ≤ exp (k + pressureCost W ((A+R.w+1:ℕ):ℝ) P B E C * H * exp (-(γ-β)*k)) := by
  have hb : (L.blocks R n N r:ℝ)*r ≤ ((A+R.w+1:ℕ):ℝ)*H := by
    exact_mod_cast L.blocks_linear R hA hn hN hr'
  have hgeom i (hi : i ∈ range n) :
      s ≤ L.slope R s N i ∧ L.slope R s N i ≤ s*exp D :=
    L.slope_bounds R hs hD (L.U_nonneg hmono (mem_range.mp hi).le)
      ((L.U_mono hmono (mem_range.mp hi).le le_rfl).trans hend) hstep
  refine pressure profiles F which (L.b R N) (L.bin R s N r) (L.d R N)
    energies y hk hβ hB hE hC hn hb hcard hr hc ha (L.b_injective R N hmono)
    (fun _ hi => L.b_block R hr N hi) ?_ ?_ hf hgrid hp hy h₀ hH step
  · exact fun i hi => (L.bin_upper R r ((hgeom i hi).2.trans hD₀)).trans hJ
  · exact fun i hi j hj =>
      L.bin_collision R hq hr hs hW (hgeom i hi).1 (hgeom j hj).1

end Erdos1110.Local.Rise

namespace Erdos1110.Local

open Finset

/-- Choose one actual suffix for each used signature. Unused signatures
are assigned zero, including when the set of cuts is empty. -/
theorem representative_profiles {κ : Type*} (profiles : Finset κ)
    (c : ℕ → κ) (F : ℕ → ℕ → ℝ) {n J : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ range n, ∀ j ∈ range (J+1), 0 ≤ F i j)
    (hgrid : ∀ i ∈ range n, ∑ j ∈ range (J+1), F i j ≤ B)
    (hinv : ∀ i ∈ range n, ∀ i' ∈ range n, c i = c i' → F i = F i') :
    ∃ G : κ → ℕ → ℝ,
      (∀ x ∈ profiles, ∀ j ∈ range (J+1), 0 ≤ G x j) ∧
      (∀ x ∈ profiles, ∑ j ∈ range (J+1), G x j ≤ B) ∧
      ∀ i ∈ range n, G (c i) = F i := by
  classical
  let G (x : κ) : ℕ → ℝ :=
    if h : ∃ i ∈ range n, c i = x then F h.choose else fun _ => 0
  refine ⟨G,?_,?_,?_⟩
  · intro x _ j hj
    unfold G
    split
    · rename_i h
      exact hf _ h.choose_spec.1 _ hj
    · exact le_rfl
  · intro x _
    by_cases h : ∃ i ∈ range n, c i = x
    · simpa only [G, dite_eq_left h] using hgrid _ h.choose_spec.1
    · simpa only [G, dite_eq_right h, sum_const_zero] using hB
  · intro i hi
    have h : ∃ l ∈ range n, c l = c i := ⟨i,hi,rfl⟩
    simp only [G, dite_eq_left h]
    exact hinv _ h.choose_spec.1 _ hi h.choose_spec.2

end Erdos1110.Local

end LocalProfileGrowth

section LocalCoding

/-! The stopped profile records only heights and fair bits. Equal
records imply identical tests on the entire slope grid. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Digits

variable {Q R n m T U : ℕ} (A : Digits Q) (B : Digits R)
variable {l u d v w e k : ℝ}

def stopped (n : ℕ) (k : ℝ) := (exists_stop A.drift (3*k) n).choose

theorem stopped_spec (n : ℕ) (k : ℝ) :
    A.stopped n k ≤ n ∧ (3*k ≤ A.drift (A.stopped n k) ∨ A.stopped n k = n) ∧
    ∀ i < A.stopped n k, A.drift i < 3*k :=
  (exists_stop A.drift (3*k) n).choose_spec

theorem stopped_reach (he : 3*k ≤ A.drift n) : 3*k ≤ A.drift (A.stopped n k) :=
  (A.stopped_spec n k).2.1.elim id (fun e => by rw [e]; exact he)

theorem stopped_pos (hk : 0 < k) (he : 3*k ≤ A.drift n) : 0 < A.stopped n k := by
  by_contra! hz
  have h := A.stopped_reach he
  rw [Nat.eq_zero_of_le_zero hz,drift_zero] at h
  linarith

theorem stopped_length (hA : A.Bounds T l u d) (hl : 0 < l) (hk : 0 ≤ k) (n : ℕ) :
    (A.stopped n k:ℝ) ≤ 3*k/l+1 :=
  stop_length hl hk A.drift_zero.ge (fun i _ => (hA.steps i).1)
    (A.stopped_spec n k).1 (A.stopped_spec n k).2.2

def stopAfter (n i : ℕ) (k : ℝ) := (A.drop i).stopped (n-i) k

theorem stopAfter_bound (hA : A.Bounds T l u d) (hl : 0 < l) (hk : 0 ≤ k)
    (n i : ℕ) :
    (A.stopAfter n i k:ℝ) ≤ 3*k/l+1 :=
  (A.drop i).stopped_length (hA.drop i) hl hk (n-i)

variable {A B}

def signature (a : A.Labels) (b : B.Labels) (n m i j : ℕ) (k : ℝ) :=
  ((record a.height i (A.stopAfter n i k),record b.height j (B.stopAfter m j k)),
   (record a.bit i (A.stopAfter n i k),record b.bit j (B.stopAfter m j k)))

theorem signature_mem (a : A.Labels) (b : B.Labels) (n m i j : ℕ)
    (hA : A.Bounds T l u d) (hB : B.Bounds U v w e)
    (hl : 0 < l) (hv : 0 < v) (hk : 0 ≤ k) :
    signature a b n m i j k ∈ doubledProfiles l v k := by
  apply mem_product.mpr
  constructor <;> apply mem_profiles <;> simp only [record_length]
  · exact A.stopAfter_bound hA hl hk n i
  · exact B.stopAfter_bound hB hv hk m j
  · exact A.stopAfter_bound hA hl hk n i
  · exact B.stopAfter_bound hB hv hk m j

theorem labels_match (a : A.Labels) {i j r t : ℕ}
    (hx : record a.height i r = record a.height j t)
    (hy : record a.bit i r = record a.bit j t) :
    r = t ∧ (∀ x < r, (A.drop i).P x = (A.drop j).P x) ∧
      ∀ x < r, (A.drop i).D x = (A.drop j).D x := by
  obtain ⟨hr,hp⟩ := record_eq hx
  have hc x h := a.determine _ _ (hp x h) ((record_eq hy).2 x h)
  exact ⟨hr,fun x h => (hc x h).1,fun x h => (hc x h).2⟩

variable [NeZero Q] [NeZero R] (A B)

def sampledTest (n m i j q : ℕ) (k : ℝ) (g : ℕ) :=
  (A.drop i).test (B.drop j) (A.stopAfter n i k) (B.stopAfter m j k) k ((g:ℝ)/q)

theorem sampledTest_congr (a : A.Labels) (b : B.Labels) {i j i' j' : ℕ} (q : ℕ)
    (hk : 0 < k) (h₀ : 3*k ≤ (A.drop i).drift (n-i))
    (hc : signature a b n m i j k = signature a b n m i' j' k) :
    A.sampledTest B n m i j q k = A.sampledTest B n m i' j' q k := by
  unfold signature at hc
  simp only [Prod.mk.injEq] at hc
  obtain ⟨ha,hP,hD⟩ := labels_match a hc.1.1 hc.2.1
  obtain ⟨hb,hQ,hE⟩ := labels_match b hc.1.2 hc.2.2
  funext g
  exact (A.drop i).test_congr (B.drop j) ha hb
    (hP 0 ((A.drop i).stopped_pos hk h₀)) hP hD hQ hE _ _

theorem sampledTest_grid {i j q J : ℕ} {D Pmax : ℝ}
    (hA : A.Bounds T l u d) (hB : B.Bounds U v w e)
    (hd : 0 ≤ d) (hd' : d < 1) (he : 0 ≤ e) (he' : e < 1)
    (hk : 0 ≤ k) (hq : 0 < q) (hres : exp (4*k) ≤ q)
    (hcap : ∀ i, (A.P i:ℝ) ≤ Pmax) (hJ : (J:ℝ)+1 ≤ D*q) (hD : 1 ≤ D)
    (hx : 3*k ≤ (A.drop i).drift (n-i)) (hy : 3*k ≤ (B.drop j).drift (m-j)) :
    (∑ g ∈ range (J+1), A.sampledTest B n m i j q k g) ≤
      q*(gridConstant T U u w e D Pmax * exp (-(d+e-1)*k)) := by
  have ht : k ≤ 3*k := by linarith
  exact (A.drop i).grid_average (B.drop j) (hA.drop i) (hB.drop j) hd hd' he he'
    hk hq hres (hcap (i+0)) hJ hD
    (ht.trans ((A.drop i).stopped_reach hx)) (ht.trans ((B.drop j).stopped_reach hy))

end Erdos1110.Local.Digits

end
end LocalCoding

section LocalUniform

/-! Uniform fine collision bound for two fixed profiles. Only a
single denominator and a single smoothing parameter are used. -/
noncomputable section
open Finset Real
namespace Erdos1110.Local.Digits

def totalCost (W height width T U : ℕ) (u w e D Pmax : ℝ) :=
  pressureCost W ((height+width+1:ℕ):ℝ) 256
    (gridConstant T U u w e (D+1) Pmax) (displacement T U D Pmax) (stepCost T U D)

variable {p q Q R n m T U H r W height b : ℕ} [NeZero Q] [NeZero R]
variable (A : Digits Q) (B : Digits R) (X : Rise p q) (Y : Rise q p)
variable {l u d v w e k S D D₀ Pmax : ℝ} {a : ℤ}

theorem slope_relation (hx : ∀ i, A.drift i = X.U i) (hy : ∀ i, B.drift i = Y.U i)
    (m i : ℕ) (S : ℝ) :
    A.scale i * X.slope Y S m i = S*B.scale (X.cut Y m i) := by
  rw [← A.exp_drift,← B.exp_drift,hx,hy,Rise.slope,mul_left_comm,← exp_add]
  ring_nf

set_option maxHeartbeats 800000 in
theorem projected_pressure
    (ca : A.Labels) (cb : B.Labels)
    (hA : A.Bounds T l u d) (hB : B.Bounds U v w e)
    (hx : ∀ i, A.drift i = X.U i) (hy : ∀ i, B.drift i = Y.U i)
    (hl : 0 < l) (hv : 0 < v) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (hd' : d < 1) (he : 0 ≤ e) (he' : e < 1)

    (hcap : ∀ i, (A.P i:ℝ) ≤ Pmax) (hheight : ∀ i, X.h i ≤ height)
    (hk : 0 < k) (hD : 0 ≤ D) (hD₀ : 0 ≤ D₀)
    (hs : 0 ≤ S) (hS : S*exp w ≤ D) (hW : 1 ≤ W*S*log q)
    (hq : 1 < q) (hr : 0 < r) (hc : Int.gcd (r:ℤ) a = 1)
    (ha : (r:ℝ)*|(r:ℝ)*(log p/log q)-a| ≤ 1)
    (hres : exp (4*k) ≤ r) (hrH : r ≤ H) (hn : n ≤ H) (hm : m ≤ H)
    (hb : b ≤ n) (hroom : 3*k+D₀ ≤ (b:ℝ)*l) (hend : X.U n ≤ Y.U m + D₀) :
    ((A.read n).project (B.read m) S).energy (triangle (X.width n b k)) ≤
      exp (k + totalCost W height Y.w T U u w e D Pmax * H *
        exp (-((d+e-1)-6*(log 2/l+log 2/v))*k)) := by
  let J := ⌊(r:ℝ)*D⌋₊
  let c := X.cut Y m
  let sig (i : ℕ) := signature ca cb n m i (c i) k
  let tests (i : ℕ) := A.sampledTest B n m i (c i) r k
  let costs (i : ℕ) :=
    (A.drop i).test (B.drop (c i)) (n-i) (m-c i) k (X.slope Y S m i)
  have hsteps (i : ℕ) : X.U i + l ≤ X.U (i+1) ∧ X.U (i+1) ≤ X.U i + u := by
    simpa only [hx] using hA.steps i
  have hstepY (i : ℕ) (_ : i < m) : Y.U (i+1) ≤ Y.U i+w := by
    simpa only [hy] using (hB.steps i).2
  have hmono (i : ℕ) (_ : i < n-b) : X.U i ≤ X.U (i+1) :=
    (le_add_of_nonneg_right hl.le).trans (hsteps i).1

  have hreserve : X.U (n-b) ≤ Y.U m :=
    X.reserve Y hb (show D₀ ≤ (b:ℝ)*l by linarith) (fun i _ => hsteps i) hend
  have hgeom i (hi : i ∈ range (n-b)) : |X.slope Y S m i| ≤ D := by
    obtain ⟨h₀,h₁⟩ := X.slope_bounds Y hs hw (X.U_nonneg hmono (mem_range.mp hi).le)
      ((X.U_mono hmono (mem_range.mp hi).le le_rfl).trans hreserve) hstepY
    rw [abs_of_nonneg (hs.trans h₀)]
    exact h₁.trans hS
  have htails i (hi : i ∈ range (n-b)) :
      3*k ≤ (A.drop i).drift (n-i) ∧ 3*k ≤ (B.drop (c i)).drift (m-c i) := by
    rw [A.drift_tail ((mem_range.mp hi).le.trans (Nat.sub_le _ _)),
      B.drift_tail (X.cut_le Y m i),hx,hx,hy,hy]
    exact X.suffixes Y hl.le hD₀ hroom (fun i _ => hsteps i) hend hi
  have hP : 0 ≤ Pmax := (Nat.cast_nonneg _).trans (hcap 0)
  have hcost := gridConstant_nonnegative T U u w he' (add_nonneg hD zero_le_one) hP
  have hJ : (J:ℝ)+1 ≤ (D+1)*r := by
    have ht : (J:ℝ) ≤ (r:ℝ)*D := Nat.floor_le (by positivity)
    linarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  have hg i (hi : i ∈ range (n-b)) :
      (∑ j ∈ range (J+1), tests i j) ≤
        r*(gridConstant T U u w e (D+1) Pmax * exp (-(d+e-1)*k)) :=
    A.sampledTest_grid B hA hB hd hd' he he' hk.le hr hres hcap hJ
      (le_add_of_nonneg_left hD) (htails i hi).1 (htails i hi).2

  have hinv i (hi : i ∈ range (n-b)) j (_ : j ∈ range (n-b)) (heq : sig i = sig j) :
      tests i = tests j := A.sampledTest_congr B ca cb r hk (htails i hi).1 heq
  obtain ⟨F,hf,hgrid,heq⟩ := representative_profiles (doubledProfiles l v k) sig tests
    (by positivity) (fun _ _ _ _ => test_nonneg _ _ _ _ _ _) hg hinv
  have hβ : 0 ≤ 6*(log 2/l+log 2/v) := by
    have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have hstepC : 0 ≤ stepCost T U D := by unfold stepCost tailCost; positivity
  have hfinish : A.energy B n m S k (n-b) ≤
      exp (k + totalCost W height Y.w T U u w e D Pmax * H *
        exp (-((d+e-1)-6*(log 2/l+log 2/v))*k)) := by
    refine X.pressure_at_cuts Y (doubledProfiles l v k) F sig (A.energy B n m S k) costs
      hq hr hs hW hc ha ((Nat.sub_le n b).trans hn) hm hrH (fun i _ => hheight i)
      hmono hreserve hw hstepY hS (le_refl J) hk.le hβ hcost
      (displacement_nonnegative T U hD Pmax) hstepC (doubledProfiles_card hl hv hk.le)
      hf hgrid (fun i _ => signature_mem ca cb n m i (c i) hA hB hl hv hk.le)
      ?_ (A.energy_zero B n m S k) (fun _ _ => Reading.energy_nonnegative _ _) ?_

    · intro i hi
      rw [heq i hi]
      exact (A.drop i).test_move (B.drop (c i)) (hA.drop i) (hB.drop (c i))
        ((A.drop i).stopped_spec (n-i) k).1 ((B.drop (c i)).stopped_spec (m-c i) k).1
        ((A.drop i).stopped_reach (htails i hi).1)
        ((B.drop (c i)).stopped_reach (htails i hi).2)
        hk.le (by linarith) hr hres (hcap (i+0)) hD (hgeom i hi) (X.bin_error Y hr hs m i)
    intro i hi
    exact A.step B hA hB ((mem_range.mp hi).le.trans (Nat.sub_le n b)) (X.cut_le Y m i)
      hk.le (hgeom i hi) (A.slope_relation B X Y hx hy m i S)
  rw [energy,← A.exp_drift,hx] at hfinish
  exact hfinish

end Erdos1110.Local.Digits

end
end LocalUniform

section LocalEnergyDefs

/-! Interface to the terminal covering argument. -/
noncomputable section
open Real Erdos1110.Local Erdos1110.TwoStart Erdos1110.GridLaw.Switch
namespace Erdos1110.GridAlphabet

variable {p q : ℕ} [NeZero p] [NeZero q]

def LocalEnergy (G : GridAlphabet p q) (H : GridAlphabet q p)
    (ε B Smin Smax : ℝ) : Prop :=
  ∃ (k : ℝ) (b N₀ : ℕ), 0 ≤ k ∧ k ≤ (b:ℝ)*G.u ∧
    ∀ N ≥ N₀, ∀ n m : ℕ, n ≤ N → m ≤ N → b ≤ n →
    ∀ (L : Rise p q) (R : Rise q p), L.w = G.w → R.w = H.w →
    (∀ i, L.h i = G.h ∨ L.h i = G.h+G.step) →
    (∀ i, R.h i = H.h ∨ R.h i = H.h+H.step) →
    L.U n ≤ R.U m + B →
    ∀ P P' : ℕ → ℕ, L.Reverses P (q^G.w) n → R.Reverses P' (p^H.w) m →
    ∀ S : ℝ, Smin ≤ S → S ≤ Smax → ∀ (F : G.Flip) (F' : H.Flip),
      wordEnergy (G.labelFlip F) (H.labelFlip F') (cols P) (cols P')
        (wordProjection (n:=n) (m:=m) (q^G.w) (p^H.w) (cols P) (cols P') S)
        (L.width n b k) ≤ exp (ε*N)

end Erdos1110.GridAlphabet

end
end LocalEnergyDefs

section LocalEnergy

/-! Uniform subexponential collision energy at the physical mesh.
For a fixed target error choose the depth first, then one sufficiently
large rational denominator, then the horizon. -/
noncomputable section
open Real Erdos1110.Local Erdos1110.TwoStart Erdos1110.GridLaw.Switch
namespace Erdos1110.GridAlphabet.Priced

variable {p q K K' s s' : ℕ} [NeZero p] [NeZero q]
  {G : GridAlphabet p q} {H : GridAlphabet q p} {d e ε B Smin Smax : ℝ}

set_option maxHeartbeats 800000 in
theorem local_energy (hG : G.Priced K s d) (hH : H.Priced K' s' e)
    (hc : Nat.Coprime p q) (slack : 6*(log 2/G.u + log 2/H.u) < d+e-1)
    (hε : 0 < ε) (hB : 0 ≤ B) (hs : 0 < Smin) (hu : Smin ≤ Smax) :
    G.LocalEnergy H ε B Smin Smax := by
  have hlog : 0 < log q := log_pos (by exact_mod_cast G.hq)
  obtain ⟨W,hW⟩ := exists_nat_gt (1/(Smin*log q))
  have hw : 1 ≤ (W:ℝ)*Smin*log q := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (mul_pos hs hlog)).mp hW).le
  let D := Smax * exp H.uMax
  let Pmax := ((p^(G.h+G.step):ℕ):ℝ)
  let C := Digits.totalCost W (G.h+G.step) H.w (p^G.h) (q^H.h) G.uMax H.uMax e D Pmax
  obtain ⟨k,hk,N₀,hN₀⟩ := fixed_depth (C:=C) (sub_pos.mpr slack) hε
  have hk' : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨b,hb⟩ := exists_nat_gt ((3*k+B) / G.u)
  have hroom := ((div_lt_iff₀ G.u_pos).mp hb).le

  obtain ⟨r,a,hr,hc',ha⟩ := arbitrarily_large_denominator
    (log_ratio_irrational G.hp G.hq hc) ⌈exp (4*k)⌉₊
  have hres : exp (4*k) ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr hr.le)
  have hr' : 0 < r := Nat.zero_lt_of_lt hr
  refine ⟨k,b,max N₀ r,hk'.le,by linarith,?_⟩
  intro N hN n m hn hm hbn L R hL hR hbin hbin' hend P P' hP hP' S hs₀ hs₁ F F'
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hN
  have hD : 0 ≤ D := mul_nonneg (hs.le.trans hu) (exp_pos _).le
  have hS : S * exp H.uMax ≤ D := mul_le_mul_of_nonneg_right hs₁ (exp_pos _).le
  have hW' : 1 ≤ (W:ℝ)*S*log q := hw.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₀ (Nat.cast_nonneg _)) hlog.le)
  refine Digits.packet_bound (G.labelFlip F) (H.labelFlip F') ((hc.symm.pow_left G.w).pow_right H.w)
    P P' S (L.width n b k) _ ?_
  intro x y
  let A := G.riseDigits hc F L hbin x
  let A' := H.riseDigits hc.symm F' R hbin' y
  refine ⟨A,A',G.rise_reversal hc F L hbin x hP,H.rise_reversal hc.symm F' R hbin' y hP',?_⟩
  have hmax (i : ℕ) : L.h i ≤ G.h + G.step := (G.rise_heights L hbin i).2
  have hcap (i : ℕ) : (A.P i:ℝ) ≤ Pmax :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right (Nat.zero_lt_of_lt G.hp) (hmax i))

  have hbound := A.projected_pressure A' L R
    (G.rise_labels hc F L hbin x) (H.rise_labels hc.symm F' R hbin' y)
    (hG.rise_bounds hc F L hbin x) (hH.rise_bounds hc.symm F' R hbin' y)
    (G.rise_drift hc F L hbin x hL) (H.rise_drift hc.symm F' R hbin' y hR)
    G.u_pos H.u_pos H.uMax_pos.le hG.pos.le hG.lt_one hH.pos.le hH.lt_one hcap hmax
    hk' hD hB (hs.le.trans hs₀) hS hW' G.hq hr' hc' ha hres hN₂ hn hm hbn hroom hend
  rw [hR] at hbound
  exact hbound.trans (hN₀ N hN₁)

end Erdos1110.GridAlphabet.Priced

end
end LocalEnergy
