module

public import Solution
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Local and global representation by divisibility antichains

Ben Cresswell, 2026. Distributed under the Apache License, Version 2.0.

The final theorem `ErdosLewin.full_problem` gives the density classification,
a finite congruence test on units, the density of the local exceptions, and
infinite pairwise coprime families passing every congruence test. The example
`ErdosLewin.local_211` treats the bases 2 and 11.

The pairwise coprimality problem was answered by Yu and Chen (2022,
Corollary 1.2) and Kamegai (2026, Theorem 1 and Corollary 2). The cut
argument below develops Kamegai's Lemmas 3–5 and Theorem 6. His seeds
for (5,2), (9,2) and (5,3) are retained. A bounded deficit allows new
choices for (7,2) and (4,3) that also pass every congruence test.

For references see the README and the accompanying paper. The statement
of `Erdos1110.erdos_1110` adapts Formal Conjectures problem 1110
under Apache 2.0. See NOTICE.
-/

section Conditions

namespace Erdos1110.CoprimeHoles

/-- At either base a represented unit reduces to a power of the other. -/
def Admissible (p q n : ℕ) : Prop :=
  (∃ i : ℕ, n ≡ p^i [MOD q]) ∧ (∃ j : ℕ, n ≡ q^j [MOD p])

/-- No possible upper part of a representation survives the cut at a row.
When k is positive the congruences restrict the column exponents. -/
def Obstruction (p q c L : ℕ) : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ), k < L → (A : Set ℕ) ⊆ Gamma p q →
    IsAntichain (· ∣ ·) (A : Set ℕ) → A.sum id = c + k →
    (∀ i j : ℕ, p^i * q^j ∈ A → p^(i+1) ∣ k) → False

end Erdos1110.CoprimeHoles

end Conditions

section LocalDefs

namespace Erdos1110.CoprimeHoles

variable {p q n : ℕ}

/-- For each modulus the class of n contains arbitrarily large represented integers. -/
def Everywhere (p q n : ℕ) : Prop :=
  ∀ m B : ℕ, 0 < m → ∃ t : ℕ, B < t ∧ t ≡ n [MOD m] ∧ Representable p q t

theorem Everywhere.swap (h : Everywhere p q n) : Everywhere q p n := by
  intro m B hm
  obtain ⟨t, ht, he, hr⟩ := h m B hm
  exact ⟨t, ht, he, hr.swap⟩

/-- The units that pass the congruence test for every modulus. -/
def localUnit (p q n : ℕ) : Prop := n.Coprime (p*q) ∧ Everywhere p q n

end Erdos1110.CoprimeHoles

end LocalDefs

section Moduli

namespace Erdos1110.CoprimeHoles

/-- Remove one common divisor at each step until the remaining modulus
is coprime to both bases. -/
theorem split_modulus {p q M : ℕ} (hp : 1 < p) (hq : 1 < q) (hM : 0 < M) :
    ∃ k D : ℕ, 0 < D ∧ D.Coprime (p * q) ∧ M ∣ (p * q) ^ k * D := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hc : M.Coprime (p * q)
    · exact ⟨0, M, hM, hc, by simp⟩
    let d := M.gcd (p * q)
    have hd : 0 < d := Nat.gcd_pos_of_pos_right M (Nat.mul_pos (by omega) (by omega))
    have hd1 : 1 < d := lt_of_le_of_ne hd (Ne.symm (show d ≠ 1 from hc))
    obtain ⟨k, D, hD, hu, hdiv⟩ :=
      ih (M / d) (Nat.div_lt_self hM hd1) (Nat.div_gcd_pos_of_pos_left _ hM)
    refine ⟨k + 1, D, hD, hu, ?_⟩
    calc
      M = d * (M / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left M (p * q))).symm
      _ ∣ (p * q) * ((p * q) ^ k * D) := mul_dvd_mul (Nat.gcd_dvd_right _ _) hdiv
      _ = (p * q) ^ (k + 1) * D := by rw [pow_succ', mul_assoc (p * q)]

/-- A power residue of a unit occurs at arbitrarily large exponents. -/
theorem large_exponent {p m n : ℕ} (hm : 0 < m) (hu : p.Coprime m)
    (hn : ∃ x : ℕ, n ≡ p ^ x [MOD m]) (B : ℕ) :
    ∃ x : ℕ, B ≤ x ∧ p ^ x ≡ n [MOD m] := by
  obtain ⟨x, hx⟩ := hn
  refine ⟨x + m.totient * B, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_left B (Nat.totient_pos.mpr hm)).trans (Nat.le_add_left _ _)
  · rw [pow_add, pow_mul]
    refine Nat.ModEq.trans ?_ hx.symm
    simpa only [one_pow, mul_one] using ((Nat.ModEq.pow_totient hu).pow B).mul_left (p ^ x)

theorem correct_residue (n a D : ℕ) (hD : 0 < D) : ∃ b : ℕ, a + b ≡ n [MOD D] := by
  have h : a ≤ n + a * D := (Nat.le_mul_of_pos_right a hD).trans (Nat.le_add_left _ _)
  refine ⟨n + a * D - a, ?_⟩
  rw [Nat.add_sub_of_le h]
  exact Nat.add_mul_mod_self_right _ _ _

end Erdos1110.CoprimeHoles

end Moduli

section PowerClasses

/-!
# A progression of simultaneous power residues

The exponent may depend on the depth k. The step of the progression
is fixed before k and can be taken to be q raised to φ(p²), minus one.
-/

namespace Erdos1110.CoprimeHoles

/-- Multiplication by 1 + m advances by m at each step, modulo m*p. -/
private theorem advance {p m x : ℕ} (hm : p ∣ m) (hx : x ≡ 1 [MOD p]) (j : ℕ) :
    x * (1 + m)^j ≡ x + m*j [MOD m*p] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have h : x * (1 + m)^j ≡ 1 [MOD p] := by
      have h₀ : 1 + m ≡ 1 [MOD p] := Nat.add_modEq_left_iff.mpr hm
      simpa only [one_pow, one_mul] using hx.mul (h₀.pow j)
    rw [pow_succ, ← mul_assoc, mul_add, mul_one, Nat.mul_succ, ← add_assoc]
    apply ih.add
    rw [mul_comm (x * (1 + m)^j)]
    simpa only [mul_one] using h.mul_left' m

/-- If p² divides the increment, raising to p gains one level. -/
private theorem raise_step {p m x : ℕ} (hm : p*p ∣ m) (hx : 1 ≤ x)
    (h : x ≡ 1 + m [MOD m*p]) : x^p ≡ 1 + m*p [MOD m*p*p] := by
  have h₀ : x ≡ 1 [MOD m] := (h.of_mul_right p).trans (Nat.add_modEq_left_iff.mpr dvd_rfl)
  have hd : m ∣ x - 1 := h₀.symm.dvd'
  have hs : x - 1 ≡ m [MOD m*p] := by
    simpa using h.sub_right hx (Nat.le_add_right 1 m)
  have hv := advance (hm.trans hd) (Nat.ModEq.refl 1) p
  have hu := hv.of_dvd (mul_dvd_mul hd (dvd_refl (p*p)))
  rw [one_mul, Nat.add_sub_of_le hx, ← mul_assoc] at hu
  exact hu.trans ((hs.mul_right' p).add_left 1)

/-- Choose a nonnegative difference after shifting by one multiple
of the larger modulus. -/
private theorem shift {m p x n : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h : n ≡ x [MOD m]) : ∃ j : ℕ, n ≡ x + m*j [MOD m*p] := by
  let y := n + (m*p)*x
  have hy : y ≡ n [MOD m*p] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have hxy : x ≤ y := (Nat.le_mul_of_pos_left x (Nat.mul_pos hm hp)).trans (Nat.le_add_left _ _)
  obtain ⟨j, hj⟩ := (h.symm.trans (hy.of_mul_right p).symm).dvd'
  exact ⟨j, by rw [← hj, Nat.add_sub_of_le hxy]; exact hy.symm⟩

/-- A full arithmetic progression of powers of q modulo every power of p,
for arbitrary coprime bases. -/
theorem power_classes {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, n ≡ 1 [MOD a] → ∀ k : ℕ, ∃ i : ℕ, n ≡ q^i [MOD p^k] := by
  let t := (p*p).totient
  let a := q^t - 1
  have hp' := Nat.zero_lt_of_lt hp
  have ht : 0 < t := Nat.totient_pos.mpr (Nat.mul_pos hp' hp')
  have hqt : 1 < q^t := Nat.one_lt_pow ht.ne' hq
  have ha : 0 < a := Nat.sub_pos_of_lt hqt
  have hq1 : q^t ≡ 1 [MOD p*p] :=
    Nat.ModEq.pow_totient (Nat.coprime_mul_iff_right.mpr ⟨hc.symm, hc.symm⟩)
  have hd : p*p ∣ a := hq1.symm.dvd'
  have hpa : p ∣ a := (dvd_mul_right p p).trans hd
  have step (k : ℕ) : q^(t*p^k) ≡ 1 + a*p^k [MOD a*p^k*p] := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      unfold a
      rw [Nat.add_sub_of_le hqt.le]
    | succ k ih =>
      rw [pow_succ p k, ← mul_assoc, ← mul_assoc, pow_mul q (t*p^k)]
      exact raise_step (dvd_mul_of_dvd_left hd _) (Nat.pow_pos (Nat.zero_lt_of_lt hq)) ih
  refine ⟨a, ha, ?_⟩
  intro n hn k
  suffices ∃ i : ℕ, n ≡ q^i [MOD a*p^k] by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.of_mul_left a⟩
  induction k with
  | zero => exact ⟨0, by simpa using hn⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    have hm : p ∣ a*p^k := dvd_mul_of_dvd_left hpa _
    have hx := (hi.symm.of_dvd hm).trans (hn.of_dvd hpa)
    obtain ⟨j, hj⟩ := shift (by positivity) hp' hi
    refine ⟨i + (t*p^k)*j, ?_⟩
    rw [pow_succ p k, ← mul_assoc, pow_add q i, pow_mul q (t*p^k)]
    exact hj.trans ((((step k).pow j).mul_left (q^i)).trans (advance hm hx j)).symm

end Erdos1110.CoprimeHoles

end PowerClasses

section PowerUnits

/-!
# A finite depth for unit residues

Translation by powers of q fills the entire residue class of each unit
once the initial depth A is fixed. The depth is independent of the unit.
-/

namespace Erdos1110.CoprimeHoles

/-- Units in the same class modulo p^A differ by a power of q at
every precision. The exponent can depend on the requested precision. -/
theorem power_units {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ A : ℕ, 0 < A ∧ ∀ n t : ℕ, t.Coprime p → n ≡ t [MOD p^A] →
      ∀ k : ℕ, ∃ i : ℕ, n ≡ q^i * t [MOD p^k] := by
  obtain ⟨a, ha, classes⟩ := power_classes hp hq hc
  obtain ⟨r, D, _, hD, hd⟩ := split_modulus hp hp ha
  have hpD : p.Coprime D := (Nat.coprime_mul_iff_right.mp hD).1.symm
  rw [mul_pow, ← pow_add] at hd
  let A := r + r + 1
  have hA : 0 < A := Nat.succ_pos _
  have haD : a ∣ p^A * D :=
    hd.trans (mul_dvd_mul (pow_dvd_pow p (Nat.le_succ _)) (dvd_refl _))
  refine ⟨A, hA, ?_⟩
  intro n t ht hn k
  -- Take w equal to n/t modulo p^(A+k), and one modulo D.
  have hM : 1 < p^(A+k) := Nat.one_lt_pow (by omega) hp
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime (ht.pow_right (A+k)) hM
  have hinv : t*u ≡ 1 [MOD p^(A+k)] := hu.trans (Nat.mod_eq_of_lt hM).symm
  obtain ⟨w, hw, hwD⟩ := Nat.chineseRemainder (hpD.pow_left (A+k)) (n*u) 1
  have htw : n ≡ w*t [MOD p^(A+k)] := by
    apply Nat.ModEq.trans _ (hw.symm.mul_right t)
    rw [mul_assoc, mul_comm u t]
    simpa only [mul_one] using hinv.symm.mul_left n
  have hwA : w ≡ 1 [MOD p^A] := by
    apply Nat.ModEq.cancel_right_of_coprime (ht.symm.pow_left A).gcd_eq_one
    rw [one_mul]
    exact (htw.of_dvd (pow_dvd_pow p (Nat.le_add_right A k))).symm.trans hn
  have hwa := ((Nat.modEq_and_modEq_iff_modEq_mul (hpD.pow_left A)).mp ⟨hwA, hwD⟩).of_dvd haD
  obtain ⟨i, hi⟩ := classes w hwa k
  exact ⟨i, (htw.of_dvd (pow_dvd_pow p (Nat.le_add_left k A))).trans (hi.mul_right t)⟩

end Erdos1110.CoprimeHoles

end PowerUnits

section Wide

namespace Erdos1110.CoprimeHoles

/-- Place two copies of the same square at opposite corners. The gap
between them leaves an independent square for the middle summand. -/
theorem wide_frame {p q u H x y z t : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hx : u + H ≤ x) (hy : u + H ≤ y)
    (ht : BoxRep p q u u t) (hz : BoxRep p q H H z) :
    Representable p q (p ^ x * t + p ^ u * q ^ u * z + q ^ y * t) := by
  let a := x - (u + H)
  let b := y - (u + H)
  have L : BoxRep p q (u + a) u (p ^ a * t) := by
    simpa only [mul_zero, add_zero] using ht.join (BoxRep.zero p q a 0) hp hq hc
  have R : BoxRep p q u (b + u) (q ^ b * t) := by
    simpa only [mul_zero, zero_add] using (BoxRep.zero p q 0 b).join ht hp hq hc
  have hr := ((L.join hz hp hq hc).join R hp hq hc).representable
  simp only [mul_add, ← mul_assoc] at hr
  simpa only [← pow_add, show u + H + a = x by omega, show u + H + b = y by omega] using hr

end Erdos1110.CoprimeHoles

end Wide

section Frame

/-!
# Filling a rectangle between two pure powers

An antichain inside the rectangle can adjust the sum modulo any positive
integer coprime to both bases. The required dimensions depend only on the
modulus.
-/

namespace Erdos1110.CoprimeHoles

/-- A fixed square admits every residue modulo a modulus coprime to both
bases. Each appended square contributes one modulo the modulus. -/
theorem filler {p q D : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hD : 0 < D) (hd : D.Coprime (p * q)) :
    ∃ H : ℕ, ∀ n : ℕ, ∃ z : ℕ, BoxRep p q H H z ∧ z ≡ n [MOD D] := by
  let u := Nat.totient D
  have hu : 0 < u := Nat.totient_pos.mpr hD
  have hp1 : p ^ u ≡ 1 [MOD D] :=
    Nat.ModEq.pow_totient (hd.coprime_dvd_right (dvd_mul_right p q)).symm
  have hq1 : q ^ u ≡ 1 [MOD D] :=
    Nat.ModEq.pow_totient (hd.coprime_dvd_right (dvd_mul_left q p)).symm
  have one : BoxRep p q u u 1 := (BoxRep.one p q).mono hu hu
  have reps (k : ℕ) : ∃ z : ℕ, BoxRep p q (k * u) (k * u) z ∧ z ≡ k [MOD D] := by
    induction k with
    | zero => exact ⟨0, BoxRep.zero p q _ _, Nat.ModEq.refl _⟩
    | succ k ih =>
      obtain ⟨z, hz, he⟩ := ih
      rw [Nat.succ_mul]
      refine ⟨_, hz.join one hp hq hc, ?_⟩
      rw [mul_one, Nat.mul_comm k u, pow_mul]
      simpa only [one_mul, one_pow] using (hp1.mul he).add (hq1.pow k)
  refine ⟨D * u, fun n => ?_⟩
  obtain ⟨z, hz, he⟩ := reps (n % D)
  have le := Nat.mul_le_mul_right u (Nat.mod_lt n hD).le
  exact ⟨z, hz.mono le le, he.trans (show n % D ≡ n [MOD D] from Nat.mod_mod _ _)⟩

end Erdos1110.CoprimeHoles

end Frame

section Fixed

namespace Erdos1110.CoprimeHoles

variable {p q n t : ℕ}

private theorem translate {m : ℕ} (hm : 0 < m) (hu : p.Coprime m)
    (hn : ∃ i : ℕ, n ≡ p^i*t [MOD m]) (B : ℕ) :
    ∃ x : ℕ, B ≤ x ∧ p^x*t ≡ n [MOD m] := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨x, hx, he⟩ := large_exponent hm hu (n := p^i) ⟨i, Nat.ModEq.refl _⟩ B
  exact ⟨x, hx, (he.mul_right t).trans hi.symm⟩

/-- Two translated copies of one representation control the two base components.
A translated rectangle in between supplies the remaining residue. -/
theorem everywhere_of_translates (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (ht : 0 < t) (hrep : Representable p q t)
    (hp' : ∀ k : ℕ, ∃ i : ℕ, n ≡ q^i*t [MOD p^k])
    (hq' : ∀ k : ℕ, ∃ i : ℕ, n ≡ p^i*t [MOD q^k]) :
    Everywhere p q n := by
  intro m B hm
  obtain ⟨k, D, hD, hd, hdiv⟩ := split_modulus hp hq hm
  obtain ⟨H, hH⟩ := filler hp hq hc hD hd
  let u := D.totient * (k+t)
  have hu : k+t ≤ u := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hD)
  have hbox : BoxRep p q u u t :=
    hrep.box hp hq ((show t ≤ u by omega).trans_lt (Nat.lt_pow_self hp))
      ((show t ≤ u by omega).trans_lt (Nat.lt_pow_self hq))
  obtain ⟨x, hx, hpx⟩ := translate (by positivity) (hc.pow_right k) (hq' k) (u+H+B)
  obtain ⟨y, hy, hqy⟩ := translate (by positivity) (hc.symm.pow_right k) (hp' k) (u+H)
  obtain ⟨b, hb⟩ := correct_residue n (p^x*t+q^y*t) D hD
  obtain ⟨z, hz, hbz⟩ := hH b
  let v := p^u*q^u*z
  have hv : v ≡ b [MOD D] := by
    have hx1 : (p*q)^u ≡ 1 [MOD D] := by
      rw [show u = D.totient * (k+t) from rfl, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hd.symm).pow (k+t)
    rw [mul_pow] at hx1
    simpa only [one_mul] using hx1.mul hbz
  refine ⟨p^x*t + v + q^y*t, ?_, ?_, wide_frame hp hq hc (by omega) hy hbox hz⟩
  · have hpow : x < p^x*t := (Nat.lt_pow_self hp).trans_le (Nat.le_mul_of_pos_right _ ht)
    omega
  · apply Nat.ModEq.of_dvd hdiv
    apply (Nat.modEq_and_modEq_iff_modEq_mul (hd.symm.pow_left k)).mp
    refine ⟨?_, ?_⟩
    · rw [mul_pow]
      apply (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow k k)).mp
      constructor
      · have h0 : p^x*t ≡ 0 [MOD p^k] := Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)
        have hv0 : v ≡ 0 [MOD p^k] := Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _)
        simpa only [zero_add] using (h0.add hv0).add hqy
      · have h0 : q^y*t ≡ 0 [MOD q^k] := Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) _)
        have hv0 : v ≡ 0 [MOD q^k] := Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _) _)
        simpa only [add_zero] using (hpx.add hv0).add h0
    · rw [Nat.add_right_comm]
      exact (hv.add_left _).trans hb

/-- Any positive represented value has arbitrarily large representatives
in all its residue classes. -/
theorem everywhere_of_rep (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hn : 0 < n) (hr : Representable p q n) : Everywhere p q n := by
  exact everywhere_of_translates hp hq hc hn hr
    (fun k => ⟨0, by rw [pow_zero, one_mul]⟩) (fun k => ⟨0, by rw [pow_zero, one_mul]⟩)

/-- One finite test on the units works at all precisions. -/
theorem finite_test (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ A : ℕ, 0 < A ∧ ∀ n : ℕ, n.Coprime (p*q) →
      (Everywhere p q n ↔ ∃ t : ℕ, 0 < t ∧ t ≡ n [MOD (p*q)^A] ∧ Representable p q t) := by
  obtain ⟨a, ha, hpa⟩ := power_units hp hq hc
  obtain ⟨b, hb, hqb⟩ := power_units hq hp hc.symm
  let A := a+b
  have hA : 0 < A := by unfold A; omega
  refine ⟨A, hA, fun n hn => ⟨fun h => h _ 0 (by positivity), ?_⟩⟩
  rintro ⟨t, ht, he, hr⟩
  have hu : t.Coprime (p*q) := (he.of_dvd (dvd_pow_self _ hA.ne')).gcd_eq.trans hn
  obtain ⟨hu₁, hu₂⟩ := Nat.coprime_mul_iff_right.mp hu
  rw [mul_pow] at he
  exact everywhere_of_translates hp hq hc ht hr
    (hpa n t hu₁ (he.symm.of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.le_add_right a b)) _)))
    (hqb n t hu₂ (he.symm.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow q (Nat.le_add_left b a)) _)))

end Erdos1110.CoprimeHoles

end Fixed

section Compress

/-!
# Bounding the exponents in a finite residue test

Below the cutoff we keep each exponent. Above it we assign consecutive
blocks of one Euler period to the ordered exponents, keeping the offset
modulo that period.
-/

namespace Erdos1110.CoprimeHoles

open Finset

theorem compress {p q A : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (S : Finset ℕ) :
    ∃ f : ℕ → ℕ, StrictMonoOn f (S : Set ℕ) ∧ ∀ i ∈ S,
      f i < A + (S.card + 1) * (q ^ A).totient ∧
      p ^ (f i) ≡ p ^ i [MOD (p * q) ^ A] := by
  let t := (q ^ A).totient
  have ht : 0 < t := Nat.totient_pos.mpr (Nat.pow_pos (by omega))
  have period (k r : ℕ) :
      p ^ (A + k * t + r) ≡ p ^ (A + r) [MOD (p * q) ^ A] := by
    rw [mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (hc.pow A A)]
    constructor
    · have h := (Nat.pow_dvd_pow_iff_le_right hp).mpr (show A ≤ A + k * t + r by omega)
      exact h.modEq_zero_nat.trans (pow_dvd_pow p (Nat.le_add_right A r)).zero_modEq_nat
    · have h : p ^ t ≡ 1 [MOD q ^ A] := Nat.ModEq.pow_totient (hc.pow_right A)
      rw [Nat.add_right_comm, Nat.mul_comm k t, pow_add, pow_mul]
      simpa only [one_pow, mul_one] using (h.pow k).mul_left (p ^ (A + r))
  let rank (i : ℕ) := (S.filter (· < i)).card
  have strict : StrictMonoOn rank (S : Set ℕ) := by
    intro i hi j _ hij
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨hx, hxi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, hxi.trans hij⟩
    · intro h
      exact (Nat.lt_irrefl i) (mem_filter.mp (h (mem_filter.mpr ⟨hi, hij⟩))).2
  let f (i : ℕ) := if i < A then i else A + rank i * t + (i - A) % t
  refine ⟨f, ?_, ?_⟩
  · intro i hi j hj hij
    unfold f
    by_cases h : i < A
    · rw [ite_eq_left h]
      split <;> omega
    rw [ite_eq_right h, ite_eq_right (show ¬ j < A by omega)]
    have hle := Nat.mul_le_mul_right t (show rank i + 1 ≤ rank j from strict hi hj hij)
    rw [Nat.succ_mul] at hle
    have := Nat.mod_lt (i - A) ht
    omega
  · intro i _
    unfold f
    by_cases h : i < A
    · rw [ite_eq_left h]
      exact ⟨by omega, Nat.ModEq.refl _⟩
    rw [ite_eq_right h]
    constructor
    · change A + rank i * t + (i - A) % t < A + (S.card + 1) * t
      rw [Nat.succ_mul]
      have hle := Nat.mul_le_mul_right t (show rank i ≤ S.card from card_filter_le _ _)
      have := Nat.mod_lt (i - A) ht
      omega
    · have he := period ((i - A) / t) ((i - A) % t)
      rw [add_assoc, Nat.mul_comm _ t, Nat.div_add_mod, Nat.add_sub_of_le (le_of_not_gt h)] at he
      exact (period (rank i) _).trans he.symm

end Erdos1110.CoprimeHoles

end Compress

section Rebox

/-!
# A finite box for testing a residue class

A term with both exponents at least `A` vanishes modulo `(p * q) ^ A`.
There are at most `2 * A` other terms because each row and each column
occurs at most once. Compress their two coordinates independently.
-/

namespace Erdos1110.CoprimeHoles

open Finset

/-- Encode a term by its column when that is small, otherwise by its row. -/
private theorem short_card {R : Finset ℕ} {A : ℕ} (i j : ℕ → ℕ)
    (short : ∀ x ∈ R, i x < A ∨ j x < A)
    (ordered : ∀ {x y}, x ∈ R → y ∈ R → i x ≤ i y → j x ≤ j y → x = y) :
    R.card ≤ 2 * A := by
  let code (x : ℕ) := if i x < A then i x else A + j x
  rw [← card_range (2 * A)]
  refine card_le_card_of_injOn code ?_ ?_
  · intro x hx
    have := short x hx
    apply mem_range.mpr
    unfold code
    split <;> omega
  · intro x hx y hy he
    have h : (i x ≤ i y ∧ j x ≤ j y) ∨ (i y ≤ i x ∧ j y ≤ j x) := by
      unfold code at he
      split at he <;> split at he <;> omega
    exact h.elim (fun e => ordered hx hy e.1 e.2) (fun e => (ordered hy hx e.1 e.2).symm)

/-- Every represented residue has a witness in a box depending only on the bases
and the modulus. -/
theorem rebox {p q n A : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hr : Representable p q n) :
    ∃ t : ℕ, t ≡ n [MOD (p * q) ^ A] ∧
      BoxRep p q (A + (2 * A + 1) * (q ^ A).totient)
        (A + (2 * A + 1) * (p ^ A).totient) t := by
  obtain ⟨S, hS, ha, rfl⟩ := hr
  let M := (p * q) ^ A
  let R := S.filter (fun x => ¬ M ∣ x)
  have keep : R.sum id ≡ S.sum id [MOD M] := by
    have hd : M ∣ (S.filter (fun x => M ∣ x)).sum id :=
      dvd_sum fun _ hx => (mem_filter.mp hx).2
    rw [← sum_filter_add_sum_filter_not S (fun x => M ∣ x) id]
    simpa only [zero_add, R] using hd.zero_modEq_nat.add_right (R.sum id)
  have ex (x : ℕ) : ∃ a b : ℕ, x ∈ R → x = p ^ a * q ^ b := by
    by_cases hx : x ∈ R
    · obtain ⟨a, b, h⟩ := hS (mem_filter.mp hx).1
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  obtain ⟨i, hi⟩ := Classical.skolem.mp ex
  obtain ⟨j, hij⟩ := Classical.skolem.mp hi
  have ordered {x y : ℕ} (hx : x ∈ R) (hy : y ∈ R)
      (h : i x ≤ i y) (h' : j x ≤ j y) : x = y := by
    apply ha.eq (mem_filter.mp hx).1 (mem_filter.mp hy).1
    rw [hij x hx, hij y hy]
    exact mul_dvd_mul (pow_dvd_pow p h) (pow_dvd_pow q h')
  have size : R.card ≤ 2 * A := by
    refine short_card i j ?_ ordered
    intro x hx
    by_contra! h
    apply (mem_filter.mp hx).2
    rw [hij x hx, show M = p ^ A * q ^ A from mul_pow _ _ _]
    exact mul_dvd_mul (pow_dvd_pow p h.1) (pow_dvd_pow q h.2)
  have room (u : ℕ → ℕ) (z : ℕ) :
      A + ((R.image u).card + 1) * z ≤ A + (2 * A + 1) * z :=
    Nat.add_le_add_left (Nat.mul_le_mul_right z (Nat.succ_le_succ (card_image_le.trans size))) _
  obtain ⟨f, hf, bf⟩ := compress (A := A) hp hq hc (R.image i)
  obtain ⟨g, hg, bg⟩ := compress (A := A) hq hp hc.symm (R.image j)
  have im {x} (hx : x ∈ R) : i x ∈ R.image i := mem_image_of_mem _ hx
  have jm {x} (hx : x ∈ R) : j x ∈ R.image j := mem_image_of_mem _ hx
  let T (x : ℕ) := p ^ f (i x) * q ^ g (j x)
  have reflect {x y} (hx : x ∈ R) (hy : y ∈ R) (hd : T x ∣ T y) : x = y := by
    obtain ⟨h, h'⟩ := (pow_mul_pow_dvd_iff hp hq hc).mp hd
    exact ordered hx hy ((hf.le_iff_le (im hx) (im hy)).mp h)
      ((hg.le_iff_le (jm hx) (jm hy)).mp h')
  have term (x : ℕ) (hx : x ∈ R) : T x ≡ x [MOD M] := by
    have h := (bg _ (jm hx)).2
    rw [mul_comm q p] at h
    simpa only [← hij x hx] using ((bf _ (im hx)).2.mul h)
  refine ⟨R.sum T, ?_, R.image T, ?_, ?_, ?_⟩
  · refine Nat.ModEq.trans ?_ keep
    unfold Nat.ModEq
    rw [sum_nat_mod R M T, sum_nat_mod R M id]
    exact congrArg (· % M) (sum_congr rfl fun x hx => term x hx)
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact ⟨f (i x), g (j x), (bf _ (im hx)).1.trans_le (room i _),
      (bg _ (jm hx)).1.trans_le (room j _), rfl⟩
  · intro t ht u hu hne hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    exact hne (congrArg T (reflect hx hy hd))
  · rw [sum_image (fun _ hx _ hy he => reflect hx hy (dvd_of_eq he))]
    rfl

end Erdos1110.CoprimeHoles

end Rebox

section Digits

/-!
# Representing every residue on one axis

Each successive base-p digit gets a disjoint block of φ(p) exponents
of q. The lowest digit uses the last block, preserving antichain order.
-/

namespace Erdos1110.CoprimeHoles

def AllDigits (p q : ℕ) : Prop :=
  ∀ r : ℕ, r < p → r = 0 ∨ ∃ j : ℕ, r ≡ q^j [MOD p]

private theorem digits_of_table {p q m : ℕ}
    (h : ∀ r : Fin p, r.val = 0 ∨ ∃ j : Fin m, r.val ≡ q^j.val [MOD p]) :
    AllDigits p q := by
  intro r hr
  rcases h ⟨r, hr⟩ with h₀ | ⟨j, hj⟩
  · exact Or.inl h₀
  · exact Or.inr ⟨j.val, hj⟩

theorem digits211 : AllDigits 2 11 := digits_of_table (m := 1) (by decide +kernel)

theorem digits112 : AllDigits 11 2 := digits_of_table (m := 10) (by decide +kernel)

/-- An allowed digit fits in one block by Euler's theorem. -/
private theorem single_digit {p q : ℕ} (hp : 1 < p) (hc : p.Coprime q)
    (hd : AllDigits p q) (n : ℕ) :
    ∃ d : ℕ, BoxRep p q 1 p.totient d ∧ d ≡ n [MOD p] := by
  have hp' := Nat.zero_lt_of_lt hp
  have h := Nat.mod_modEq n p
  rcases hd (n % p) (Nat.mod_lt _ hp') with h₀ | ⟨j, hj⟩
  · rw [h₀] at h
    exact ⟨0, BoxRep.zero _ _ _ _, h⟩
  have he := ((Nat.ModEq.pow_totient hc.symm).pow (j / p.totient)).mul_left
    (q^(j % p.totient))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at he
  refine ⟨q^(j % p.totient), ?_, he.symm.trans (hj.symm.trans h)⟩
  simpa using BoxRep.single (p := p) (q := q) Nat.zero_lt_one
    (Nat.mod_lt j (Nat.totient_pos.mpr hp'))

/-- Remove the prescribed low digit after increasing the representative
by a multiple of the full modulus. -/
private theorem remove_digit {p d n : ℕ} (hp : 0 < p) (h : d ≡ n [MOD p]) (k : ℕ) :
    ∃ m : ℕ, p*m + d ≡ n [MOD p^(k+1)] := by
  let y := p^(k+1) * d + n
  have hy : y ≡ n [MOD p^(k+1)] := Nat.ModEq.modulus_mul_add
  have hle : d ≤ y :=
    (Nat.le_mul_of_pos_left d (Nat.pow_pos hp)).trans (Nat.le_add_right _ _)
  obtain ⟨m, hm⟩ := (h.trans (hy.of_dvd (dvd_pow_self p (Nat.succ_ne_zero k))).symm).dvd'
  exact ⟨m, by rw [← hm, Nat.sub_add_cancel hle]; exact hy⟩

/-- Every class modulo p^k has an antichain representative of height k. -/
theorem digit_box {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hd : AllDigits p q) (k n : ℕ) :
    ∃ t w : ℕ, BoxRep p q k w t ∧ t ≡ n [MOD p^k] := by
  suffices ∃ t : ℕ, BoxRep p q k (k*p.totient) t ∧ t ≡ n [MOD p^k] by
    obtain ⟨t, ht, he⟩ := this
    exact ⟨t, _, ht, he⟩
  induction k generalizing n with
  | zero => exact ⟨0, BoxRep.zero _ _ _ _, by rw [pow_zero]; exact Nat.modEq_one⟩
  | succ k ih =>
    obtain ⟨d, box, residue⟩ := single_digit hp hc hd n
    have he : q^(k*p.totient) ≡ 1 [MOD p] := by
      rw [mul_comm k, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hc.symm).pow k
    have hd' : q^(k*p.totient) * d ≡ n [MOD p] := by
      simpa only [one_mul] using he.mul residue
    obtain ⟨m, hm⟩ := remove_digit (Nat.zero_lt_of_lt hp) hd' k
    obtain ⟨t, ht, htm⟩ := ih m
    refine ⟨p*t + q^(k*p.totient) * d, ?_, ?_⟩
    · rw [Nat.succ_mul]
      simpa only [pow_one] using ht.join box hp hq hc
    · rw [pow_succ' p k] at hm ⊢
      exact ((htm.mul_left' p).add_right _).trans hm

end Erdos1110.CoprimeHoles

end Digits

section AllLocal

/-! # A digit criterion for local representability

Two boxes supply the required residues at the two bases. Translating
each box by a suitable power kills its contribution at one base and
preserves it at the other.
-/

namespace Erdos1110.CoprimeHoles

variable {p q : ℕ}

private theorem unit_of_digit (hp : 1 < p) (hc : p.Coprime q) (hd : AllDigits p q)
    {n : ℕ} (hn : ¬ p ∣ n) : n.Coprime p := by
  rcases hd (n % p) (Nat.mod_lt _ (by omega)) with h | ⟨j, hj⟩
  · exact (hn (Nat.dvd_of_mod_eq_zero h)).elim
  · have he := (Nat.mod_modEq n p).symm.trans hj
    exact he.gcd_eq.trans (hc.symm.pow_left j).gcd_eq_one

private theorem all_local_unit (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hd : AllDigits p q) (hd' : AllDigits q p) {n : ℕ} (hn : n.Coprime (p*q)) :
    Everywhere p q n := by
  obtain ⟨A, hA, test⟩ := finite_test hp hq hc
  apply (test n hn).mpr
  obtain ⟨t, w, ht, he⟩ := digit_box hp hq hc hd A n
  obtain ⟨u, v, hu, hf⟩ := digit_box hq hp hc.symm hd' A n
  obtain ⟨x, hx, hpx⟩ := large_exponent (by positivity) (hc.pow_right A)
    (n := 1) ⟨0, by rw [pow_zero]⟩ A
  obtain ⟨y, hy, hqy⟩ := large_exponent (by positivity) (hc.symm.pow_right A)
    (n := 1) ⟨0, by rw [pow_zero]⟩ A
  have htpos : 0 < t := by
    by_contra! h0
    have hmod := (he.of_dvd (dvd_pow_self p hA.ne')).symm
    rw [show t = 0 by omega] at hmod
    exact Nat.not_coprime_of_dvd_of_dvd hp (Nat.modEq_zero_iff_dvd.mp hmod)
      (dvd_mul_right p q) hn
  refine ⟨p^x*u + q^y*t, by positivity, ?_,
    ((hu.swap.mono le_rfl hy).join (ht.mono hx le_rfl) hp hq hc).representable⟩
  rw [mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow A A)).mp
  constructor
  · have h0 : p^x*u ≡ 0 [MOD p^A] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow p hx) _)
    simpa only [zero_add, one_mul] using h0.add (hqy.mul he)
  · have h0 : q^y*t ≡ 0 [MOD q^A] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow q hy) _)
    simpa only [add_zero, one_mul] using (hpx.mul hf).add h0

private theorem scale_left (hp : 1 < p) (hq : 1 < q) {n : ℕ} (h : Everywhere p q n) :
    Everywhere p q (p*n) := by
  intro m B hm
  obtain ⟨t, ht, he, hr⟩ := h m B hm
  exact ⟨p*t, ht.trans_le (Nat.le_mul_of_pos_left _ (by omega)), he.mul_left _,
    by simpa using hr.scale hp hq 1 0⟩

/-- If each base supplies all nonzero digits of the other, every positive
integer has arbitrarily large representatives in every congruence class. -/
theorem all_local (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hd : AllDigits p q) (hd' : AllDigits q p) (n : ℕ) (hn : 0 < n) :
    Everywhere p q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : p ∣ n
    · have hu := ih (n/p) (Nat.div_lt_self hn hp) (Nat.div_pos (Nat.le_of_dvd hn h) (by omega))
      simpa only [Nat.mul_div_cancel' h] using scale_left hp hq hu
    by_cases h' : q ∣ n
    · have hu := ih (n/q) (Nat.div_lt_self hn hq) (Nat.div_pos (Nat.le_of_dvd hn h') (by omega))
      simpa only [Nat.mul_div_cancel' h'] using (scale_left hq hp hu.swap).swap
    exact all_local_unit hp hq hc hd hd' (Nat.coprime_mul_iff_right.mpr
      ⟨unit_of_digit hp hc hd h, unit_of_digit hq hc.symm hd' h'⟩)

/-- The least exponent of p in a representation forces each nonzero
residue modulo p to come from a power of q. -/
theorem digits_required (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (h : ∀ n : ℕ, 0 < n → Everywhere p q n) : AllDigits p q := by
  intro r hr
  by_cases h0 : r = 0
  · exact Or.inl h0
  obtain ⟨t, ht, he, hrep⟩ := h r (by omega) p 0 (by omega)
  obtain ⟨i, u, htu, _, j, hj⟩ := hrep.leading ht hp hq hc
  cases i with
  | zero =>
    rw [pow_zero, one_mul] at htu
    subst t
    exact Or.inr ⟨j, he.symm.trans hj⟩
  | succ i =>
    have hd : p ∣ t := by rw [htu, pow_succ', mul_assoc]; exact dvd_mul_right _ _
    have hd' : p ∣ r := (he.dvd_iff dvd_rfl).mp hd
    exact (hr.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd')).elim

end Erdos1110.CoprimeHoles

end AllLocal

section HighRows

/-!
# Cutting a divisibility antichain at a given row

Dividing the terms in rows at least `s` by `q ^ s` preserves the column
exponents. The lower rows can also be identified when the antichain
contains a prescribed pure column power.
-/

namespace Erdos1110.CoprimeHoles

open Finset

private theorem row_le {p q i j s : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hd : q ^ s ∣ p ^ i * q ^ j) : s ≤ j :=
  ((pow_mul_pow_dvd_iff hp hq hc).mp
    (show p ^ 0 * q ^ s ∣ p ^ i * q ^ j by simpa using hd)).2

/-- Translate the high rows down and retain every column divisibility
condition. -/
theorem high_rows {p q s m k : ℕ} {A : Finset ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hA : (A : Set ℕ) ⊆ Gamma p q) (ha : IsAntichain (· ∣ ·) (A : Set ℕ))
    (hsum : (A.filter (fun x => q ^ s ∣ x)).sum id = m * q ^ s)
    (hd : ∀ i j : ℕ, p ^ i * q ^ j ∈ A → s ≤ j → p ^ (i + 1) ∣ k) :
    ∃ B : Finset ℕ, (B : Set ℕ) ⊆ Gamma p q ∧ IsAntichain (· ∣ ·) (B : Set ℕ) ∧
      B.sum id = m ∧ ∀ i j : ℕ, p ^ i * q ^ j ∈ B → p ^ (i + 1) ∣ k := by
  let H := A.filter (fun x => q ^ s ∣ x)
  have hpos : 0 < q ^ s := Nat.pow_pos (by omega)
  have back (x : ℕ) (hx : x ∈ H) : x / q ^ s * q ^ s = x :=
    Nat.div_mul_cancel (mem_filter.mp hx).2
  have inj : Set.InjOn (fun x => x / q ^ s) (H : Set ℕ) := by
    intro x hx y hy he
    exact (back x hx).symm.trans ((congrArg (· * q ^ s) he).trans (back y hy))
  refine ⟨H.image (· / q ^ s), ?_, ?_, ?_, ?_⟩
  · rw [coe_image]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx, hdiv⟩ := mem_filter.mp hx
    obtain ⟨i, j, rfl⟩ := hA hx
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (row_le hp hq hc hdiv)
    refine ⟨i, l, ?_⟩
    rw [add_comm s l, pow_add, ← mul_assoc]
    exact Nat.mul_div_cancel _ hpos
  · rw [coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hdiv
    apply ha (mem_filter.mp hx).1 (mem_filter.mp hy).1 (ne_of_apply_ne (· / q ^ s) hne)
    simpa only [back x hx, back y hy] using Nat.mul_dvd_mul_right hdiv (q ^ s)
  · rw [sum_image inj]
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [sum_mul, ← hsum]
    exact sum_congr rfl fun x hx => back x hx
  · intro i j hx
    obtain ⟨x, hx, he⟩ := mem_image.mp hx
    apply hd i (j + s) _ (Nat.le_add_left _ _)
    rw [pow_add, ← mul_assoc, ← he, back x hx]
    exact (mem_filter.mp hx).1

/-- A divisible total forces every term into the same high rows.
At each step there is at most one term on the row being tested. -/
theorem rows_divisible {p q s : ℕ} {A : Finset ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hA : (A : Set ℕ) ⊆ Gamma p q) (ha : IsAntichain (· ∣ ·) (A : Set ℕ))
    (hd : q ^ s ∣ A.sum id) : ∀ x ∈ A, q ^ s ∣ x := by
  induction s with
  | zero => simp
  | succ s ih =>
    have prev := ih ((pow_dvd_pow q (Nat.le_succ s)).trans hd)
    intro x hx
    obtain ⟨i, j, rfl⟩ := hA hx
    rcases (row_le hp hq hc (prev _ hx)).eq_or_lt with e | h
    · subst j
      have rest : q ^ (s + 1) ∣ (A.erase (p ^ i * q ^ s)).sum id := by
        apply dvd_sum
        intro y hy
        obtain ⟨ne, hy⟩ := mem_erase.mp hy
        obtain ⟨k, l, rfl⟩ := hA hy
        have hsl := row_le hp hq hc (prev _ hy)
        have hne : s ≠ l := by
          intro he
          apply ne
          rcases le_total k i with h | h
          · exact ha.eq hy hx ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨h, he.ge⟩)
          · exact ha.eq' hy hx ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨h, he.le⟩)
        exact dvd_mul_of_dvd_right (pow_dvd_pow q (lt_of_le_of_ne hsl hne)) _
      rw [← add_sum_erase A id hx] at hd
      exact (Nat.dvd_add_left rest).mp hd
    · exact dvd_mul_of_dvd_right (pow_dvd_pow q h) _

/-- If the pure column power is present and leaves a multiple of the row
cutoff, it accounts for the whole sum below the cutoff. -/
theorem low_rows_of_mem {p q r c s : ℕ} {A : Finset ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hs : 0 < s)
    (hA : (A : Set ℕ) ⊆ Gamma p q) (ha : IsAntichain (· ∣ ·) (A : Set ℕ))
    (hsum : A.sum id = p ^ r + c * q ^ s) (hmem : p ^ r ∈ A) :
    (A.filter (fun x => ¬ q ^ s ∣ x)).sum id = p ^ r := by
  rw [← add_sum_erase A id hmem, id_eq] at hsum
  have hd : q ^ s ∣ (A.erase (p ^ r)).sum id := by
    rw [Nat.add_left_cancel hsum]
    exact dvd_mul_left _ _
  have sub : (↑(A.erase (p ^ r)) : Set ℕ) ⊆ ↑A := coe_subset.mpr (erase_subset _ _)
  have he : A.filter (fun x => ¬ q ^ s ∣ x) = {p ^ r} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hmem, ?_⟩, ?_⟩
    · intro h
      exact hs.not_ge (row_le hp hq hc (show q ^ s ∣ p ^ r * q ^ 0 by simpa using h))
    · intro x hx
      obtain ⟨hx, hn⟩ := mem_filter.mp hx
      by_contra ne
      exact hn (rows_divisible hp hq hc (sub.trans hA) (ha.subset sub) hd x
        (mem_erase.mpr ⟨ne, hx⟩))
  rw [he, sum_singleton, id_eq]

end Erdos1110.CoprimeHoles

end HighRows

section Layers

/-!
# Local representability and powers of the bases

A witness modulo `n * (p * q)` is `n * c` with `c ≡ 1` modulo `p * q`.
Removing this factor preserves the allowed residues of the unit part.
For the full local condition we can also divide witnesses by a whole
power of either base, increasing the requested modulus accordingly.
-/

namespace Erdos1110.CoprimeHoles

variable {p q n : ℕ}

/-- One congruence preserves both leading residues, even for composite bases. -/
theorem everywhere_eligible (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hn : 0 < n) (h : Everywhere p q n) : UniformLift.eligible p q n := by
  obtain ⟨t, ht, he, hr⟩ := h (n * (p * q)) 0 (by positivity)
  obtain ⟨c, rfl⟩ := (he.dvd_iff (dvd_mul_right n (p * q))).mpr dvd_rfl
  have hpos : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ht
  have h1 : c ≡ 1 [MOD p * q] :=
    Nat.ModEq.mul_left_cancel' hn.ne' (by simpa only [mul_one] using he)
  have hcop : c.Coprime (p * q) := h1.gcd_eq.trans (Nat.gcd_one_left _)
  obtain ⟨hcp, hcq⟩ := Nat.coprime_mul_iff_right.mp hcop
  obtain ⟨j, v, ⟨i, u, hu, rfl⟩, hmul⟩ := UniformLift.sub hp hq hc _ ht hr
  have hd : c ∣ q ^ j * (p ^ i * u) := hmul ▸ dvd_mul_left c n
  obtain ⟨w, rfl⟩ := (hcp.pow_right i).dvd_mul_left.mp ((hcq.pow_right j).dvd_mul_left.mp hd)
  have hw : c * w ≡ w [MOD p * q] := by simpa only [one_mul] using h1.mul_right w
  have hunit : unitSet p q w :=
    ⟨(Allowed.congr (hw.of_dvd (dvd_mul_right _ _))).mp hu.1,
     (Allowed.congr (hw.of_dvd (dvd_mul_left _ _))).mp hu.2⟩
  refine ⟨j, p ^ i * w, ⟨i, w, hunit, rfl⟩, ?_⟩
  apply Nat.mul_right_cancel hpos
  rw [hmul]
  ac_rfl

private theorem row_power_iff (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (k n : ℕ) :
    Everywhere p q (q ^ k * n) ↔ Everywhere p q n := by
  have hpos : 0 < q ^ k := Nat.pow_pos (by omega)
  constructor
  · intro h m B hm
    obtain ⟨t, ht, he, hr⟩ := h (q ^ k * m) (q ^ k * B) (Nat.mul_pos hpos hm)
    obtain ⟨v, rfl⟩ := (he.dvd_iff (dvd_mul_right (q ^ k) m)).mpr (dvd_mul_right _ _)
    refine ⟨v, Nat.lt_of_mul_lt_mul_left ht, Nat.ModEq.mul_left_cancel' hpos.ne' he, ?_⟩
    obtain ⟨A, hA, ha, hsum⟩ := hr
    have hd : q ^ k ∣ A.sum id := by rw [hsum]; exact dvd_mul_right _ _
    have hall := rows_divisible hp hq hc hA ha hd
    have hs : (A.filter (fun x => q ^ k ∣ x)).sum id = v * q ^ k := by
      rw [Finset.filter_true_of_mem hall, hsum, mul_comm]
    obtain ⟨S, hS, haS, hval, _⟩ :=
      high_rows (k := 0) hp hq hc hA ha hs (fun _ _ _ _ => dvd_zero _)
    exact ⟨S, hS, haS, hval⟩
  · intro h m B hm
    obtain ⟨t, ht, he, hr⟩ := h m B hm
    exact ⟨q ^ k * t, ht.trans_le (Nat.le_mul_of_pos_left t hpos), he.mul_left _,
      by simpa only [pow_zero, one_mul] using hr.scale hp hq 0 k⟩

/-- The congruence test on positive integers reduces to its restriction to units. -/
theorem everywhere_iff_layers (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hn : 0 < n) :
    Everywhere p q n ↔ UniformLift.layer q (UniformLift.layer p (localUnit p q)) n := by
  constructor
  · intro h
    obtain ⟨j, v, ⟨i, u, hu, rfl⟩, rfl⟩ := everywhere_eligible hp hq hc hn h
    have hv := (row_power_iff hp hq hc j _).mp h
    have hw := (row_power_iff hq hp hc.symm i _).mp hv.swap
    have hcop := Nat.coprime_mul_iff_right.mpr ⟨hu.1.1, hu.2.1⟩
    exact ⟨j, p ^ i * u, ⟨i, u, ⟨hcop, hw.swap⟩, rfl⟩, rfl⟩
  · rintro ⟨j, v, ⟨i, u, hu, rfl⟩, rfl⟩
    exact (row_power_iff hp hq hc j _).mpr ((row_power_iff hq hp hc.symm i _).mpr hu.2.swap).swap

end Erdos1110.CoprimeHoles

end Layers

section Period

/-! # Density of the layers above a periodic set of units

The period gives the density of the units. For either base k the count
after adjoining powers of k satisfies a recurrence with argument ⌊n/k⌋.
The resulting density is multiplied by k/(k−1).
-/

namespace Erdos1110.CoprimeHoles

open Erdos1110.UniformLift Finset Filter Topology
open scoped Classical

private theorem tally_layer {k : ℕ} (hk : 0 < k) {P : ℕ → Prop} (hP : ∀ n, P n → ¬ k ∣ n)
    (N : ℕ) : tally (layer k P) N = tally P N + tally (layer k P) (N/k) := by
  let S := (Icc 1 (N/k)).filter (layer k P)
  let T := (Icc 1 N).filter P
  have bounds (m : ℕ) : k*m ∈ Icc 1 N ↔ m ∈ Icc 1 (N/k) := by
    rw [mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hk, Nat.mul_comm m k]
    exact and_congr (Nat.mul_pos_iff_of_pos_left hk) Iff.rfl
  have union : (Icc 1 N).filter (layer k P) = T ∪ S.image (k * ·) := by
    ext n
    rw [mem_filter, layer_iff, mem_union, mem_filter, mem_image]
    constructor
    · rintro ⟨hn, h | ⟨m, rfl, hm⟩⟩
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨m, mem_filter.mpr ⟨(bounds m).mp hn, hm⟩, rfl⟩
    · rintro (⟨hn, h⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨hn, Or.inl h⟩
      · exact ⟨(bounds m).mpr (mem_filter.mp hm).1, Or.inr ⟨m, rfl, (mem_filter.mp hm).2⟩⟩
  have hd : Disjoint T (S.image (k * ·)) := by
    rw [disjoint_left]
    intro n hn h
    obtain ⟨m, _, rfl⟩ := mem_image.mp h
    exact hP _ (mem_filter.mp hn).2 (dvd_mul_right _ _)
  unfold tally
  rw [union, card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel hk)]

private theorem tally_period {P : ℕ → Prop} {M : ℕ} (per : ∀ n, P (n+M) ↔ P n)
    (N : ℕ) : tally P (N+M) = tally P M + tally P N := by
  let T := (Icc 1 M).filter P
  let S := (Icc 1 N).filter P
  have union : (Icc 1 (N+M)).filter P = T ∪ S.image (· + M) := by
    ext n
    simp only [T, S, mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hn, hu⟩
      by_cases h : n ≤ M
      · exact Or.inl ⟨⟨hn.1, h⟩, hu⟩
      · refine Or.inr ⟨n-M, ⟨by omega, (per _).mp ?_⟩, by omega⟩
        rwa [Nat.sub_add_cancel (by omega : M ≤ n)]
    · rintro (⟨hn, hu⟩ | ⟨m, ⟨hm, hu⟩, rfl⟩)
      · exact ⟨by omega, hu⟩
      · exact ⟨by omega, (per m).mpr hu⟩
  have hd : Disjoint T (S.image (· + M)) := by
    rw [disjoint_left]
    intro n hn h
    simp only [T, S, mem_filter, mem_Icc, mem_image] at hn h
    obtain ⟨m, hm, rfl⟩ := h
    omega
  unfold tally
  rw [union, card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)]

/-- A linear main term with arbitrary positive relative error and a constant remainder. -/
private def Estimate (P : ℕ → Prop) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, |(tally P n : ℝ) - a*n| ≤ ε*n + C

private theorem tally_le (P : ℕ → Prop) (N : ℕ) : tally P N ≤ N := by
  unfold tally
  exact (card_filter_le _ _).trans (by simp)

private theorem crude (P : ℕ → Prop) (a : ℝ) (n : ℕ) :
    |(tally P n : ℝ) - a*n| ≤ (1+|a|)*n := by
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, Nat.abs_cast, add_mul, one_mul]
  exact add_le_add (by exact_mod_cast tally_le P n) le_rfl

private theorem periodic_estimate {P : ℕ → Prop} {M : ℕ} (hM : 0 < M)
    (per : ∀ n, P (n+M) ↔ P n) : Estimate P ((tally P M : ℝ) / M) := by
  let a := (tally P M : ℝ) / M
  have he : a * M = tally P M := div_mul_cancel₀ _ (by positivity)
  intro ε hε
  refine ⟨(1+|a|) * M, ?_⟩
  intro n
  change |(tally P n : ℝ) - a*n| ≤ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < M
    · refine (crude _ _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) (by positivity)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
      rw [add_comm] at hm
      subst n
      have hprev := ih m (by omega)
      rw [tally_period per, Nat.cast_add, Nat.cast_add, mul_add a, he,
        add_comm (tally P M : ℝ), add_sub_add_right_eq_sub, mul_add ε]
      linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) M)]

/-- The count at n is the old count plus the new count at ⌊n/k⌋.
The inductive error there costs at most εn/2, leaving εn/4 each
for the old error and for the fixed remainder including rounding. -/
private theorem extend {P : ℕ → Prop} {a d : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hP : ∀ n, P n → n.Coprime k) (h : Estimate P a) (hd : d = a + d/k) :
    Estimate (layer k P) d := by
  have hnd : ∀ n, P n → ¬ k ∣ n :=
    fun n hn hkn => (show k ≠ 1 by omega) (Nat.eq_one_of_dvd_coprimes (hP n hn) hkn dvd_rfl)
  have hk' : (0:ℝ) < k := by positivity
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε/4) (by positivity)
  have hc : 0 ≤ C := by simpa [tally] using hC 0
  refine ⟨(1+|d|)*((C+|d|)/(ε/4)), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : (n:ℝ) ≤ (C+|d|)/(ε/4)
    · refine (crude _ _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) (lt_of_not_ge hn)
    have hprev := ih _ (Nat.div_lt_self (by exact_mod_cast hn') hk)
    have small := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp (lt_of_not_ge hn)
    have hhalf : (↑(n/k) : ℝ)*2 ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_left (n/k) hk).trans (Nat.div_mul_le_self n k)
    have herr : |a*n + d*↑(n/k) - d*n| ≤ |d| := by
      rw [show a*n + d*↑(n/k) - d*n = d * ((↑(n/k):ℝ) - n/k) by
        rw [show d*n = (a + d/k)*n by rw [← hd]]; ring, abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have lo : (↑(n/k):ℝ) ≤ n/k := (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self n k)
      have hi : (n:ℝ)/k < ↑(n/k) + 1 := by
        rw [div_lt_iff₀ hk', mul_comm]
        exact_mod_cast Nat.lt_mul_div_succ n (show 0 < k by omega)
      rw [abs_le]
      constructor <;> linarith only [lo, hi]
    specialize hC n
    rw [tally_layer (by omega) hnd, Nat.cast_add]
    rw [abs_le] at hC hprev herr ⊢
    constructor <;> linarith only [hC, hprev, herr, small, mul_le_mul_of_nonneg_left hhalf hε.le]

private theorem limit {P : ℕ → Prop} {a : ℝ} (h : Estimate P a) :
    Tendsto (fun n : ℕ => (tally P n : ℝ) / n) atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε/2))
  refine ⟨N+1, fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ n by omega) : (N:ℝ) ≤ n))
  rw [Real.dist_eq, div_sub' hp.ne', mul_comm (n:ℝ) a, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  linarith only [hn', hC n]

/-- Count all multiples of units in P by arbitrary products of powers
of p and q. The period M need not equal the product of the bases. -/
theorem periodic_layers {p q M : ℕ} {P : ℕ → Prop}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hM : 0 < M)
    (hP : ∀ n : ℕ, P n → n.Coprime (p*q)) (per : ∀ n : ℕ, P (n+M) ↔ P n) :
    Tendsto (fun N : ℕ => (tally (layer q (layer p P)) N : ℝ) / N) atTop
      (𝓝 ((tally P M : ℝ) * p * q / ((M : ℝ) * (p-1 : ℝ) * (q-1 : ℝ)))) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have h₁ : Estimate (layer p P) ((tally P M : ℝ) * p / ((M : ℝ) * (p-1 : ℝ))) := by
    refine extend hp (fun n hn => (Nat.coprime_mul_iff_right.mp (hP n hn)).1)
      (periodic_estimate hM per) ?_
    field_simp
    ring
  apply limit
  refine extend hq ?_ h₁ ?_
  · rintro _ ⟨i, u, hu, rfl⟩
    exact Nat.coprime_mul_iff_left.mpr ⟨hc.pow_left i, (Nat.coprime_mul_iff_right.mp (hP u hu)).2⟩
  · field_simp
    ring

end Erdos1110.CoprimeHoles

end Period

section AvoidAP

namespace Erdos1110.CoprimeHoles

open Filter Topology
open scoped Classical

/-- Every positive arithmetic progression has a term beyond its initial
value outside any prescribed set of density zero. -/
theorem avoid_ap {P : ℕ → Prop} [DecidablePred P]
    (hz : Tendsto (fun Y : ℕ => (((Finset.Icc 1 Y).filter P).card : ℝ) / Y) atTop (𝓝 0))
    (a M : ℕ) (ha : 0 < a) (hM : 0 < M) :
    ∃ n : ℕ, a < n ∧ n ≡ a [MOD M] ∧ ¬ P n := by
  by_contra! hall
  let f (k : ℕ) := a + M*k
  have hinj : Function.Injective f :=
    fun _ _ h => Nat.mul_left_cancel hM (Nat.add_left_cancel h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hz.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (↑(M+a) : ℝ) by positivity)))
  let T := N+1
  let R := T*(M+a)
  let S := (Finset.Icc 1 R).filter P
  have hR : T ≤ R := Nat.le_mul_of_pos_right T (by omega : 0 < M+a)
  have hsmall : (S.card : ℝ) / R < 1 / (↑(M+a) : ℝ) := hN R (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hsmall
  have hlt : S.card * (M+a) < R := by exact_mod_cast hsmall
  have hsub : (Finset.Icc 1 T).image f ⊆ S := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.mp hk
    have hfk : a < f k := by unfold f; have := Nat.mul_pos hM hk1; omega
    have hi : f k ≤ R := by
      have haT : a ≤ a*T := by simpa using Nat.mul_le_mul_left a (show 1 ≤ T by omega)
      unfold R
      rw [Nat.mul_comm T, Nat.add_mul, Nat.add_comm]
      exact Nat.add_le_add haT (Nat.mul_le_mul_left M hkT)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩,
      hall (f k) hfk (Nat.add_mul_mod_self_left a M k)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have hcount : T ≤ S.card := by simpa using hcard
  exact hlt.not_ge (Nat.mul_le_mul_right (M+a) hcount)

end Erdos1110.CoprimeHoles

end AvoidAP

section FullUnits

namespace Erdos1110.CoprimeHoles

variable {p q n : ℕ}

theorem Admissible.unit (hc : p.Coprime q) (h : Admissible p q n) : unitSet p q n := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  refine ⟨(Allowed.congr hj).mpr ?_, (Allowed.congr hi).mpr ?_⟩
  · simpa only [mul_one] using (Allowed.mul_pow_iff hc j 1).mpr (Allowed.one p q)
  · simpa only [mul_one] using (Allowed.mul_pow_iff hc.symm i 1).mpr (Allowed.one q p)

/-- Outside a density-zero set every allowed unit is represented. Each
progression in an allowed unit class therefore has unbounded witnesses. -/
theorem everywhere_of_unitFull (hp : 1 < p) (hq : 1 < q) (h : UnitFull p q)
    (hn : unitSet p q n) : Everywhere p q n := by
  classical
  intro m B hm
  let W := p*q*m
  have hW : 0 < W := by unfold W; positivity
  let a := n + W*(B+1)
  have ha : B < a := (Nat.lt_succ_self B).trans_le
    ((Nat.le_mul_of_pos_left (B+1) hW).trans (Nat.le_add_left _ n))
  obtain ⟨t, ht, he, hg⟩ := avoid_ap
    (P := fun x => unitSet p q x ∧ ¬ Representable p q x) h a W (by omega) hW
  have he' : t ≡ n [MOD p*q*m] := he.trans (show a ≡ n [MOD W] from Nat.add_mul_mod_self_left _ _ _)
  have ht' : unitSet p q t :=
    ⟨(Allowed.congr (he'.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))).mpr hn.1,
     (Allowed.congr (he'.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))).mpr hn.2⟩
  exact ⟨t, ha.trans ht, he'.of_dvd (dvd_mul_left _ _), Classical.byContradiction fun hr => hg ⟨ht', hr⟩⟩

end Erdos1110.CoprimeHoles

end FullUnits

section LowRows

/-!
A partial-sum version of Lemma 3 of T. Kamegai's
[*Pairwise Coprime Nonrepresentable Integers for Two Coprime Bases*](https://apiros3.github.io/Notes/publication/pairwise-coprime-nonrepresentable-integers.pdf).
If the pure power is absent, the sum of all terms below row `s` stays
strictly below it. A term in a higher row forces an extra column factor
in the remaining gap.
-/

namespace Erdos1110.CoprimeHoles

open Finset

/-- If the earlier rows sum to `t`, the gap up to `p ^ r` is a positive
multiple of both the row power and the common column power. -/
private theorem add_row_lt {p q r i k t : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hu : p ^ i * q ^ k < p ^ (r + 1)) (ht : t < p ^ r)
    (hm : t ≡ p ^ r [MOD q ^ k]) (hd : p ^ (i + 1) ∣ t)
    (hne : p ^ i * q ^ k ≠ p ^ r) : p ^ i * q ^ k + t < p ^ r := by
  have gap (j : ℕ) (hi : j ≤ i + 1) (hr : j ≤ r) : p ^ j * q ^ k ≤ p ^ r - t := by
    apply Nat.le_of_dvd (Nat.sub_pos_of_lt ht)
    exact (hc.pow j k).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub (pow_dvd_pow p hr) ((pow_dvd_pow p hi).trans hd))
      ((Nat.modEq_iff_dvd' ht.le).mp hm)
  have hqk : 0 < q ^ k := Nat.pow_pos (by omega)
  have hmul := Nat.le_mul_of_pos_right (p ^ i) hqk
  have hi : i < r + 1 := (Nat.pow_lt_pow_iff_right hp).mp (hmul.trans_lt hu)
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he | hir
  · subst r
    have hle := (gap i (Nat.le_succ _) le_rfl).trans (Nat.sub_le _ _)
    exact (hne (le_antisymm hle hmul)).elim
  · have hlt : p ^ i * q ^ k < p ^ (i + 1) * q ^ k :=
      Nat.mul_lt_mul_of_pos_right ((Nat.pow_lt_pow_iff_right hp).mpr (Nat.lt_succ_self i)) hqk
    exact Nat.lt_sub_iff_add_lt.mp (hlt.trans_le (gap (i + 1) le_rfl hir))

private theorem low_modEq (A : Finset ℕ) (m : ℕ) :
    (A.filter (fun x => ¬ m ∣ x)).sum id ≡ A.sum id [MOD m] := by
  have hd : m ∣ (A.filter (fun x => m ∣ x)).sum id :=
    dvd_sum fun _ hx => (mem_filter.mp hx).2
  rw [← sum_filter_add_sum_filter_not A (fun x => m ∣ x) id]
  simpa only [zero_add] using hd.zero_modEq_nat.add_right ((A.filter (fun x => ¬ m ∣ x)).sum id)

/-- Without the pure power the earlier rows cannot reach its value. -/
theorem low_rows {p q r s n : ℕ} {A : Finset ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hA : (A : Set ℕ) ⊆ Gamma p q) (hanti : IsAntichain (· ∣ ·) (A : Set ℕ))
    (hsum : A.sum id = n) (hu : n < p ^ (r + 1))
    (hm : n ≡ p ^ r [MOD q ^ s]) (missing : p ^ r ∉ A) :
    (A.filter (fun x => ¬ q ^ s ∣ x)).sum id < p ^ r := by
  let F (k : ℕ) := A.filter (fun x => ¬ q ^ k ∣ x)
  have mem {i j k : ℕ} : p ^ i * q ^ j ∈ F k ↔ p ^ i * q ^ j ∈ A ∧ j < k := by
    unfold F
    rw [mem_filter, (hc.symm.pow k i).dvd_mul_left, Nat.pow_dvd_pow_iff_le_right hq, not_le]
  have residue (k : ℕ) (hk : k ≤ s) : (F k).sum id ≡ p ^ r [MOD q ^ k] := by
    rw [← hsum] at hm
    exact (low_modEq A (q ^ k)).trans (hm.of_dvd (pow_dvd_pow q hk))
  have small (k : ℕ) (hk : k ≤ s) : (F k).sum id < p ^ r := by
    induction k with
    | zero =>
      simpa [F] using (show 0 < p ^ r from Nat.pow_pos (by omega))
    | succ k ih =>
      have hk' : k ≤ s := (Nat.le_succ k).trans hk
      have mono : F k ⊆ F (k + 1) := by
        intro x hx
        obtain ⟨ha, hx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨ha, fun hd => hx ((pow_dvd_pow q (Nat.le_succ k)).trans hd)⟩
      by_cases hs : F (k + 1) ⊆ F k
      · rw [Subset.antisymm hs mono]
        exact ih hk'
      obtain ⟨x, hx, hnew⟩ := Finset.not_subset.mp hs
      obtain ⟨i, j, rfl⟩ := hA (mem_filter.mp hx).1
      obtain ⟨hxA, hj⟩ := mem.mp hx
      have hjk : j = k := by
        have : ¬ j < k := fun h => hnew (mem.mpr ⟨hxA, h⟩)
        omega
      subst j
      -- Every other term through row k has a smaller row exponent and larger column exponent.
      have earlier {y : ℕ} (hy : y ∈ F (k + 1)) (hne : y ≠ p ^ i * q ^ k) :
          y ∈ F k ∧ p ^ (i + 1) ∣ y := by
        obtain ⟨a, b, rfl⟩ := hA (mem_filter.mp hy).1
        obtain ⟨hyA, hb⟩ := mem.mp hy
        have ha : i < a := lt_of_not_ge fun h =>
          hne (hanti.eq hyA hxA ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨h, Nat.le_of_lt_succ hb⟩))
        have hbk : b < k := lt_of_not_ge fun h =>
          hne (hanti.eq' hyA hxA ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨ha.le, h⟩))
        exact ⟨mem.mpr ⟨hyA, hbk⟩, dvd_mul_of_dvd_left (pow_dvd_pow p ha) _⟩
      have ne {y : ℕ} (hy : y ∈ F k) : y ≠ p ^ i * q ^ k := fun he => hnew (he ▸ hy)
      have erase : (F (k + 1)).erase (p ^ i * q ^ k) = F k := by
        ext y
        rw [mem_erase]
        exact ⟨fun h => (earlier h.2 h.1).1, fun h => ⟨ne h, mono h⟩⟩
      have hd : p ^ (i + 1) ∣ (F k).sum id := dvd_sum fun _ hy => (earlier (mono hy) (ne hy)).2
      have hle : p ^ i * q ^ k ≤ A.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxA
      rw [← add_sum_erase _ _ hx, erase, id_eq]
      exact add_row_lt hp hq hc (hle.trans_lt (hsum.symm ▸ hu)) (ih hk') (residue k hk') hd
        (fun he => missing (he ▸ hxA))
  exact small s le_rfl

/-- A term on or above the cut forces every lower term, and hence the
gap, to be divisible by the next column power. -/
theorem low_multiple {p q r s n i j : ℕ} {A : Finset ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hA : (A : Set ℕ) ⊆ Gamma p q) (hanti : IsAntichain (· ∣ ·) (A : Set ℕ))
    (hsum : A.sum id = n) (hu : n < p ^ (r + 1)) (hm : n ≡ p ^ r [MOD q ^ s])
    (hs : 0 < s) (hx : p ^ i * q ^ j ∈ A) (hj : s ≤ j) :
    p ^ (i + 1) ∣ p ^ r - (A.filter (fun x => ¬ q ^ s ∣ x)).sum id := by
  let B := A.filter (fun x => ¬ q ^ s ∣ x)
  have hd : p ^ (i + 1) ∣ B.sum id := by
    apply dvd_sum
    intro y hy
    obtain ⟨hyA, hlow⟩ := mem_filter.mp hy
    obtain ⟨a, b, rfl⟩ := hA hyA
    have hb : b < s := lt_of_not_ge fun h =>
      hlow (dvd_mul_of_dvd_right (pow_dvd_pow q h) _)
    have ha : i < a := by
      apply lt_of_not_ge
      intro h
      have he := hanti.eq hyA hx ((pow_mul_pow_dvd_iff hp hq hc).mpr ⟨h, hb.le.trans hj⟩)
      apply hlow
      rw [he]
      exact dvd_mul_of_dvd_right (pow_dvd_pow q hj) _
    exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) _
  have pos : 0 < B.sum id := by
    rw [← hsum] at hm
    have hres : B.sum id ≡ p ^ r [MOD q ^ s] := (low_modEq A _).trans hm
    apply Nat.pos_of_ne_zero
    intro hz
    have hq' : q ∣ p ^ r := (hres.dvd_iff (dvd_pow_self q hs.ne')).mp (by rw [hz]; exact dvd_zero _)
    exact hq.ne' (Nat.eq_one_of_dvd_coprimes (hc.pow_left r) hq' dvd_rfl)
  have hle : B.sum id ≤ A.sum id :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hlt := ((Nat.le_of_dvd pos hd).trans hle).trans_lt (hsum.symm ▸ hu)
  have hir : i + 1 ≤ r := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp).mp hlt)
  exact Nat.dvd_sub (pow_dvd_pow p hir) hd

end Erdos1110.CoprimeHoles

end LowRows

section Obstructions

/-!
# Finite obstructions

At column a take no term, or choose one row j and allow only
rows below j in later columns. The partial sum is n. The last selected
column i requires p^(i+1) to divide the excess over c. Its power d is a
multiple of all earlier required powers, so one divisibility test suffices.
-/

namespace Erdos1110.CoprimeHoles

open Finset

/-- Every continuation in [a,a+h) × [0,w) fails the obstruction test. -/
def checkObstruction (p q c L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, n, d => decide (n < c ∨ c + L ≤ n ∨ ¬ d ∣ n - c)
  | h + 1, a, w, n, d =>
    checkObstruction p q c L h (a + 1) w n d &&
      (List.range w).all fun j =>
        checkObstruction p q c L h (a + 1) j (n + p^a * q^j) (p^(a+1))

private theorem no_continuation {p q c L k h a w n d : ℕ} {A : Finset ℕ}
    (ok : checkObstruction p q c L h a w n d = true) (hk : k < L) (hd : d ∣ k)
    (ha : IsAntichain (· ∣ ·) (A : Set ℕ))
    (hs : ∀ x ∈ A, ∃ i j : ℕ,
      a ≤ i ∧ i < a+h ∧ j < w ∧ x = p^i * q^j ∧ p^(i+1) ∣ k)
    (hsum : n + A.sum id = c + k) : False := by
  induction h generalizing a w n d A with
  | zero =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨_, _, _, _, _⟩ := hs x hx
      omega
    rw [he, sum_empty, Nat.add_zero] at hsum
    rw [checkObstruction, hsum, Nat.add_sub_cancel_left] at ok
    rcases of_decide_eq_true ok with h | h | h
    · omega
    · omega
    · exact h hd
  | succ h ih =>
    rw [checkObstruction, Bool.and_eq_true, List.all_eq_true] at ok
    by_cases ex : ∃ j < w, p^a * q^j ∈ A ∧ p^(a+1) ∣ k
    · obtain ⟨j, hj, hx, hk'⟩ := ex
      refine ih (A := A.erase (p^a * q^j)) (ok.2 j (List.mem_range.mpr hj)) hk'
        (ha.subset (coe_subset.mpr (erase_subset _ _))) ?_ ?_
      · intro y hy
        obtain ⟨ne, hys⟩ := mem_erase.mp hy
        obtain ⟨i, l, hi, hi', _, rfl, hv⟩ := hs y hys
        have hl : l < j := lt_of_not_ge fun hjl =>
          ne (ha.eq' hys hx (Nat.mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hjl)))
        have hai : a < i := lt_of_not_ge fun hia =>
          ne (ha.eq hys hx (Nat.mul_dvd_mul (pow_dvd_pow p hia) (pow_dvd_pow q hl.le)))
        exact ⟨i, l, hai, by omega, hl, rfl, hv⟩
      · rw [Nat.add_assoc]
        exact (congrArg (n + ·) (add_sum_erase A id hx)).trans hsum
    · refine ih ok.1 hd ha ?_ hsum
      intro y hy
      obtain ⟨i, j, hi, hi', hj, rfl, hv⟩ := hs y hy
      have ne : a ≠ i := by rintro rfl; exact ex ⟨j, hj, hy, hv⟩
      exact ⟨i, j, by omega, by omega, hj, rfl, hv⟩

/-- Power bounds put every possible summand below the two cutoffs. -/
theorem obstruction_of_check {p q c L h w : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hh : c + L ≤ p^h) (hw : c + L ≤ q^w)
    (ok : checkObstruction p q c L h 0 w 0 1 = true) : Obstruction p q c L := by
  intro k A hk hsub ha hsum hdiv
  refine no_continuation ok hk (one_dvd _) ha ?_ (by simpa using hsum)
  intro x hx
  have small : x < c + L := by
    have le : x ≤ A.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    omega
  obtain ⟨i, j, rfl⟩ := hsub hx
  have hi : p^i ≤ p^i * q^j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hj : q^j ≤ p^i * q^j := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  refine ⟨i, j, Nat.zero_le _, ?_, ?_, rfl, hdiv i j hx⟩
  · rw [Nat.zero_add]
    exact (Nat.pow_lt_pow_iff_right hp).mp (hi.trans_lt (small.trans_le hh))
  · exact (Nat.pow_lt_pow_iff_right hq).mp (hj.trans_lt (small.trans_le hw))

theorem obstruction52 : Obstruction 5 2 3 1 := by
  apply obstruction_of_check (h := 1) (w := 2) <;> decide +kernel

theorem obstruction92 : Obstruction 9 2 5 1 := by
  apply obstruction_of_check (h := 1) (w := 3) <;> decide +kernel

theorem obstruction53 : Obstruction 5 3 2 1 := by
  apply obstruction_of_check (h := 1) (w := 1) <;> decide +kernel

theorem obstruction72 : Obstruction 7 2 25 7 := by
  apply obstruction_of_check (h := 2) (w := 5) <;> decide +kernel

theorem obstruction43 : Obstruction 4 3 5 2 := by
  apply obstruction_of_check (h := 2) (w := 2) <;> decide +kernel

end Erdos1110.CoprimeHoles

end Obstructions

section Ratios

/-!
# Nearby powers with an exponent offset

After restricting both exponents to multiples of the totient, the offset
contributes a fixed factor u. A bounded pivot locates the desired ratio
in the open interval from u/L to (p-1)u/c.
-/

namespace Erdos1110.CoprimeHoles

open Filter

private theorem scaled_power_ratio {P Q p c L u : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hPQ : P.Coprime Q) (hp : 1 < p)
    (hc : 0 < c) (hu : 0 < u) (hgap : c < (p-1)*L) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ u * P^i < L * Q^j ∧
      u * P^i + c * Q^j < (u * P^i) * p := by
  have hL : (0 : ℝ) < L := by
    have h : L ≠ 0 := by intro he; simp [he] at hgap
    positivity
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hgap' : (c : ℝ) < ((p-1 : ℕ) : ℝ) * L := by exact_mod_cast hgap
  rw [Nat.cast_sub hp.le, Nat.cast_one] at hgap'
  have hratio : (u : ℝ) / L < ((p : ℝ) - 1) * u / c := by
    rw [div_lt_div_iff₀ hL hc']
    linarith only [mul_lt_mul_of_pos_left hgap' hu']
  obtain ⟨A, band⟩ := exists_bounded_pivot hP hQ hPQ (div_pos hu' hL) hratio 0 1
  have grow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < P by exact_mod_cast hP)
  obtain ⟨n, hn, a, b, _, ha, hb, lo, hi⟩ :=
    ((eventually_gt_atTop A).and (grow.eventually band)).exists
  obtain ⟨i, hi'⟩ := Nat.exists_eq_add_of_le (ha.trans hn.le)
  have hmul : (0 : ℝ) ≤ (P : ℝ)^a := by positivity
  rw [hi', pow_add, mul_left_comm ((u : ℝ) / L)] at lo
  rw [hi', pow_add, mul_left_comm (((p : ℝ) - 1) * u / c)] at hi
  have hlow := lt_of_mul_lt_mul_left lo hmul
  have hupp := lt_of_mul_lt_mul_left hi hmul
  rw [div_mul_eq_mul_div, div_lt_iff₀ hL, mul_comm ((Q : ℝ)^b)] at hlow
  rw [div_mul_eq_mul_div, lt_div_iff₀ hc'] at hupp
  have hfinal : (u : ℝ) * P^i + c * (Q : ℝ)^b < (u * (P : ℝ)^i) * p := by
    linarith only [hupp]
  exact ⟨i, b, by omega, hb, by exact_mod_cast hlow, by exact_mod_cast hfinal⟩

/-- The exponents can be chosen in the prescribed congruence classes
while the ratio of the powers lies strictly between c/(p-1) and L. -/
theorem ratios {p q c L D e : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hD : 0 < D) (hmod : D.Coprime (p*q)) (h1 : 1 < c) (hgap : c < (p-1)*L) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ p^r < L*q^s ∧ p^r + c*q^s < p^(r+1) ∧
      p^r ≡ p^e [MOD D] ∧ q^s ≡ 1 [MOD D] := by
  let t := D.totient
  have ht : 0 < t := Nat.totient_pos.mpr hD
  obtain ⟨hdp, hdq⟩ := Nat.coprime_mul_iff_right.mp hmod
  obtain ⟨i, j, hi, hj, lo, up⟩ := scaled_power_ratio (Nat.one_lt_pow ht.ne' hp)
    (Nat.one_lt_pow ht.ne' hq) (hc.pow t t) hp (Nat.zero_lt_of_lt h1)
    (Nat.pow_pos (Nat.zero_lt_of_lt hp) : 0 < p^e) hgap
  refine ⟨e+t*i, t*j, by positivity, Nat.mul_pos ht hj, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_add, pow_mul] using lo
  · rw [pow_succ p (e+t*i)]
    simpa only [pow_add, pow_mul] using up
  · rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using ((Nat.ModEq.pow_totient hdp.symm).pow i).mul_left (p^e)
  · rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hdq.symm).pow j

end Erdos1110.CoprimeHoles

end Ratios

section Cut

namespace Erdos1110.CoprimeHoles

open Finset

variable {p q r s c L D : ℕ}

/-- A cut can leave a nonzero deficit. The high rows encode a representation
of c plus the deficit measured in units of the row power. -/
theorem miss_of_obstruction (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hs : 0 < s) (hL : p^r < L * q^s) (hu : p^r + c*q^s < p^(r+1))
    (ho : Obstruction p q c L) : ¬Representable p q (p^r + c*q^s) := by
  rintro ⟨A, hA, ha, hsum⟩
  let B := A.filter (fun x => q^s ∣ x)
  let t := (A.filter (fun x => ¬ q^s ∣ x)).sum id
  have hm : p^r + c*q^s ≡ p^r [MOD q^s] := Nat.add_mul_mod_self_right _ _ _
  have ht : t ≤ p^r := by
    by_cases he : p^r ∈ A
    · exact (low_rows_of_mem hp hq hc hs hA ha hsum he).le
    · exact (low_rows hp hq hc hA ha hsum hu hm he).le
  have htot : B.sum id + t = p^r + c*q^s :=
    (sum_filter_add_sum_filter_not A (fun x => q^s ∣ x) id).trans hsum
  have hqB : q^s ∣ B.sum id := dvd_sum fun _ hx => (mem_filter.mp hx).2
  have hr : t ≡ p^r [MOD q^s] := by
    rw [← htot] at hm
    simpa only [zero_add] using (hqB.zero_modEq_nat.add_right t).trans hm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' ht).mp hr
  rw [Nat.mul_comm] at hk
  have hlt : k < L := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (q^s))
    rw [← hk]
    exact (Nat.sub_le _ _).trans_lt hL
  have hhigh : B.sum id = (c+k) * q^s := by
    rw [Nat.add_mul, ← hk]
    omega
  have hd (i j : ℕ) (hx : p^i * q^j ∈ A) (hj : s ≤ j) : p^(i+1) ∣ k := by
    have hh : p^(i+1) ∣ p^r-t := low_multiple hp hq hc hA ha hsum hu hm hs hx hj
    rw [hk] at hh
    exact (hc.pow (i+1) s).dvd_mul_right.mp hh
  obtain ⟨C, hC, hb, hsize, hdiv⟩ := high_rows hp hq hc hA ha hhigh hd
  exact ho k C hlt hC hb hsize hdiv

/-- The choice of the offset e ensures coprimality with the old terms. The
congruence on c preserves the two leading residues of a representable unit. -/
theorem exceptional {e b : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hD : 0 < D) (hmod : D.Coprime (p*q))
    (ho : Obstruction p q c L) (h1 : 1 < c) (hgap : c < (p-1)*L)
    (hb : c ≡ q^b [MOD p]) (he : (p^e+c).Coprime D) :
    ∃ n : ℕ, 1 < n ∧ n.Coprime D ∧ Admissible p q n ∧ ¬Representable p q n := by
  obtain ⟨r, s, hr, hs, hl, hu, hpr, hqs⟩ := ratios (e := e) hp hq hc hD hmod h1 hgap
  have hD' : p^r + c*q^s ≡ p^e+c [MOD D] := by
    simpa only [mul_one] using hpr.add (hqs.mul_left c)
  refine ⟨p^r + c*q^s, (Nat.one_lt_pow hr.ne' hp).trans_le (Nat.le_add_right _ _),
    hD'.gcd_eq.trans he, ⟨⟨r, ?_⟩, ⟨b+s, ?_⟩⟩, miss_of_obstruction hp hq hc hs hl hu ho⟩
  · exact (show p^r + c*q^s ≡ p^r [MOD q^s] from Nat.add_mul_mod_self_right _ _ _).of_dvd
      (dvd_pow_self q hs.ne')
  · have hz : p^r ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p hr.ne')
    simpa only [zero_add, pow_add] using hz.add (hb.mul_right (q^s))

end Erdos1110.CoprimeHoles

end Cut

section Cases

namespace Erdos1110.CoprimeHoles

open Finset Filter Topology
open scoped Classical

variable {p q n : ℕ}

/-- A new counterexample can avoid any finite set of primes away from the bases. -/
def Fresh (p q : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → D.Coprime (p*q) →
    ∃ n : ℕ, 1 < n ∧ n.Coprime (p*q) ∧ n.Coprime D ∧
      Everywhere p q n ∧ ¬Representable p q n

theorem Fresh.swap (h : Fresh p q) : Fresh q p := by
  intro D hD hu
  rw [Nat.mul_comm q p] at hu
  obtain ⟨n, hn, hb, hm, he, hr⟩ := h D hD hu
  rw [Nat.mul_comm p q] at hb
  exact ⟨n, hn, hb, hm, he.swap, fun hs => hr hs.swap⟩

theorem unit_swap (h : UnitFull p q) : UnitFull q p := by
  unfold UnitFull at *
  refine h.congr' (Eventually.of_forall fun N => ?_)
  have he : (Icc 1 N).filter (fun n => unitSet p q n ∧ ¬ Representable p q n) =
      (Icc 1 N).filter (fun n => unitSet q p n ∧ ¬ Representable q p n) := by
    exact filter_congr fun _ _ => and_congr (and_comm) (not_congr representable_swap)
  rw [he]

/-- In the zero-density case the finite test leaves a whole progression
in which almost every number is a counterexample. -/
theorem fresh_zero (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hz : HasRepresentedDensity p q 0) : Fresh p q := by
  intro D hD _
  obtain ⟨A, hA, hf⟩ := finite_test hp hq hc
  obtain ⟨n, hn, he, hr⟩ := avoid_ap (P := Representable p q) hz 1 ((p*q)^A*D)
    Nat.zero_lt_one (by positivity)
  have ht := he.of_mul_right D
  have hb : n.Coprime (p*q) :=
    (ht.of_dvd (dvd_pow_self _ hA.ne')).gcd_eq.trans (Nat.coprime_one_left _)
  have hm : n.Coprime D := (he.of_mul_left _).gcd_eq.trans (Nat.coprime_one_left _)
  exact ⟨n, hn, hb, hm, (hf n hb).mpr
    ⟨1, Nat.zero_lt_one, ht.symm, (BoxRep.one p q).representable⟩, hr⟩

theorem fresh_of_cut {e b c L w : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hf : UnitFull p q) (ho : Obstruction p q c L)
    (h1 : 1 < c) (hgap : c < (p-1)*L) (hb : c ≡ q^b [MOD p])
    (hw : p^e+c ∣ (p*q)^w) : Fresh p q := by
  intro D hD hu
  have hs := Nat.Coprime.of_dvd_left hw (hu.symm.pow_left w)
  obtain ⟨n, hn, hm, ha, hr⟩ := exceptional hp hq hc hD hu ho h1 hgap hb hs
  have ht := ha.unit hc
  exact ⟨n, hn, ht.1.1.mul_right ht.2.1, hm, everywhere_of_unitFull hp hq hf ht, hr⟩

/-- The five applications, ordered as in the density theorem. -/
theorem cases_ordered (hp : 1 < p) (h : p < q) (hc : p.Coprime q) :
    HasRepresentedDensity p q 0 ∨ (UnitFull p q ∧ ((p = 2 ∧ q = 3) ∨ Fresh p q)) := by
  by_cases he : p = 2 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := he
    refine Or.inr ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    unfold UnitFull
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    simp [complete_23]
  by_cases h25 : p = 2 ∧ q = 5
  · obtain ⟨rfl, rfl⟩ := h25
    have H := priced_alphabets_25.unitFull (by decide) (by decide) (by decide)
      (by decide) (by decide) frontBasis25 frontBasis52
    refine Or.inr ⟨H, Or.inr (Fresh.swap ?_)⟩
    exact fresh_of_cut (e := 0) (b := 3) (w := 2) (by decide) (by decide) (by decide)
      (unit_swap H) obstruction52 (by decide) (by decide) (by decide) (by decide)
  by_cases h27 : p = 2 ∧ q = 7
  · obtain ⟨rfl, rfl⟩ := h27
    have H := priced_alphabets_27.unitFull (by decide) (by decide) (by decide)
      (by decide) (by decide) frontBasis27 frontBasis72
    refine Or.inr ⟨H, Or.inr (Fresh.swap ?_)⟩
    exact fresh_of_cut (e := 1) (b := 2) (w := 5) (by decide) (by decide) (by decide)
      (unit_swap H) obstruction72 (by decide) (by decide) (by decide) (by decide)
  by_cases h29 : p = 2 ∧ q = 9
  · obtain ⟨rfl, rfl⟩ := h29
    have H := priced_alphabets_29.unitFull (by decide) (by decide) (by decide)
      (by decide) (by decide) frontBasis29 frontBasis92
    refine Or.inr ⟨H, Or.inr (Fresh.swap ?_)⟩
    exact fresh_of_cut (e := 0) (b := 5) (w := 1) (by decide) (by decide) (by decide)
      (unit_swap H) obstruction92 (by decide) (by decide) (by decide) (by decide)
  by_cases h34 : p = 3 ∧ q = 4
  · obtain ⟨rfl, rfl⟩ := h34
    have H := priced_alphabets_34.unitFull (by decide) (by decide) (by decide)
      (by decide) (by decide) frontBasis34 frontBasis43
    refine Or.inr ⟨H, Or.inr (Fresh.swap ?_)⟩
    exact fresh_of_cut (e := 0) (b := 0) (w := 1) (by decide) (by decide) (by decide)
      (unit_swap H) obstruction43 (by decide) (by decide) (by decide) (by decide)
  by_cases h35 : p = 3 ∧ q = 5
  · obtain ⟨rfl, rfl⟩ := h35
    have H := priced_alphabets_35.unitFull (by decide) (by decide) (by decide)
      (by decide) (by decide) frontBasis35 frontBasis53
    refine Or.inr ⟨H, Or.inr (Fresh.swap ?_)⟩
    exact fresh_of_cut (e := 0) (b := 3) (w := 1) (by decide) (by decide) (by decide)
      (unit_swap H) obstruction53 (by decide) (by decide) (by decide) (by decide)
  apply Or.inl
  have h0 : orderedDensity p q = 0 := by
    unfold orderedDensity
    split_ifs <;> first | rfl | omega
  rw [← h0]
  exact density_ordered hp h.le hc

theorem regimes (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    HasRepresentedDensity p q 0 ∨
      (UnitFull p q ∧ ((min p q = 2 ∧ max p q = 3) ∨ Fresh p q)) := by
  rcases lt_trichotomy p q with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact cases_ordered hp h hc
  · subst q
    exact (hp.ne' ((Nat.coprime_self _).mp hc)).elim
  · rw [min_eq_right h.le, max_eq_left h.le]
    rcases cases_ordered hq h hc.symm with hz | ⟨hu, he⟩
    · exact Or.inl hz.swap
    · exact Or.inr ⟨unit_swap hu, he.imp_right Fresh.swap⟩

end Erdos1110.CoprimeHoles

end Cases

section LocalCount

namespace Erdos1110.CoprimeHoles

open Finset Filter Topology UniformLift
open scoped Classical

variable {p q n : ℕ}

/-- Representability modulo every positive integer. -/
def Local (p q n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ t : ℕ, t ≡ n [MOD m] ∧ Representable p q t

/-- A witness for each modulus implies arbitrarily large witnesses. -/
theorem local_iff (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) (hn : 0 < n) :
    Local p q n ↔ Everywhere p q n := by
  constructor
  · intro h m B hm
    obtain ⟨t, ht, hr⟩ := h (m*(n+1)) (by positivity)
    have ht0 : 0 < t := by
      by_contra! h0
      have he := (ht.of_mul_left m).eq_of_lt_of_lt (by omega) (Nat.lt_succ_self n)
      omega
    obtain ⟨s, hs, he, hg⟩ := everywhere_of_rep hp hq hc ht0 hr m B hm
    exact ⟨s, hs, he.trans (ht.of_mul_right _), hg⟩
  · intro h m hm
    obtain ⟨t, _, he, hr⟩ := h m 0 hm
    exact ⟨t, he, hr⟩

theorem Local.swap (h : Local p q n) : Local q p n := by
  intro m hm
  obtain ⟨t, he, hr⟩ := h m hm
  exact ⟨t, he, hr.swap⟩

theorem rep_local (h : Representable p q n) : Local p q n :=
  fun _ _ => ⟨n, Nat.ModEq.refl _, h⟩

/-- The local units form a periodic set containing the class of 1. -/
theorem local_period (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ A : ℕ, 0 < A ∧
      (∀ n : ℕ, n.Coprime (p*q) → (Local p q n ↔
        ∃ t : ℕ, 0 < t ∧ t ≡ n [MOD (p*q)^A] ∧ Representable p q t)) ∧
      (∀ n : ℕ, localUnit p q (n+(p*q)^A) ↔ localUnit p q n) := by
  obtain ⟨A, hA, test⟩ := finite_test hp hq hc
  refine ⟨A, hA, fun n hn => ?_, fun n => ?_⟩
  · have hpos : 0 < n := by
      by_contra! h0
      have h1 := Nat.eq_one_of_dvd_coprimes hn (show p ∣ n by rw [show n = 0 by omega]; exact dvd_zero _)
        (dvd_mul_right _ _)
      omega
    exact (local_iff hp hq hc hpos).trans (test n hn)
  · have he : n+(p*q)^A ≡ n [MOD (p*q)^A] := Nat.add_modEq_left_iff.mpr dvd_rfl
    have hu : (n+(p*q)^A).Coprime (p*q) ↔ n.Coprime (p*q) := by
      unfold Nat.Coprime
      rw [(he.of_dvd (dvd_pow_self _ hA.ne')).gcd_eq]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨t, ht, hg, hr⟩ := (test _ ha).mp hb
      exact ⟨hu.mp ha, (test _ (hu.mp ha)).mpr ⟨t, ht, hg.trans he, hr⟩⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨t, ht, hg, hr⟩ := (test _ ha).mp hb
      exact ⟨hu.mpr ha, (test _ (hu.mpr ha)).mpr ⟨t, ht, hg.trans he.symm, hr⟩⟩

theorem local_density (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    ∃ A : ℕ, 0 < A ∧
      (∀ n : ℕ, n.Coprime (p*q) → (Local p q n ↔
        ∃ t : ℕ, 0 < t ∧ t ≡ n [MOD (p*q)^A] ∧ Representable p q t)) ∧
      let M := (p*q)^A
      let U := ((Icc 1 M).filter fun n => n.Coprime (p*q) ∧ Local p q n).card
      let e := (U : ℝ) * p * q / ((M : ℝ) * (p-1 : ℝ) * (q-1 : ℝ))
      0 < e ∧ Tendsto (fun N : ℕ => (tally (Local p q) N : ℝ) / N) atTop (𝓝 e) := by
  obtain ⟨A, hA, ht, hper⟩ := local_period hp hq hc
  let M := (p*q)^A
  have hM : 0 < M := by unfold M; positivity
  have hcount : ((Icc 1 M).filter fun n => n.Coprime (p*q) ∧ Local p q n).card =
      tally (localUnit p q) M := by
    unfold tally
    exact congrArg Finset.card (filter_congr fun _ hn => and_congr_right fun _ =>
      local_iff hp hq hc (mem_Icc.mp hn).1)
  have h₁ : 0 < tally (localUnit p q) M := by
    rw [← hcount]
    exact Finset.card_pos.mpr ⟨1, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨le_rfl, hM⟩, Nat.coprime_one_left _, rep_local (BoxRep.one p q).representable⟩⟩
  refine ⟨A, hA, ht, ?_⟩
  dsimp only
  rw [hcount]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  refine ⟨by positivity, ?_⟩
  have hl := periodic_layers (P := localUnit p q) hp hq hc hM (fun _ hu => hu.1) hper
  refine hl.congr' (Eventually.of_forall fun N => ?_)
  have hv : tally (layer q (layer p (localUnit p q))) N = tally (Local p q) N := by
    unfold tally
    refine congrArg Finset.card (filter_congr fun n hn => ?_)
    have hn' : 0 < n := (mem_Icc.mp hn).1
    exact ((local_iff hp hq hc hn').trans (everywhere_iff_layers hp hq hc hn')).symm
  rw [hv]

end Erdos1110.CoprimeHoles

end LocalCount

section Difference

namespace Erdos1110.CoprimeHoles

open UniformLift Finset Filter Topology
open scoped Classical

variable {p q n : ℕ} {d e : ℝ}

/-- For pairs of positive density the leading residues decide the entire
congruence question. -/
theorem local_iff_eligible (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (h : UnitFull p q) (hn : 0 < n) : Local p q n ↔ eligible p q n := by
  rw [local_iff hp hq hc hn]
  refine ⟨everywhere_eligible hp hq hc hn, ?_⟩
  rintro ⟨j, v, ⟨i, u, hu, hv⟩, he⟩
  exact (everywhere_iff_layers hp hq hc hn).mpr
    ⟨j, v, ⟨i, u, ⟨hu.1.1.mul_right hu.2.1, everywhere_of_unitFull hp hq h hu⟩, hv⟩, he⟩

private theorem from_local (hp : 1 < p) (hq : 3 ≤ q) (hc : p.Coprime q)
    (h : UnitFull p q) (hl : Tendsto (fun N : ℕ => (tally (Local p q) N : ℝ) / N)
      atTop (𝓝 e)) : HasRepresentedDensity p q e := by
  apply h.density_of_split (E := eligible p q) hp hq (UniformLift.split hp (by omega))
    (UniformLift.sub hp (by omega) hc)
  refine hl.congr' (Eventually.of_forall fun N => ?_)
  have he : (Icc 1 N).filter (Local p q) = (Icc 1 N).filter (eligible p q) :=
    filter_congr fun n hn => local_iff_eligible hp (by omega) hc h (mem_Icc.mp hn).1
  unfold tally
  rw [he]

/-- The limiting proportion passing every congruence test agrees with the
actual density precisely in the positive-density cases. -/
theorem discrepancy (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hd : HasRepresentedDensity p q d) (he : 0 < e)
    (hl : Tendsto (fun N : ℕ => (tally (Local p q) N : ℝ) / N) atTop (𝓝 e)) :
    Tendsto (fun N : ℕ =>
        (((Icc 1 N).filter fun n => Local p q n ∧ ¬Representable p q n).card : ℝ) / N)
      atTop (𝓝 (e-d)) ∧ (e = d ↔ 0 < d) := by
  unfold HasRepresentedDensity at hd
  constructor
  · refine (hl.sub hd).congr' (Eventually.of_forall fun N => ?_)
    have hf : ((Icc 1 N).filter (Local p q)).filter (Representable p q) =
        (Icc 1 N).filter (Representable p q) := by
      rw [filter_filter]
      exact filter_congr fun _ _ => and_iff_right_of_imp rep_local
    have hsum := ((Icc 1 N).filter (Local p q)).card_filter_add_card_filter_not (Representable p q)
    rw [hf, filter_filter] at hsum
    dsimp only [tally, count]
    rw [← sub_div, ← hsum, Nat.cast_add, add_sub_cancel_left]
  · refine ⟨fun h => h ▸ he, fun h => ?_⟩
    rcases regimes hp hq hc with hz | ⟨hf, _⟩
    · exact (h.ne' (tendsto_nhds_unique hd hz)).elim
    have hr : HasRepresentedDensity p q e := by
      by_cases hq' : 3 ≤ q
      · exact from_local hp hq' hc hf hl
      have hp' : 3 ≤ p := by
        have hne : p ≠ q := by
          rintro rfl
          exact hp.ne' ((Nat.coprime_self _).mp hc)
        omega
      have hj : Local p q = Local q p := funext fun _ => propext ⟨Local.swap, Local.swap⟩
      rw [hj] at hl
      exact (from_local hq hp' hc.symm (unit_swap hf) hl).swap
    exact tendsto_nhds_unique hr hd

end Erdos1110.CoprimeHoles

end Difference

section StrongFamilies

namespace Erdos1110.CoprimeHoles

open Finset

variable {p q : ℕ}

/-- The modulus can also contain primes dividing the two bases. -/
theorem avoid (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hne : ¬(min p q = 2 ∧ max p q = 3)) (M : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, 1 < n ∧ n.Coprime (p*q) ∧ n.Coprime M ∧
      Everywhere p q n ∧ ¬Representable p q n := by
  have hf : Fresh p q := by
    rcases regimes hp hq hc with hz | ⟨_, he⟩
    · exact fresh_zero hp hq hc hz
    · exact he.resolve_left hne
  obtain ⟨k, D, hD, hd, hm⟩ := split_modulus hp hq hM
  obtain ⟨n, hn, hb, hu, ht, hr⟩ := hf D hD hd
  exact ⟨n, hn, hb, Nat.Coprime.of_dvd_right hm ((hb.pow_right k).mul_right hu), ht, hr⟩

/-- Avoid any given finite set of prime factors while constructing the family. -/
theorem families (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hne : ¬(min p q = 2 ∧ max p q = 3)) (M : ℕ) (hM : 0 < M) :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, 1 < n ∧ n.Coprime (p*q*M) ∧ Everywhere p q n ∧ ¬Representable p q n := by
  let P (n : ℕ) := 1 < n ∧ n.Coprime (p*q*M) ∧ Everywhere p q n ∧ ¬Representable p q n
  have step (s : Finset ℕ) (hs : ∀ n ∈ s, P n) : ∃ y, P y ∧ ∀ x ∈ s, x.Coprime y := by
    have hs' : 0 < s.prod id := prod_pos fun x hx => Nat.zero_lt_of_lt (hs x hx).1
    obtain ⟨y, hy, hb, hu, hr⟩ := avoid hp hq hc hne (M * s.prod id) (Nat.mul_pos hM hs')
    obtain ⟨hm, ht⟩ := Nat.coprime_mul_iff_right.mp hu
    exact ⟨y, ⟨hy, hb.mul_right hm, hr⟩, fun x hx => (Nat.coprime_prod_right_iff.mp ht x hx).symm⟩
  obtain ⟨f, hf, hrel⟩ := exists_seq_of_forall_finset_exists' P Nat.Coprime step
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne'
    have hh : (f i).Coprime (f j) := hrel hne'
    rw [← he, Nat.coprime_self] at hh
    exact (hf i).1.ne' hh
  refine ⟨Set.range f, Set.infinite_range_of_injective hinj, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hrel (ne_of_apply_ne f hij)
  · rintro _ ⟨i, rfl⟩
    exact hf i

end Erdos1110.CoprimeHoles

/- The statement of Formal Conjectures problem 1110, with the same predicate
in the shared namespace of the density project. See the Apache 2.0 notice. -/
theorem Erdos1110.erdos_1110 :
    ∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬Erdos1110.Representable p q n := by
  intro p q h hq hc hne
  obtain ⟨A, ha, ht, hr⟩ :=
    Erdos1110.CoprimeHoles.families (by omega : 1 < p) hq hc (by omega) 1 Nat.zero_lt_one
  exact ⟨A, ha, ht, fun n hn => (hr n hn).2.2.2⟩

end StrongFamilies

section Example

open Filter Topology Erdos1110 Erdos1110.CoprimeHoles
open scoped Classical

/-- Every residue class contains arbitrarily large represented integers
exactly when the powers of each base supply all nonzero digits of the other. -/
theorem ErdosLewin.every_residue (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) :
    (∀ n m B : ℕ, 0 < m → ∃ t : ℕ, B < t ∧ t ≡ n [MOD m] ∧ Representable p q t) ↔
    (∀ r : ℕ, r < p → r = 0 ∨ ∃ j : ℕ, r ≡ q^j [MOD p]) ∧
    (∀ r : ℕ, r < q → r = 0 ∨ ∃ j : ℕ, r ≡ p^j [MOD q]) := by
  change (∀ n, Everywhere p q n) ↔ AllDigits p q ∧ AllDigits q p
  constructor
  · intro h
    exact ⟨digits_required hp hq hc (fun n _ => h n),
      digits_required hq hp hc.symm (fun n _ => (h n).swap)⟩
  · rintro ⟨hd, hd'⟩ n m B hm
    obtain ⟨t, ht, he, hr⟩ := all_local hp hq hc hd hd' (n+m) (by omega) m B hm
    exact ⟨t, ht, he.trans (show n+m ≡ n [MOD m] from Nat.add_mod_right n m), hr⟩

/-- For bases 2 and 11 all congruence tests succeed, yet a set of
density one has no representation. -/
theorem ErdosLewin.local_211 :
    HasRepresentedDensity 2 11 0 ∧ (∀ n : ℕ, Everywhere 2 11 n) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter fun n => Local 2 11 n ∧ ¬ Representable 2 11 n).card : ℝ) / N)
      atTop (𝓝 1) := by
  have hc : Nat.Coprime 2 11 := by decide
  have h : ∀ n, Everywhere 2 11 n :=
    (ErdosLewin.every_residue 2 11 le_rfl (by decide) hc).mpr ⟨digits211, digits112⟩
  refine ⟨density_classification le_rfl (by decide) hc, h, ?_⟩
  have he (n : ℕ) : Local 2 11 n := by
    intro m hm
    obtain ⟨t, _, he, hr⟩ := h n m 0 hm
    exact ⟨t, he, hr⟩
  have hd := nonrepresentable_density le_rfl (by decide) hc
  rw [show densityValue 2 11 = 0 by rfl, sub_zero] at hd
  simpa only [he, true_and] using hd

end Example

open Filter Topology
open scoped Classical
open Erdos1110.CoprimeHoles

/-- Both questions of Erdős and Lewin, including a local–global refinement.
The unit test has finite exponent bounds. Every member of the family at the
end fails exact representation but passes every congruence test. -/
theorem ErdosLewin.full_problem (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) :
    let represented := fun n : ℕ =>
      ∃ s : Finset ℕ, (s : Set ℕ) ⊆ {x | ∃ i j : ℕ, x = p ^ i * q ^ j} ∧
        IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n
    let locally := fun n : ℕ =>
      ∀ m : ℕ, 0 < m → ∃ t : ℕ, t ≡ n [MOD m] ∧ represented t
    let a := min p q
    let b := max p q
    let d : ℝ :=
      if a = 2 then
        if b = 3 ∨ b = 5 then 1 else if b = 7 then 1 / 2 else if b = 9 then 3 / 4 else 0
      else if a = 3 then
        if b = 4 then 1 / 3 else if b = 5 then 1 else 0
      else 0
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter represented).card : ℝ) / N)
      atTop (𝓝 d) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter fun n => ¬ represented n).card : ℝ) / N)
      atTop (𝓝 (1 - d)) ∧
    (∃ A : ℕ, 0 < A ∧
      let M := (p*q)^A
      let U := ((Finset.Icc 1 M).filter fun n => n.Coprime (p*q) ∧ locally n).card
      let e := (U : ℝ) * p * q / ((M : ℝ) * (p-1 : ℝ) * (q-1 : ℝ))
      (∀ n : ℕ, n.Coprime (p*q) → (locally n ↔
        ∃ s : Finset ℕ, (s : Set ℕ) ⊆ {x | ∃ i j : ℕ,
          i < A + (2*A+1)*(q^A).totient ∧ j < A + (2*A+1)*(p^A).totient ∧
            x = p^i * q^j} ∧ IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id ≡ n [MOD M])) ∧
      0 < e ∧ Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter locally).card : ℝ) / N)
        atTop (𝓝 e) ∧
      Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter fun n => locally n ∧ ¬represented n).card : ℝ) / N)
        atTop (𝓝 (e-d)) ∧ (e = d ↔ 0 < d)) ∧
    (a = 2 ∧ b = 3 → ∀ n, represented n) ∧
    (¬(a = 2 ∧ b = 3) → ∀ D : ℕ, 0 < D →
      ∃ S : Set ℕ, S.Infinite ∧ S.Pairwise Nat.Coprime ∧
        ∀ n ∈ S, 1 < n ∧ n.Coprime (p*q*D) ∧
          (∀ m B : ℕ, 0 < m → ∃ t : ℕ, B < t ∧ t ≡ n [MOD m] ∧ represented t) ∧
          ¬represented n) := by
  obtain ⟨h₁, h₂⟩ := ErdosLewin.densities p q hp hq hc
  obtain ⟨A, hA, test, he, hl⟩ := local_density hp hq hc
  have hd := Erdos1110.density_classification hp hq hc
  have hg := discrepancy hp hq hc hd he hl
  refine ⟨h₁, h₂, ⟨A, hA, ?_, he, hl, hg⟩, ?_, families hp hq hc⟩
  · intro n hn
    constructor
    · intro h
      obtain ⟨t, _, hmod, hr⟩ := (test n hn).mp h
      obtain ⟨v, hv, S, hS, ha, rfl⟩ := rebox (A := A) hp hq hc hr
      exact ⟨S, hS, ha, hv.trans hmod⟩
    · rintro ⟨S, hS, ha, hmod⟩
      apply (test n hn).mpr
      have hpos : 0 < S.sum id := by
        have hu : (S.sum id).Coprime (p*q) :=
          (hmod.of_dvd (dvd_pow_self _ hA.ne')).gcd_eq.trans hn
        by_contra! h0
        have hdv : p ∣ S.sum id := by rw [show S.sum id = 0 by omega]; exact dvd_zero _
        have := Nat.eq_one_of_dvd_coprimes hu hdv (dvd_mul_right _ _)
        omega
      refine ⟨S.sum id, hpos, hmod, S, ?_, ha, rfl⟩
      intro x hx
      obtain ⟨i, j, _, _, h⟩ := hS hx
      exact ⟨i, j, h⟩
  · intro he n
    rcases show p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2 by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Erdos1110.complete_23 n
    · exact (Erdos1110.complete_23 n).swap

#print axioms Erdos1110.erdos_1110
#print axioms ErdosLewin.every_residue
#print axioms ErdosLewin.local_211
#print axioms ErdosLewin.full_problem
