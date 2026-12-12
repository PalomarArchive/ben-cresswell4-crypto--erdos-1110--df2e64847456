module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Erdos1110

public section

/-!
# The Erdős–Lewin density problem

For coprime bases greater than one, count each positive integer once if
it is the sum of a finite set of pairwise nondividing products of powers.
The exponents may be zero. Both the represented set and its complement
have natural densities. The first limit below gives the represented
proportion for every pair of bases, and the second gives the proportion
asked for in the density part of Erdős problem 1110.

The question about infinitely many pairwise coprime exceptions is separate.
See the accompanying bibliography for the results of Erdős and Lewin,
Yu and Chen, and the earlier lower bounds in the exceptional cases.
-/

open Filter Topology
open scoped Classical

/-- The exact natural densities of represented and nonrepresentable integers. -/
theorem ErdosLewin.densities (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) :
    let represented := fun n : ℕ =>
      ∃ s : Finset ℕ, (s : Set ℕ) ⊆ {x | ∃ i j : ℕ, x = p ^ i * q ^ j} ∧
        IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n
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
      atTop (𝓝 (1 - d)) :=
  ⟨Erdos1110.density_classification hp hq hc, Erdos1110.nonrepresentable_density hp hq hc⟩
