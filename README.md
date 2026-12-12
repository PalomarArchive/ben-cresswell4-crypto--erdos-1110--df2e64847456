# The density of sums of divisibility antichains

**Ben Cresswell** · Lean 4.36.0 · [Density paper](https://github.com/ben-cresswell4-crypto/erdos-1110/releases/download/v1.0.0/AntichainSums.pdf) · [Companion paper](https://github.com/ben-cresswell4-crypto/erdos-1110/releases/download/v1.0.0/LocalGlobal.pdf) · [Lean proof](Solution.lean) · [Proof index](docs/LeanIndex.md)

The exact natural densities below answer the density question in [Erdős problem 1110](https://www.erdosproblems.com/1110). The [combined theorem](Companion.lean#L1983) also gives infinitely many pairwise coprime exceptions that pass every congruence test for each pair of bases other than $\{2,3\}$.

For coprime integers $p,q>1$, form the set of products $p^i q^j$ with $i,j$ nonnegative integers. A positive integer is **represented** if it is a sum of distinct products such that no two divide one another. For instance, $13=9+4$ works for $(2,9)$. We count each integer once, however many representations it has.

The proportions of represented and nonrepresentable integers among $1,2,\ldots,N$ both converge as $N$ tends to infinity. The limits are symmetric in the two bases.

| Unordered pair | Represented | Nonrepresentable |
|---|---:|---:|
| $\{2,3\}$ | $1$ | $0$ |
| $\{2,5\}$ | $1$ | $0$ |
| $\{2,7\}$ | $1/2$ | $1/2$ |
| $\{2,9\}$ | $3/4$ | $1/4$ |
| $\{3,4\}$ | $1/3$ | $2/3$ |
| $\{3,5\}$ | $1$ | $0$ |
| All other coprime pairs | $0$ | $1$ |

[Erdős and Lewin](https://www.jstor.org/stable/2153618) give the induction for the complete pair $\{2,3\}$ in Proposition 1 and ask about the other pairs on p. 840. [Yu and Chen](https://doi.org/10.1016/j.jnt.2021.09.018) proved the last row in Theorem 1.1. Their **Conjecture 1.5** predicted zero represented density for the five pairs between these two cases. Each of those five limits is positive. Earlier lower bounds include those of [Ding, Li, Liu and Zhang](https://www.researchgate.net/publication/412318018_On_a_problem_on_d-complete_sequences) for $\{2,5\}$ and Bécart for [$\{2,7\}$](https://github.com/Jrbecart-uo/erdos-1110-72/blob/f26cb9a2506fef170b110b6226fe294d1b9d04e8/README.md) and [$\{3,4\}$](https://github.com/Jrbecart-uo/erdos-1110-72/blob/f26cb9a2506fef170b110b6226fe294d1b9d04e8/4-3/README.md).

## Local and global representation

An integer passes every congruence test if its residue class modulo each positive integer contains a represented integer. For integers coprime to $pq$, one modulus depending only on $p,q$ suffices. This gives a finite formula for the density of the integers that pass every test. For example, with bases $2,11$, **every residue class modulo every positive integer contains arbitrarily large represented integers**, although the represented set has density zero.

[Yu and Chen](https://doi.org/10.1016/j.jnt.2021.09.018) and [Kamegai](https://apiros3.github.io/Notes/publication/pairwise-coprime-nonrepresentable-integers.pdf) established the existence of infinite pairwise coprime families of nonrepresentable integers outside the complete pair. For any fixed positive integer $D$, we can choose such a family so that every member passes every congruence test and is coprime to $pqD$.

## Checking the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. From the project root, run

```sh
lake exe cache get
lake build Companion
```

The [manifest](lake-manifest.json) pins [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). `Companion` imports `Solution`, so this builds the formal results of both papers. The proofs have no placeholders. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. The kernel checks the [numerical certificates](Erdos1110/Certificates.lean) directly.

| Result | Lean declaration |
|---|---|
| Exact densities of represented and nonrepresentable integers | [`ErdosLewin.densities`](Solution.lean#L30) |
| Both questions and the congruence refinement | [`ErdosLewin.full_problem`](Companion.lean#L1983) |
| Criterion for all residue classes | [`ErdosLewin.every_residue`](Companion.lean#L1942) |
| Bases 2 and 11 | [`ErdosLewin.local_211`](Companion.lean#L1957) |

For a separate comparison of the **density theorem**, [Challenge.lean](Challenge.lean) supplies the statement with one deliberate `sorry` for the [Palomar comparator](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md). Neither proof imports it. On Linux with bubblewrap available, run

```sh
lake build
lake comparator --config comparator.json
```

## Credits and licence

Ben Cresswell directed the research. OpenAI ChatGPT, including GPT-6 Pro, and Anthropic Claude assisted with the mathematics. OpenAI Codex (GPT-6) contributed substantially to the proof, Lean formalisation and exposition. See [formalization.yaml](formalization.yaml) for attribution and scope.

The Lean project is distributed under the [Apache License, Version 2.0](LICENSE). The generating set, representability predicate and pairwise coprimality statement adapt material from Formal Conjectures. See [NOTICE](NOTICE).
