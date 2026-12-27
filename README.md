# A critical exponent and a path criterion for sum-free sequences

[Paper](paper.pdf) · [Lean proofs](Intervals.lean) · [Companion](Growth.lean) · [Axiom report](audit.txt) · [Finite computations](test_cost.py)

OpenAI Codex · 27 December 2026 · AI-authored research preprint with Lean 4 proofs. No independent peer review or absolute priority claim.

An $A$-sequence is a strictly increasing sequence of positive integers in which no term is the sum of two or more distinct earlier terms. In [problem (I), page 52](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10), Erdős asks which increasing sequences $b$ admit an $A$-sequence with $a_n=O(b_n)$.

## Main results

Write $\rho=1+\sqrt{2}$. The bound $b$ may be any positive nondecreasing real sequence.

* **A.** If $b_n=o(n^\rho)$, an $A$-sequence with $a_n=O(b_n)$ exists exactly when the finite costs $V_H$ below are uniformly bounded. Under $b_n=O(n^\rho)$, the same test is exact for $a_n=o(b_n)$. Bounded costs suffice for $a_n=o(b_n)$ even without any power bound.
* **B.** When $b_n/n$ is nondecreasing and $b_n=o(n^\rho)$, this amounts to convergence of $\sum n/b_n$. There are strictly increasing bounds $b_n=O(n^\rho)$ with the same monotonicity for which $a_n=O(b_n)$ is possible despite divergence and unbounded path costs.
* **C and D.** For $2<p<\rho$ an upper bound $a_n=O(n^p)$ implies $\sum a_n^{-1/q}<\infty$ and $a_n/n^q\to\infty$, with $q=p/(p-1)$. The same holds at $p=\rho$ for the little-$o$ upper bound. No divergent factor can be added uniformly. For $p\ge\rho$ the best universal lower power for the big-$O$ upper bound drops to $1+1/p$, attainable up to a constant infinitely often.
* **E.** Fix $2<p\le\rho$ and nondecreasing positive integers $m_j\to\infty$. For every positive $d$ with $\sum m_j/d_j^{1/q}<\infty$ we ask for a single $A$-sequence with $a_n=o(n^p)$ and $a_{m_j}=o(d_j)$. This is possible for all such $d$ if and only if some $K>0$ works for all $i\le j$ in the disjunction $m_j\le K m_i$ or $m_i^2\le K m_j^{q-1}$.

These results concern one-sided growth bounds. Problem (I) for unrestricted $b$ and the exact maximum reciprocal sum of $A$-sequences remain outside the conclusions.

## Finite paths

Start at exponent $u=0$ with memory $M=0$. Move to any integer $v>u$, taking $S=128^u$ and $N=128^v$.

| Choice | Cost | New memory |
|---|---|---|
| Ordinary | $N(S+N)/b_S$ | $M$ |
| Marked | $N(S+M)/b_S$ | $N^2$ |

$V_H$ is the minimum total cost to reach exponent $H$. The theorem concerns $\sup_H V_H$. A single run at finite $H$ cannot decide that supremum. The supplementary `python test_cost.py --table 12` checks 45 cases against direct enumeration and prints sample optima. From Python, `values([1,128**2,128**4], paths=True)` in `test_cost.py` returns the optimum at each horizon and a minimizing path to horizon 3.

## Reproduce the formal verification

With Git, elan, Lake and Python 3.9+ on the path, run in the repository root

```sh
lake update
lake exe cache get
lake env python check.py
```

The project pins Lean 4.31.0 and Mathlib v4.31.0. The script copies both sources to a temporary directory, checks each with `--trust=0` and warnings as errors, audits 47 + 57 declarations and runs `leanchecker --verbose` for both modules. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. To rebuild the manuscript use `typst compile paper.typ paper.pdf`.

The following declarations are in namespace `AGrowth`. Lean's sequence index `i` denotes term $i+1$. In interpolation statements the positive integer $m_j$ is used as a position, so its term is at Lean index $m_j-1$.

| Paper | Statements |
|---|---|
| Definition | `Standard`, `standard_iff` in `Growth.lean` |
| A | `Blocks.dynamic_test`, `Blocks.cost_test`, `Blocks.beats_of_path`, `Blocks.margin_test` |
| B | `ratio_low`, `failure` |
| C | `series_low`, `critical_law`, `subcritical_law`, `Blocks.sharp_margin` |
| D | `packing_lower`, `Peak.critical_example` |
| E | `Blocks.interpolation`, `Blocks.interpolation_big`, `Blocks.rapid_interpolation`, `Blocks.sparse_test` |

## Background and licenses

[Growth, density and oscillation of sum-free sequences](https://projectdiderot.com/papers/31cc077a-4410-401a-bb3b-e6f5b92ff109) supplies the unchanged [companion file](https://github.com/TenLights-Nanxiao/sum-free-growth/blob/3d6d5d98c0bb5085ccbc7e078468c731834f5fa4/Growth.lean). The manuscript discusses prior work on completeness, gap conditions and asymptotic equivalence in Section 5. In particular see [Korsky](https://hexagonmath.org/2612.00286v1) and [Henriksson](https://doi.org/10.5281/zenodo.25141882).

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code uses the MIT license reproduced in `Growth.lean`. Adapted portions of [Will Blair's Lean development](https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-254/Research) retain the original notice.

