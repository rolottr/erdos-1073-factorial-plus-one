# Erdős #1073 · Composite divisors of n! + 1

**Partial results in Lean 4 · v0.1.0**

Nicolas Fernando Martini <nmartini.dev@gmail.com>

[Erdős problem #1073](https://www.erdosproblems.com/1073) asks how many distinct composite integers $u<x$ divide $n!+1$ for some natural number $n$. Write $A(x)$ for that count. Does $A(x) \le x^{o(1)}$?

**The question remains open.** This project proves equivalent growth tests, finite inequalities and conditional ways to disprove the conjecture. The required growth estimates remain unproved.

## What to count instead

Call a prime active at $Y$ if it belongs to a pair of primes $p\le q\le Y$ with $pq\mid n!+1$ for some $n$. A pair $(p,p)$ requires divisibility by $p^2$ in a single row. For example, $4!+1=25$ activates 5 at $Y=5$. The integer 25 enters $A(26)$ and is excluded from $A(25)$.

[Support.lean](Support.lean) contains one module with 42 theorems. All names below are in the namespace `Erdos1073`.

| Result | What it proves |
| --- | --- |
| `support_iff`, `count_le` | The question is equivalent to subpower growth of the number of active primes. Removing one prime factor at a time gives the reverse bound. |
| `cover`, `marked_iff_target` | Select a subset of primes and divide each row it meets by the gcd with their product. Counting the surviving primes uniformly over these subsets gives another equivalent test. |
| `digit_cover`, `digit_test` | It suffices to split primes by each binary digit and test both sides. A differing digit separates any two distinct partners. |
| `clipped_A`, `clipped_refutes` | Capping repeated prime and prime-square occurrences bounds the surplus over the number of rows. A fixed power surplus after scaling by the cap, at arbitrarily large cutoffs, would refute the conjecture. |
| `row_pairs`, `wilson_le`, `wilson_refutes` | One row gives a pair count. Polynomial growth along a subsequence of the count of eligible Wilson quotient pairs would also refute the conjecture. |

[Proof notes](PROOF.md) give the inequalities and examples. [Prior work](PRIOR_WORK.md) credits existing semiprime reductions, Wilson tests and stronger numerical enumerations. No priority claim is made.

## Exact statement

The local proposition `Target` uses a single real exponent function on the natural numbers that tends to zero and bounds the count at **every** natural cutoff. The witness $n$ ranges over all naturals, including zero. The definition counts each composite once. The theorem `target_iff_subpower` proves equivalence to eventual bounds $A(x)\le x^\varepsilon$ for every fixed $\varepsilon>0$.

The verifier fetches the two pinned Formal Conjectures files, checks their SHA-256 digests and compares the text of `Nat.Composite`, `A` and the proposition of `erdos_1073` with the local definitions. The upstream pin uses Lean 4.36.0. This standalone project uses Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The comparison establishes textual alignment only. The project neither imports nor proves the upstream theorem.

## Reproduce the checks

Use Linux with Git, Bash, curl, GNU coreutils, Python 3.10+ and [Elan](https://github.com/leanprover/elan). Network access is required for the pinned sources and the initial dependency download. From a fresh checkout run

```sh
lake exe cache get
./verify.sh
```

The script verifies the file hashes, checks statement alignment, removes the local build output and builds `Support`. It runs one `leanchecker` process per local module with `LEAN_NUM_THREADS=1` and checks `#print axioms` for all 62 named declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The verifier checks dependency revisions against the manifest and trusts their compiled modules. The original lockfile retains the package label `erdos_formal`. Lake builds the standalone package `support1073` from [lakefile.toml](lakefile.toml).

## Gate-0 finite checks

Both Python programs use the standard library. They compare integers or exact fractions for the mathematical tests. Rounded decimals are for reporting. The verifier regenerates both constants files in a temporary directory and compares them byte for byte.

- [Support](gate0/support/verify.py) checks 98,304 capped incidence inequalities on the exhaustive small grid. At $Y=1024$ it finds 83 active primes in 78 pairs. The negative control drops the square at row 4 and must exit with code 10.
- [Counts](gate0/counts/verify.py) compares a prime-based enumeration against a direct scan of every composite below 20,000, including each least witness. It finds $A(10000)=28$ and $A(20000)=36$, of which 35 in the latter count are semiprimes. It also checks 303 prime fibres through 2,000, 90 squarefree incidence cases, 16 resultants and three quadratic witnesses. Five faults tighten four bounds or supply a false witness. Each must be detected and both programs must pass their restored controls.

These computations test finite cases only. They establish no asymptotic estimate. See [CITATION.cff](CITATION.cff) for citation details and [LICENSE](LICENSE) for Apache-2.0 terms.
