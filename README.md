# Erdős Problem #36: fourteen exact values of OEIS A393584, from a(41) = 16 to a(113) = 44

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25450514.svg)](https://doi.org/10.5281/zenodo.25450514)

Fourteen new exact values of [OEIS A393584](https://oeis.org/A393584), the finite version of the
Erdős minimum overlap problem ([Erdős Problem #36](https://www.erdosproblems.com/36)).
Each one is checked in Lean 4. The one cited ingredient is J. P. Samar's published Lean theorem,
which enters as an explicit hypothesis.

## The problem

Split {1, 2, …, 2n} into two halves X and Y of n numbers each. For a difference k, count the
pairs (a, b) with a in X, b in Y and a − b = k. Let M be the largest of these counts over all k.
a(n) is the smallest M over all ways to split.

## Results

| n | a(n) | lower bound from | upper bound from |
|---|---|---|---|
| 41 | 16 | Samar: a(n) ≥ 0.38063623 n, so a(41) ≥ 15.60 (White's 0.379005 alone gives ≥ 15.53, also enough) | explicit split, max overlap 16 |
| 46 | 18 | same, a(46) ≥ 17.50 (White's 0.379005 alone gives ≥ 17.43, also enough) | explicit split, max overlap 18 |
| 50 | 20 | same, a(50) ≥ 19.03 | explicit split, max overlap 20 |
| 51 | 20 | same, a(51) ≥ 19.41 (White's 0.379005 alone gives ≥ 19.32, also enough) | explicit split, max overlap 20 |
| 58 | 23 | same, a(58) ≥ 22.07 | explicit split, max overlap 23 |
| 64 | 25 | same, a(64) ≥ 24.36 (White's 0.379005 alone gives ≥ 24.25, also enough) | explicit split, max overlap 25 |
| 69 | 27 | same, a(69) ≥ 26.26 (White's 0.379005 alone gives ≥ 26.15, also enough) | explicit split, max overlap 27 |
| 71 | 28 | same, a(71) ≥ 27.02 | explicit split, max overlap 28 |
| 74 | 29 | same, a(74) ≥ 28.16 (White's 0.379005 alone gives ≥ 28.04, also enough) | explicit split, max overlap 29 |
| 79 | 31 | same, a(79) ≥ 30.07 | explicit split, max overlap 31 |
| 87 | 34 | same, a(87) ≥ 33.11 | explicit split, max overlap 34 |
| 92 | 36 | same, a(92) ≥ 35.01 | explicit split, max overlap 36 |
| 100 | 39 | same, a(100) ≥ 38.06 | explicit split, max overlap 39 |
| 113 | 44 | same, a(113) ≥ 43.01 | explicit split, max overlap 44 |

The splits are in [`witnesses.txt`](witnesses.txt). They were found by simulated annealing; those of version 1.8 by parallel tempering ([`scripts/overlap_pt.c`](scripts/overlap_pt.c)) or a faster annealing program built on the same code.
a(50) ≤ 20 also follows from a(25) = 10 and a(2n) ≤ 2a(n). As of 26 Dec 2026, A393584 lists
a(1..33) and seven isolated values beyond 33, none of these. a(41) = 16, a(46) = 18, a(51) = 20, a(64) = 25, a(69) = 27 and a(74) = 29 need only the
peer-reviewed bound of White (2023); the other eight need Samar's bound.

## What is proved and what is cited

Proved here, in Lean 4, kernel-checked, standard axioms only (no `sorry`, no `native_decide`):

- `Erdos36.W41.le`, `W46.le`, `W50.le`, `W51.le`, `W58.le`, `W64.le`, `W69.le`, `W71.le`, `W74.le`, `W79.le`, `W87.le`, `W92.le`, `W100.le`, `W113.le`: `minOverlap n ≤ T` from the explicit splits
  ([`Erdos36Exact/Witness/`](Erdos36Exact/Witness/), bit-mask checker in [`Fast.lean`](Erdos36Exact/Fast.lean)).
- `Erdos36.M_le_minOverlap`: the formal-conjectures quantity `FC.M n` is at most our `minOverlap n`.
  [`Samar.lean`](Erdos36Exact/Samar.lean) copies the formal-conjectures definitions `Overlap`,
  `MaxOverlap`, `M` and `MinOverlapQuotient` word for word, in the namespace `Erdos36.FC`.
- `Erdos36.minOverlap_41`, `minOverlap_46`, `minOverlap_50`, `minOverlap_51`, `minOverlap_58`, `minOverlap_64`, `minOverlap_69`, `minOverlap_71`, `minOverlap_74`, `minOverlap_79`, `minOverlap_87`, `minOverlap_92`, `minOverlap_100`, `minOverlap_113`, each of the form
  `SamarBound → minOverlap n = T`.

Cited, not rebuilt here: `SamarBound` is the statement of `minOverlap_lower_bound`
(for every N ≥ 1, 0.38063623 ≤ M(N)/N). It is proved in Lean 4 by J. P. Samar,
[github.com/jsamar/erdos36-lower-bound-lean4](https://github.com/jsamar/erdos36-lower-bound-lean4),
commit `6cd32947f50778308988f564845b4fe4eabb715a` (6 Dec 2026), Palomar entry PALOMAR-2026-12-07-000006.
That build needs 32 to 48 GB of RAM per worker, so this repository takes the statement as a hypothesis
instead of importing it.

`minOverlap` ([`Defs.lean`](Erdos36Exact/Defs.lean)) is the sequence's definition. A split is a
`Finset ℕ` X ⊆ {1..2n} with |X| = n. Samar's `M` ranges over pairs of `Finset ℤ` that partition
[1, 2n]. Only the inequality `FC.M n ≤ minOverlap n` is needed, and it is proved.

## Check it

Lean (about 5 minutes once Mathlib is downloaded, 8 GB of disk):

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
lake exe cache get        # prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

Expected output of the last command:

```text
'Erdos36.minOverlap_41' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_50' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_51' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_58' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_69' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_71' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_74' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_79' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_92' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W41.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W46.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W50.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W51.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W58.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W69.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W71.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W74.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W79.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W92.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W64.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_87' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W87.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W100.le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.minOverlap_113' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos36.W113.le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Python, no Lean and no dependencies, in under a second:

```sh
python3 scripts/verify.py
```

It recounts every difference for each split and checks that T is the least integer ≥ 0.38063623 n.

Versions: Lean `v4.38.0-rc1`, Mathlib commit `e3c7d0258ad7dc260b06acaf9937f538dbd15898`
(pinned in `lake-manifest.json`).

## How to cite

Serigne Saliou Lo, *Erdős Problem #36: exact values of OEIS A393584 (Lean 4)*, Zenodo, 2026.
DOI: [10.5281/zenodo.25450514](https://doi.org/10.5281/zenodo.25450514) (all versions).
See also [`CITATION.cff`](CITATION.cff).

## Credits

- Searches, Lean proofs and write-up: Serigne Saliou Lo, ORCID [0009-0002-6889-5042](https://orcid.org/0009-0002-6889-5042), saliou@zaleo.dev.
- Lower bound: J. P. Samar (Lean proof above). It builds on E. P. White, Acta Arith. 208 (2023),
  [arXiv:2201.05704](https://arxiv.org/abs/2201.05704), and on the 2026 certificates collected at
  [teorth.github.io/optimizationproblems/constants/1b.html](https://teorth.github.io/optimizationproblems/constants/1b.html).
- Definitions: [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
  `FormalConjectures/ErdosProblems/36.lean`.
- The reduction a(kn) ≤ k·a(n) and the use of the lower bound for single values follow the comments of
  Bert Dobbelaere and Chimdindu Denalex Orakwue in A393584.
- Searches, Lean files and checks: Serigne Saliou Lo, with AI assistance (Claude, Anthropic).
  The results were checked by the Lean kernel and by the independent script. They have not been peer-reviewed.

Apache-2.0, see [LICENSE](LICENSE).
