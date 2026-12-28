# Sharp `⌊n²/4⌋ + n - 3` Bound on Causal Intervals with Zero or Two Interior Elements (`N₂ + N₄`, `n ≥ 3`) and Global Minima of the 2D and 4D Benincasa–Dowker Actions

Standalone pure-kernel Lean 4 + Mathlib formalization (`EvenInteriorCausalIntervals`) proving all `11` of `11` compared theorems (`8` main results and `3` supporting propositions in the companion paper, covering all `10` of `10` companion-paper abstract claims) unconditionally with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

- **Companion page:** https://mathdiscoveries.org/results/even-interior-causal-intervals-bd-action-minima
- **Author:** Tyler B. Hughes (generated and checked by AI systems)
- **Referee status:** No human mathematician has yet refereed the proof.

## Compared Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

In the companion paper, these `11` compared declarations partition into `8` main results (`1`–`4`, `8`–`11`, all in the abstract) and `3` supporting propositions (`5`: `even_interior_n3`, omitted from the abstract; `6`–`7`: the two necessity witnesses, both in the abstract), covering all `10` of `10` companion-paper abstract claims. By contrast, the archived statement-fidelity manifest `EvenInteriorCausalIntervals/fidelity.json` tracks all `11` standalone claim-inventory entries (`C01`–`C11`) uniformly with `is_main: true` and `scope.summary` reporting `main 11/11, abstract 11/11` to record full `11`-of-`11` Comparator coverage rather than the companion paper's main-vs-supporting or abstract partition.

1. `EvenInteriorCausalIntervals.even_interior_causal_intervals_le`: for all `n ≥ 3` and every finite causal set `lt` on `Fin n`, `intervalCount lt 0 + intervalCount lt 2 ≤ n * n / 4 + n - 3` (`N₂ + N₄ ≤ ⌊n²/4⌋ + n - 3`, or `N₁ + N₃ ≤ ⌊n²/4⌋ + n - 3` in Benincasa–Dowker 2010 inclusive-interval indexing).
2. `EvenInteriorCausalIntervals.bd2_and_bd4_action_minima`: unconditional sharp global lower bounds `-2 ⌊(n - 2)²/4⌋ - 3n + 8 ≤ bdAction2 lt` and `-16 ⌊(n - 2)²/4⌋ - n + 4 ≤ bdAction4 lt` for all `n ≥ 3`.
3. `EvenInteriorCausalIntervals.bottleneck_three_layer_sharp_all_n`: universal simultaneous equality for all `n ≥ 3` on an extremal 3-layer causal diamond bottleneck `(⌊(n - 2)/2⌋, 2, ⌈(n - 2)/2⌉)` with `intervalCount (bottleneckLt n) 2 = (n - 2) * (n - 2) / 4` (not unique for small `n`: for example, dual 3-layer orders `(1, 2, 2)` and `(2, 2, 1)` tie at `n = 5`, and complete 4-layer orders `(a, 2, 2, d)` with `a, d ≥ 1` attain all three bounds iff `n = 6` or `n = 7`, see item 8; unique up to isomorphism and order duality for all `n ≥ 8`, see items 9–11).
4. `EvenInteriorCausalIntervals.n4_le_mantel_shift`: sharp shifted Mantel bound `intervalCount lt 2 ≤ (n - 2) * (n - 2) / 4` for all `n ≥ 2` (`intervalCount lt 2` counts pairs with a 2-element open Alexandrov interval, including both 2-element open diamonds and 4-chains).
5. `EvenInteriorCausalIntervals.even_interior_n3` *(supporting proposition; omitted from companion-paper abstract)*: direct `n = 3` base case `intervalCount lt 0 + intervalCount lt 2 ≤ 2`.
6. `EvenInteriorCausalIntervals.strict_necessity_n_ge_3` *(supporting proposition; in companion-paper abstract)*: strict necessity of `n ≥ 3` via the 2-element chain on `Fin 2`.
7. `EvenInteriorCausalIntervals.strict_necessity_transitivity_n3` *(supporting proposition; in companion-paper abstract)*: strict necessity of poset transitivity via the directed 3-cycle on `Fin 3`.
8. `EvenInteriorCausalIntervals.four_layer_ties_iff_six_or_seven`: for `a ≥ 1` and `d = n - 4 - a ≥ 1`, the complete 4-layer order `Q_{a,d}` with layer sizes `(a, 2, 2, d)` has `N₂ = 2(n - 2)`, `N₃ = 0`, `N₄ = 2(n - 4)`, `N₅ = 0`, `N₆ = a d`, so `N₂ + N₄ = 4n - 12`, `bdAction2 = 24 - 7n` and `bdAction4 = 132 - 33n`; it attains equality in all three bounds iff `n = 6` or `n = 7` (for example `(1, 2, 2, 1)` at `n = 6` and `(2, 2, 2, 1)`, `(1, 2, 2, 2)` at `n = 7`).
9. `EvenInteriorCausalIntervals.even_interior_unique_extremizer_ge8`: for every `n ≥ 8` and every finite causal set `lt` on `Fin n` attaining `N₂ + N₄ = ⌊n²/4⌋ + n - 3`, there exists `e : Equiv.Perm (Fin n)` such that `lt` is order-isomorphic to `bottleneckLt n` or its order dual `fun x y => bottleneckLt n y x`.
10. `EvenInteriorCausalIntervals.bd2_and_bd4_minima_unique_ge8`: for every `n ≥ 8` and every finite causal set `lt` on `Fin n` attaining the sharp global minimum of `bdAction2` or the sharp global minimum of `bdAction4`, `lt` is order-isomorphic to `bottleneckLt n` or its order dual.
11. `EvenInteriorCausalIntervals.bottleneck_self_dual_iff_even`: for every `n ≥ 3`, `bottleneckLt n` is order-isomorphic to its own order dual iff `Even n` (giving `1` unlabelled extremizer isomorphism class for even `n ≥ 8` and `2` dual isomorphism classes for odd `n ≥ 9`).

## Local Verification

```bash
lake build EvenInteriorCausalIntervals Challenge Solution EvenInteriorCausalIntervals.Sanity EvenInteriorCausalIntervals.Verify
lake env lean EvenInteriorCausalIntervals/Verify.lean
```

`EvenInteriorCausalIntervals/Sanity.lean` provides `27` public theorems covering affirmative and negative tests for all `9` Challenge definitions shared by `Challenge.lean` and `Defs.lean` and explicit hypothesis-satisfiability witnesses for all `9` binder-bearing compared theorems. `EvenInteriorCausalIntervals/Verify.lean` runs `33` explicit `#print axioms` queries covering those `9` Challenge definitions, all `11` compared theorems, and `13` public auxiliary declarations (including the implementation helpers `EvenInteriorCausalIntervals.Internal.causalAdj0` and `EvenInteriorCausalIntervals.Internal.causalAdj2` in `TwoColorInduction.lean`, which lie outside the Challenge definition surface and are not covered by `Sanity.lean` definition tests or the archived `9`-definition summary in `EvenInteriorCausalIntervals/fidelity.json`). In `EvenInteriorCausalIntervals/fidelity.json`, `scope.supporting: 13` counts those `13` auxiliary `Verify.lean` declarations, while `is_main: true` on all `11` claims `C01`–`C11` and `main 11/11, abstract 11/11` in `scope.summary` reflect the standalone `11`-claim Comparator inventory rather than the companion paper's `8`-main / `3`-supporting / `10`-abstract partition.

## Prior Work

- Dionigi M. T. Benincasa and Fay Dowker, *The Scalar Curvature of a Causal Set*, Phys. Rev. Lett. 104 (2010), 181301 (`arXiv:1001.2725`, `doi:10.1103/PhysRevLett.104.181301`): introduces the discrete d'Alembertian and 2D/4D Benincasa–Dowker actions (eqs. 13–14, with inclusive-interval indexing shifted by one from closed-cardinality indexing).
- Lisa Glaser, Denjoe O'Connor, and Sumati Surya, *Finite Size Scaling in 2d Causal Set Quantum Gravity*, Class. Quantum Grav. 35 (2018), 045006 (`arXiv:1706.06432`).
- Seth P. Loomis and Steve Carlip, *Suppression of non-manifold-like sets in the causal set path integral*, Class. Quantum Grav. 35 (2018), 024002 (`arXiv:1709.00064`).
- Sumati Surya, *The causal set approach to quantum gravity*, Living Rev. Relativ. 22 (2019), 5 (`arXiv:1903.11544`).
- Luca Bombelli and Brayden Pilgrim, *A Tale of Two Actions: A Variational Principle for Two-Dimensional Causal Sets*, Class. Quantum Grav. 38 (2021), 085014 (`arXiv:2010.12985`).
- Peter Carlip, Steve Carlip, and Sumati Surya, *Path integral suppression of badly behaved causal sets*, Class. Quantum Grav. 40 (2023), 095004 (`arXiv:2209.00327`).
- Adamson and Wallden, *Benincasa-Dowker-Glaser causal set actions by quantum counting* (May 2026, `doi:10.1103/qdst-yrh6`).
- van den Berg, *Causal-set horizon counts beyond the area law* (Dec 2026, `doi:10.5281/zenodo.24711005`).
- Sandeman, *Relational Actualism I: Discrete Spacetime, Actualization, and the BDG Growth Kernel* (Apr 2026, `doi:10.5281/zenodo.19718361`).
- Classical poset and d'Alembertian background: Daniel J. Kleitman and Bruce L. Rothschild (1975), Graham Brightwell and Nicholas Georgiou (2010), and Karen Yeats (2025, `Zbl 1583.83020`).
- Sumati Surya, "Evidence for a Phase Transition in 2D Causal Set Quantum Gravity" ([arXiv:1110.6244](https://arxiv.org/abs/1110.6244)).
- William J. Cunningham, Sumati Surya, "Dimensionally Restricted Causal Set Quantum Gravity: Examples in Two and Three Dimensions" ([arXiv:1908.11647](https://arxiv.org/abs/1908.11647)).
- Abhishek Mathur, Anup Anand Singh, Sumati Surya, "Entropy and the Link Action in the Causal Set Path-Sum" ([arXiv:2009.07623](https://arxiv.org/abs/2009.07623)).
- Peter Carlip, Steve Carlip, Sumati Surya, "The Einstein-Hilbert Action for Entropically Dominant Causal Sets" ([arXiv:2311.18238](https://arxiv.org/abs/2311.18238)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
