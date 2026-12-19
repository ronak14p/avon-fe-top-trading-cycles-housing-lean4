# How far can efficient housing allocations disagree?

The [13-page manuscript](main.pdf) presents a finite housing model, a proof of the strict-core characterization, and sharp rank and blocking results. Its [source](main.tex) includes two TikZ diagrams, a PGFPlots chart and links to the original literature. See the [assumption ledger](assumptions.tsv) for the exact scope.

## Results

For n owners and d changed assignments, 2 ≤ d ≤ n, write G = (d−1)(2n−d)/2 − 1. Either top trading cycles (TTC) or serial dictatorship (SD) can cost exactly G more total rank than the other. The maximum one-based rank-sum ratio is 1 + G/(n+1). The same market attains both maxima in each direction. Reversing the direction may change the endowments.

At unrestricted distance the ratio is n/2. That endpoint has prior literature, discussed in the manuscript. The distance-dependent frontier is the refinement. With positive Borda points n through 1 the maximum unrestricted welfare ratio is 2(n−1)/n. No interpersonal cardinal utilities are assumed.

IR and PE deviations from TTC have a weak block. Every size k with 2 ≤ k < n occurs as the size of the only blocking set. Consequently n−1 is both the largest possible block and the largest possible minimum block. These results use original endowments. All members weakly gain and one gains strictly. The ordinary core excluding only unanimous strict gains can contain other outcomes.

## Proof map

All names are in namespace Housing. The library root is [Housing.lean](Housing.lean).

| Module | Principal entries |
|---|---|
| [Market](Housing/Market.lean) | cycle, schedule, terminates, valid, rational |
| [Core](Housing/Core.lean) | Run.stable, Run.prefix_fixed, unique_core, efficient, strategyproof |
| [Ma](Housing/Ma.lean) | stationary, closed_moves, splice, ma |
| [Serial](Housing/Serial.lean) | serial_unique, shapley_scarf |
| [Bounds](Housing/Bounds.lean) | SD.efficient, loss_set, edge_bound, frontier |
| [Rotation](Housing/Rotation.lean) | rot_val, last_pick |
| [Sharp](Housing/Sharp.lean) | changes, good_cost, bad_cost |
| [Distortion](Housing/Distortion.lean) | distortion, global_rank, attain, both_directions, sd_ttc_bounds |
| [Welfare](Housing/Welfare.lean) | welfare_bound, welfare_endpoint, individual |
| [Blocking](Housing/Blocking.lean) | detectable, spectrum, unique_block |

The strict profile domain uses injective natural scores. Smaller is preferred. The rule is specified by classical choice from a proved terminating recursive schedule. Every legal exit clock yields the same permutation. In the sharpness statements the population is written as n+1 in Lean, and b is one less than the disagreement or coalition size. The function gap represents twice the additive bound. Ratio inequalities are cross-multiplied. The manuscript also gives elementary deductions such as the marginal change in the frontier.

## Reproduction

Run from this directory with Bash, Lean 4.33.1, Lake, Python 3.14, Tectonic 0.17.0 with its warmed TeX bundle, Poppler utilities and GNU coreutils. The manifest pins Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. By default build.sh creates a relative .lake/packages symlink to the existing cache in the adjacent pinned Mathlib cache. A preconfigured .lake/packages link to the same pinned cache also works. There is no dependency download step. Use the same TeX bundle and fonts for byte comparison.

```sh
sha256sum --check SHA256SUMS.txt
./build.sh
./reproduce.sh
```

The [build script](build.sh) compiles the library and regenerates the [audit commands](Audit.lean), [dependency report](axioms.txt), [independent checks](verification.txt), PDF and [checksums](SHA256SUMS.txt). The [clean comparison](reproduce.sh) starts from sources only in a temporary directory with the shared dependency cache. It compares all generated files byte for byte against the release and prints a receipt. The checksum list excludes itself and the entire .lake tree.

The [auditor](audit.py) checks 74 explicit theorems and 104 named declarations in total. The only dependencies accepted are propext, Classical.choice and Quot.sound. The [Python verifier](verify.py) uses integer ranks and exact fractions. It checks 331,997 profiles through four owners, 4,032 directional witnesses and 1,953 coalition examples through 64 owners. Its cycle pruning, direct permutation tests and menu enumeration are independent of the Lean construction. No finite check is a premise of the formal results.
