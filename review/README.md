# Review guide

The two main theorems can be read independently. In the first theorem, inspect the difference between infinitely many indices and all indices. In the second theorem, inspect the order of the existential and universal quantifiers. The spike sequence is chosen **before** the base.

## Formal proof map

| Module | What to check |
| --- | --- |
| [Tails](../lean/Tails.lean) | Both rational targets, the convention for a tail starting at $i$, and the two integer clearing factors. |
| [Residuals](../lean/Residuals.lean) | Expand the bilinear polynomial after removing two terms. Each coefficient of $u,v-u,uv$ is positive. |
| [Estimates](../lean/Estimates.lean) | Clear the constant errors in the recurrence by adding a constant to all prefix logarithms. |
| [Cubic](../lean/Cubic.lean) | Eliminate the negative coefficient using the preceding step and the off-diagonal inequality. |
| [Restart](../lean/Restart.lean) | The four-index estimate can restart after a large tail. All intermediate terms remain controlled. |
| [Growth](../lean/Growth.lean) | Theorem 1 with all assumptions displayed, and its consequences. |
| [SpikeCore](../lean/SpikeCore.lean) | The fast step can be iterated arbitrarily long. Its score grows by at least $3/2$ each time. |
| [Dense](../lean/Dense.lean) | A finite interval consumes at least one eighth of the remaining first sum. The residual difference stays strictly positive. |
| [Prefixes](../lean/Prefixes.lean) | Compatible finite sequences, rapid runs and the schedule of spikes. |
| [InfiniteSpikes](../lean/InfiniteSpikes.lean) | The infinite sequence is increasing, the two HasSum targets hold, and the same sequence witnesses every smaller base. |
| [Envelope](../lean/Envelope.lean) and [SpikeBridge](../lean/SpikeBridge.lean) | Comparison with the definition in Formal Conjectures, including a possible initial term of one. |
| [GrowthAudit](../lean/GrowthAudit.lean) | All nine axiom reports and four exported theorem signatures. |

## Comparing the statement

The source [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/c72eec9517cac26bdc0d4b90dbf0f00e66e9c852/FormalConjectures/ErdosProblems/265.lean) has SHA-256 digest `98b5c58d0366b61349befcf10932a46de497fdaee1a5990bef6b1ea13f2a912a`. After the build you can optionally supply a local copy.

~~~sh
python3 review/check.py --upstream /path/to/265.lean
~~~

The script checks its hash and compares the sequence definition and docstring byte for byte. It also checks the nine axiom reports and runs three small Lean compilations. The correct bracket for the cubic and the first fast step must work. Reversing the cubic sign by moving the lower endpoint, or proposing a denominator one too small, must fail.

## Independent finite arithmetic

[verify.py](../verify.py) uses only the Python standard library. It checks the polynomial coefficient identities, the linear inequalities in the propagation argument and 25,704 finite rational tails. It checks both operations with exact fractions. The long blocks use upper and lower bounds from finite alternating geometric sums and integer power sums. One test makes the dense endpoint land exactly on an integer, where the residual would be zero if the last term were included. The finite checks use short test schedules. The infinite schedule is part of the Lean proof.

The toolchain, Mathlib and all dependencies are versioned in the root. Rebuilding the proof or replaying the constants checks the formal statements. It cannot determine priority or what the optimal growth exponents are.
