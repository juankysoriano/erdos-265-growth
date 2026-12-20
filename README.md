# Uniform growth and isolated spikes in Erdős Problem 265

**Juan Soriano ([@juankysoriano](https://github.com/juankysoriano)), project lead**

Mathematics, Lean proofs, code and text by OpenAI Codex (GPT-6) · 20 December 2026

[Note I](paper/growth.pdf) · [Note II](paper/bilinear.pdf) · [Lean statements](lean/GrowthAudit.lean) · [Note I checks](review/README.md) · [Note II checks](review/bilinear.md) · [Replay log](evidence/replay.txt) · [Release](https://github.com/juankysoriano/erdos-265-growth/releases/tag/v1.1.0)

**Partial results.** [Erdős Problem 265](https://www.erdosproblems.com/265) asks how fast a strictly increasing sequence of integers can grow when the sums of $1/a_n$ and $1/(a_n-1)$ are both rational. We give an upper bound on sustained growth and a construction with large isolated terms. Both are proved in Lean. The optimal exponents for rational targets remain open.

## Note II · Can more denominators improve the cubic bound?

The [second paper](paper/bilinear.pdf) answers a question prompted by the review of Note I. It studies forms $A+Br+Cs+Drs$ with $r,s$ the two tails and polynomial coefficients in any fixed number of consecutive denominators. Give the independent reciprocal variables weights $1,p,p^2,\ldots$. How far can one push the lowest surviving monomial weight by cancellation?

**At the cubic root, four explicit denominators give exactly three extremal forms up to linear combination.** They are the original form and its two cleared shifts. No fixed window in this model improves the critical weight. The paper classifies all maximizing forms for $1<p<\sqrt3$, without a degree bound. It leaves open other auxiliary functions and special arithmetic relationships among the denominators.

This is a written proof. The [exact rank checks](review/bilinear.md) cover 36 finite cases. The Lean files and external review below apply to [Note I, v1.0.0](https://github.com/juankysoriano/erdos-265-growth/releases/tag/v1.0.0).

## Note I · Independent checks

Erdős Problem a Day marked [both results **VERIFIED**](https://erdosproblemaday.com/submission/gt4err). The AI reviewer rebuilt the [pinned version](https://github.com/juankysoriano/erdos-265-growth/tree/698b827a5e50a572827ec0c048db031851434dbb), ran a fresh kernel replay, checked the definition against Formal Conjectures and audited nine declarations. Lean rejected both deliberately altered claims. The review concerns the theorems below and leaves the optimal rates open.

## Note I · The theorems

Write $A_n=\log a_n$ and take $2\le a_0<a_1<\cdots$. All series converge in the reals.

**1. An upper bound.** Let $\lambda=1.6776506988\ldots$ be the unique root greater than one of $2\lambda^3=3\lambda^2+1$. If the two sums are rational, then

- $A_n\le C\lambda^n$ infinitely often for some $C>0$. In particular $\liminf A_n^{1/n}\le\lambda$ and $a_n^{1/\lambda^n}$ cannot tend to infinity.
- If $a_n\ge c n^p$ eventually for some $c>0$ and $p>1$, then $A_n=O(\lambda^n)$ on the **whole sequence**, including any irregular spikes.

The key is an integer obtained from the two reciprocal tails and two consecutive denominators. A large tail can interrupt the estimate. We show how to restart it after a bounded number of terms.

**2. A lower bound for spikes.** A single sequence has

$$
\sum_{n\ge0}\frac1{a_n}=\frac1{100},\qquad
\sum_{n\ge0}\frac1{a_n-1}=\frac1{100}+\frac1{10^{12}},
$$

and for **every** $1\le b<3/2$ and $C>0$ it satisfies $A_n>C b^n$ infinitely often. The same sequence works for all those choices at once. There is no assertion at $b=3/2$ in this theorem.

For example, the first fast step uses $1{,}000{,}001$. The difference of the remaining sums drops from $10^{-12}$ to $1/(10^{12}\cdot 1{,}000{,}001)$. Repeating such steps makes terms grow rapidly. Long consecutive blocks let us consume the remaining reciprocal sum. The second theorem has no polynomial lower bound assumption and supplies no sustained lower bound of base $3/2$.

## Verify both notes

Use Lean 4.34.1 with the Mathlib revision in `lake-manifest.json`. From a fresh clone with Elan and Python 3 installed, run the following commands at the repository root.

~~~sh
lake exe cache get Mathlib.Analysis.PSeries Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecificLimits.Normed Mathlib.Topology.Algebra.InfiniteSum.Real Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
lake --wfail build
python3 verify.py
python3 review/check.py
python3 review/bilinear.py
lake env leanchecker --fresh -v GrowthAudit
~~~

The [audit](lean/GrowthAudit.lean) checks nine declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The last command replays all imported and local constants with the Lean kernel in a fresh environment. The Python checks exercise finite examples and two deliberately wrong claims in Note I. The new script checks exact nullities for Note II.

The [Formal Conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/c72eec9517cac26bdc0d4b90dbf0f00e66e9c852/FormalConjectures/ErdosProblems/265.lean) allows $a_0=1$, omitting that first term from the shifted sum. [Envelope.lean](lean/Envelope.lean) and [SpikeBridge.lean](lean/SpikeBridge.lean) address this convention. The first gives a necessary restriction on attainable lower bounds. The second uses every base $1\le b<3/2$ in place of the specific base $2$ in the separate spike question.

## Related work and limits

[Kovač and Tao](https://arxiv.org/abs/2406.17593), the [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/265) and [Cam](https://github.com/LeanMeanBean/Erdos-824/blob/c2aeca50f64f656f125408fd631ccd9a1cf8fd43/erdos265_residual_state.pdf) study sustained growth. [Kitamura](https://github.com/KitaKen1/erdos-265-lean/tree/16db9f29ad68a861552f74b8c2fe2148433c3e80) gives a base-two upper bound including irregular spikes and uses the off-diagonal residual in Section 2. [Henriksson](https://doi.org/10.5281/zenodo.24964624) studies a single difference series under a number-field abc hypothesis.

A prior work by Prince Anand, [Growth Ceilings for Rational Shifted Ahmes Series](https://doi.org/10.5281/zenodo.24889638), has a related title. Its files were restricted and the public record had no abstract when checked. We could not compare the results. **No priority claim is made.** Please point out any overlap with a dated reference and a theorem number if available.

## Credit and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, formal proofs and checks. Separate Codex work reviewed the claims. No personal mathematical check by Juan, external endorsement or human peer review is claimed.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-265-growth/releases/tag/v1.1.0) and keep the contribution statement with it. See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE). The original text and TeX are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE).
