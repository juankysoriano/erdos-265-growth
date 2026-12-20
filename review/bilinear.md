# Reviewing the bilinear-window theorem

[Note II](../paper/bilinear.pdf) asks what happens if one gives the auxiliary integer from [Note I](../paper/growth.pdf) a longer list of consecutive denominators. The theorem concerns the least weight of a formal monomial that survives cancellation. It allows arbitrary polynomial degree in any fixed number of those denominators.

## What to check in the proof

1. **Definitions and scope, Sections 1–2.** The coefficients are polynomials over the rationals. The tails enter with degree at most one each, including their product. Every variable is independent. A larger order here would give stronger formal decay at the same denominator cost.
2. **Initial coefficients, Section 3.** Expand the two-term construction after clearing the first two denominators. Check the coefficient of $x_0^{-1}x_1^{-1}x_2^2$ and the strict gap $3-p^2$. Distinct Laurent monomials of equal weight remain distinct.
3. **Reduction, Sections 4–5.** First bound the one-tail and linear forms. For degree one, isolate the polynomial part and the two residues. The order constraints on the first two positive powers of $x_0$ restrict both residues. The next split separates the cases on either side of the golden ratio.
4. **Induction, Section 6.** A leading degree of at least two becomes competitive only at the cubic root. At that root subtracting a cleared shift removes the leading coefficient without spoiling the order. The initial monomials in Section 3 give independence.
5. **Application.** For the cubic root and four explicit denominators, the maximizing space has dimension three. It consists of the original form and two cleared shifts. Its subspace of strictly larger order is zero.

## Reproduce the finite checks

From the repository root with Python 3.10 or later, run

~~~sh
python3 review/bilinear.py
~~~

There are no third-party dependencies. The script constructs the coefficient matrix by clearing the first $d$ summands at once. It uses exact integer elimination over the rationals. It reduces weight comparisons modulo the defining polynomial and checks the signs with rational intervals when the remainder is nonzero. The two nullities count the forms reaching the predicted maximum and those strictly exceeding it.

For example, the run at the cubic root for $d=4$ and degree at most three in each variable has 1,024 columns. It returns 3 and 0. See the [complete output](../evidence/bilinear.txt) for the other 35 tests. The finite computations are checks on the proof. Only the written argument treats unbounded degree and arbitrary finite windows.

The previous [independent review](https://erdosproblemaday.com/submission/gt4err) and [Lean audit](../lean/GrowthAudit.lean) cover Note I. The new paper makes no claim to determine the sharp growth for actual integer sequences. Additional divisibility, identities specific to those sequences and higher powers of the tails are outside its scope.
