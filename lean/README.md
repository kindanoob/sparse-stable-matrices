# The Lean proof

Lean 4.37.1 with Mathlib v4.37.1 checks both theorems of this repository for every n: the two conjectures of Cavers, and the theorem that a stationary instability needs at most one more entry.

The four statements are in [`Cavers.lean`](Cavers.lean):

- `conjecture_4_2`: for n ≥ 6 Cavers' pattern is irreducible, has 3n/2 entries (rounded up), and some stable real matrix has exactly this pattern.
- `conjecture_4_5`: for n ≥ 2 there is a stable irreducible real n×n matrix with 3n/2 nonzero entries (rounded up), so the smallest possible number `m n` is at most that.
- `theorem_2`: for n ≥ 4, `m n ≤ T n ≤ m n + 1`, and `T n` is at most 3n/2 rounded down, plus 1. Here `T n` is the smallest number of entries of a stable irreducible matrix with a stationary instability.
- `theorem_2_odd`: for odd n ≥ 5 there is such a matrix with exactly 3n/2 entries (rounded up).

What a person still has to check is that the definitions say what we mean. They are short: `HasEig`, `Stable`, `Irred`, `nnz` and `m` in `Cavers/Basic.lean`, the stationary instability `StatInst` in `Cavers/Minor.lean`, `T` in `Cavers/Stationary.lean`, and the pattern (`six`, `four`, `two`, `pat`, `evenPattern`, `pattern`) in `Cavers/Pattern.lean`, which should be the one in Section 4.1 of Cavers' paper.

Lean proves upper bounds. The exact values of `m n` for n ≤ 9, and so the counterexamples in PROOF.md for n = 5, 7 and 9, also use lower bounds from the literature, which are not in Lean.

## Run it

Install [Lean](https://lean-lang.org/), open a terminal in this folder and run

    lake exe cache get
    lake build

The first command downloads several GB. Lean then prints many warnings about style and imports, which are harmless. At the end `lake build` prints what the four theorems rely on. It should list only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

## How it differs from the proof in words

**Theorem 1.** [PROOF.md](../PROOF.md) follows a curve around 0 in the complex plane. The Lean proof uses algebra for even n ≥ 6, and a compactness argument (`Cavers/Border.lean`) to go from there to odd n. This is the algebra. Suppose λ is an eigenvalue with real and imaginary part ≥ 0, and put z = λ². Along the groups of four rows the eigenvector equations become a recursion with two numbers P, Q per group. Write Q = ((z + y)η − R)P with y = 9/5 and positive numbers R that follow the recursion in PROOF.md, starting at the last group with 146/25 for a group of four and 4/5 for a group of two. The key fact, for Im z > 0, is that Im η ≥ 0 passes from each group to the one before it, from the last to the first (`step_im` in `Cavers/Chain.lean`), because for real R, y

    Im[(R(z − y) + y²η) · conj(R − (z + y)η)] = Im z · |R − yη|² + R · Im η · |z|².

At the first group this contradicts the equations of rows 1, 2 and 6. The cases where z is real (λ > 0, λ on the imaginary axis, λ = 0) are treated separately with real numbers.

**Theorem 2.** The matrices are the same as in PROOF.md. For the step that adds four rows (Lemma 4) PROOF.md again follows a curve. The Lean proof gives the four new variables an extra diagonal entry −μ. With μ > 0 and the new link ε = 0 the matrix is clearly stable. Then ε is raised a little and μ is lowered to 0, and no eigenvalue meets the imaginary axis on the way. So stability is kept, because small changes keep it, and because a limit of stable matrices has no eigenvalue with positive real part (`Cavers/Path.lean`). Of Lemma 3 only the direction that is needed is proved: a negative principal minor of −A gives a stationary instability. The two starting matrices are checked with a continued fraction in place of Routh's test.

| File | Content |
|---|---|
| `Cavers/Basic.lean` | definitions, eigenvectors, matrices given by positions |
| `Cavers/Chain.lean` | the recursion and the key inequality |
| `Cavers/Pattern.lean` | Cavers' patterns: number of entries, connection |
| `Cavers/Even.lean` | even n ≥ 6 |
| `Cavers/Border.lean` | one more row and column, by a limit argument |
| `Cavers/Small.lean` | odd n, and n = 2 to 5 |
| `Cavers/Path.lean` | stability along a path of matrices |
| `Cavers/Step.lean`, `Cavers/Grow.lean` | Lemma 4: adding four rows |
| `Cavers/Minor.lean` | the stationary instability, and Lemma 3 |
| `Cavers/Seeds.lean` | the two starting matrices |
| `Cavers/Stationary.lean` | Theorem 2: one more entry, and odd n |
