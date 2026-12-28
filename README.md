# Irreducible stable matrices with at most ⌈3n/2⌉ nonzero entries

[![DOI](https://zenodo.org/badge/github/1515805451.svg)](https://doi.org/10.5281/zenodo.25732821)

A real square matrix is **stable** if all its eigenvalues have negative real part. Then every solution of x' = Ax tends to 0. It is **irreducible** if every variable influences every other one, directly or through a chain of nonzero entries. How few nonzero entries can such an n×n matrix have? Below, ⌈3n/2⌉ means 3n/2 rounded up.

> **Theorem 1.** For every n ≥ 2, ⌈3n/2⌉ nonzero entries are enough.

[Michael Cavers](https://doi.org/10.1016/j.laa.2020.12.015) conjectured this in a 2021 paper (Conjecture 4.5), together with an explicit pattern that should do it for n ≥ 6 (Conjecture 4.2). Both conjectures are proved here.

> **Theorem 2.** Suppose the matrix should also allow a *stationary instability*: with a suitable diffusion or loss for each variable, some mode grows without oscillating. For every n ≥ 4 this needs at most one entry more than stability alone. For every odd n ≥ 5, ⌈3n/2⌉ entries are enough for this too.

This is about the linear model. It does not say which mode grows first or fastest, or what a pattern looks like.

**[Read the proof: PROOF.md](PROOF.md).** It is written in words, with pictures. The proof of Theorem 1 needs no computer. Both theorems are also formally verified for every n: see **[the Lean proof](lean/README.md)**.

## What has been checked, and what has not

- `check.py` tests the statements with exact fractions for many sizes.
- **Both theorems are formally verified.** The program Lean checked both conjectures of Cavers and Theorem 2 for every n, by partly different arguments, and used only its three standard axioms. What remains for a person to check is that the short definitions in Lean say what we mean.
- **No mathematician has reviewed this work yet.**
- Searches on 28 December 2026 found no earlier proof of the two general theorems. If you know one, please open an issue and I will correct this page.

## What was known before

- Exactly ⌈3n/2⌉ entries are needed for n = 2 to 9: [Grundy, Olesky and van den Driessche](https://doi.org/10.1016/j.laa.2011.08.011) (n ≤ 6), [Hambric, Li, Pelejo and Shi](https://doi.org/10.1016/j.laa.2019.03.002) (n = 7), [Cavers](https://doi.org/10.1016/j.laa.2020.12.015) (n = 8), [Che Lin](https://doi.org/10.5281/zenodo.22233952) (n = 9, a computer-assisted lower bound in a preprint; the upper bound follows from Grundy et al.).
- Cavers defined the patterns and found the numbers used here for even n. In those computations, which used rounding, the numbers work for even n up to 62, and other numbers work for n = 6, 10, 14, … up to 150. New here is the proof for every n.
- [Diego, Marcon, Müller and Sharpe](https://arxiv.org/abs/1708.09645) reported the smallest numbers of entries for a stationary instability up to n = 5 and drew an example for each. The 5-row matrix in PROOF.md has the network of their example.
- [Hambric, Li, Pelejo and Shi](https://doi.org/10.3934/dcdss.2021128) conjectured that allowing an instability, oscillating or not, always costs extra entries. Theorem 2 gives counterexamples for n = 5, 7 and 9.
- We know of no matrix with fewer than ⌈3n/2⌉ entries for any n ≥ 10, and of no proof that there is none.

## Check it yourself

You need Python 3.9 or newer and nothing else. Open a terminal in this folder and run:

```
python check.py
```

It takes a few seconds and ends with `ALL CHECKS PASSED`. It tests

- Cavers' matrices for all sizes from 6 to 60: every entry is compared with a second description of the pattern, and the number of entries, the connection and the stability are tested. For n = 6, 10, 14, … it also tests what Lemma 2 predicts, and Cavers' second choice of numbers.
- The two starting matrices of Theorem 2: every entry is compared with a second copy, and the values given in PROOF.md are recomputed. Then they are extended to all odd sizes from 5 to 31.
- Itself: it damages its own input in eight ways and makes sure that each damage is found.

`python check.py 100` goes up to size 100 for Theorem 1 and took about 20 to 40 seconds on two computers. The program tests many sizes. The proof covers all of them.

## How AI was used

This work was developed under my direction with extensive assistance from Claude (Anthropic), and with checks by OpenAI Codex.

- **Claude** found the proofs, wrote `check.py` and the Lean code, drew the pictures and drafted the texts.
- **OpenAI Codex** checked the proofs, compared `PROOF.md` with an earlier version of the text, and ran `check.py` and Lean itself. It contributed the present proof of Lemma 4, a missing condition in Lemma 1, the exact positions for odd n in Theorem 1 (a), stricter tests for `check.py`, clearer wording in several places and several credits.
- **I** chose to pursue this problem, provided Cavers' paper, ran the checks with Codex and passed on what they found, asked for the Lean proof of Theorem 2, and decided what is published and in which form.

I reviewed the formal problem statement, the code and the text, and I take full responsibility for this repository. Lean 4 (`lake build`) mechanically checks both theorems for every n. `check.py` tests them with exact fractions for finitely many sizes. No mathematician has reviewed this work yet.

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The theorems and their proofs in words |
| `pictures/` | The pictures in PROOF.md |
| `check.py` | The exact tests |
| `lean/` | The Lean proof of both theorems, with its own README |
| `LICENSE` | Apache 2.0 |

Author: Evgenii Pavlov
