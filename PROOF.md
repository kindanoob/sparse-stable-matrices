# The proof

This file proves the two theorems of the [README](README.md) for all the sizes n that they name. You need linear algebra and a little complex analysis (the argument of a complex number). Theorem 1 is proved in Sections 2 and 3, Theorem 2 in Sections 4 and 5. A [Lean proof](lean/README.md) of both theorems is in the folder `lean`.

[1. What is proved](#1-what-is-proved) · [2. One step](#2-one-step) · [3. Theorem 1](#3-proof-of-theorem-1) · [4. One more entry](#4-theorem-2-one-more-entry-is-enough) · [5. Odd n](#5-theorem-2-odd-n) · [6. What stays open](#6-what-stays-open) · [7. The Lean proof](#7-how-the-lean-proof-differs) · [8. Credits](#8-credits)

## The idea in short

Think of a matrix $`A`$ as a network: row $`i`$ lists what drives variable $`x_i`$ in $`\dot x = Ax`$. We start with a small stable network and add new variables in groups of four, with six new entries per group. That is 3 entries for every 2 new variables. In Theorem 1 the even sizes use $`3n/2`$ entries and the odd sizes $`(3n+1)/2`$. The question is why the network stays stable. The answer is a curve in the complex plane: for each group we follow one function along the imaginary axis and see that it makes exactly the right number of turns around 0. Each group passes on the sign conditions that the next group needs, so we can go on for ever.

## 1. What is proved

A real square matrix is **stable** if all its eigenvalues have negative real part. It is **irreducible** if the directed graph of its nonzero entries is strongly connected. Diagonal entries count as entries. Let $`m_n`$ be the smallest number of nonzero entries of a stable irreducible $`n \times n`$ matrix.

> **Theorem 1.** (a) For every $`n \ge 6`$ Cavers' pattern $`M_n`$, which has $`\lceil 3n/2 \rceil`$ nonzero entries, is the pattern of a stable matrix.
> (b) $`m_n \le \lceil 3n/2 \rceil`$ for every $`n \ge 2`$.

These are Conjectures 4.2 and 4.5 of [Cavers (2021)](https://doi.org/10.1016/j.laa.2020.12.015). For even $`n`$ the numbers $`1`$, $`-1`$, $`-14/5`$ and $`-28/5`$ suffice.

A stable $`A`$ has a **stationary instability** if $`A - D`$ has a positive *real* eigenvalue for some diagonal $`D \ge 0`$. So for some choice of diffusion a mode grows without oscillating. This says nothing about the nonlinear system, about the shape of a pattern, or about other modes that may grow first or faster. Let $`T_n`$ be the smallest number of nonzero entries of a stable irreducible $`n \times n`$ matrix with a stationary instability.

> **Theorem 2.** For every $`n \ge 4`$ we have $`m_n \le T_n \le m_n + 1`$ and $`T_n \le \lfloor 3n/2 \rfloor + 1`$.

For odd $`n`$ the last bound equals $`\lceil 3n/2 \rceil`$, the same bound as for $`m_n`$. This does not say that $`T_n = m_n`$ for every odd $`n`$.

**Earlier results on stability.** It is known that $`m_n = \lceil 3n/2 \rceil`$ for $`2 \le n \le 9`$: [Grundy, Olesky and van den Driessche](https://doi.org/10.1016/j.laa.2011.08.011) for $`n \le 6`$, [Hambric, Li, Pelejo and Shi](https://doi.org/10.1016/j.laa.2019.03.002) for $`n = 7`$, [Cavers](https://doi.org/10.1016/j.laa.2020.12.015) for $`n = 8`$, and [Lin](https://doi.org/10.5281/zenodo.22233952) for $`n = 9`$, with a computer-assisted lower bound in a preprint (version 1.0.0). The upper bound $`m_9 \le 14`$ is older and follows from the next result. Grundy et al. proved $`m_n \le 2n - 1 - \lfloor n/3 \rfloor`$ for all $`n \ge 4`$. Cavers' block construction (Remark 4.4 there, used with $`m_8 = 12`$) improves this for large $`n`$ to $`m_n < \tfrac{13}{8} n + 16`$.

Cavers defined the patterns $`M_n`$ step by step. Cavers found numbers for them that are stable in floating-point computations for even $`n \le 62`$, and other numbers for $`n \equiv 2`$ mod 4 up to 150. As Cavers notes, these computations give $`m_n < 1.5067\,n + 300`$ for $`n \ge 152`$ if they are accurate. Cavers also observed that an even case of Conjecture 4.2 gives the next odd one. So the patterns, both sets of numbers for even $`n`$ and the conjectures are due to Cavers. New here are the stability proof for all $`n`$ (Sections 2 and 3) and Theorem 2.

**Earlier results on instability.** [Diego, Marcon, Müller and Sharpe](https://arxiv.org/abs/1708.09645) (Section 10.1 of the arXiv version) report the smallest numbers 4, 6, 7, 8 of links for a diffusion-driven instability for $`n = 2, 3, 4, 5`$ and draw an example for each. Their definition does not say whether the instability is stationary. Our matrix with 5 rows in Section 5 has the same network as their example, up to a change of sign of one coordinate. We add rational numbers, a test that can be extended, and the proof for all odd $`n \ge 5`$.

Let $`S_n`$ be the smallest number if $`A - D`$ may have any eigenvalue with positive real part, also an oscillating one. Then $`m_n \le S_n \le T_n`$. [Hambric, Li, Pelejo and Shi](https://doi.org/10.3934/dcdss.2021128) conjectured $`m_n < S_n`$. An earlier counterexample is $`n = 4`$: [Millis (2023)](https://scholarworks.wm.edu/honorstheses/1906) found $`S_4 = 6`$, which equals $`m_4`$ (we have read only the abstract). Theorem 2 and the known values of $`m_n`$ give counterexamples for $`n = 5, 7, 9`$:

```math
m_5 = S_5 = T_5 = 8, \qquad m_7 = S_7 = T_7 = 11, \qquad m_9 = S_9 = T_9 = 14.
```

The values for $`n = 5`$ and $`7`$ use published lower bounds. The value for $`n = 9`$ uses the computer-assisted lower bound in Lin's preprint, so this counterexample depends on it.

That $`S_5 = 8`$ was expected: a [project description of Shi](https://sciences.ucf.edu/math/cbms/wp-content/uploads/sites/36/2022/05/CBMS-Projects.pdf) states it as a conjecture and credits it to X. Diego.

## 2. One step

Write $`(i, j)`$ for row $`i`$, column $`j`$, and think of $`\dot x = Ax`$. So the entry $`(i, j)`$ is a link from variable $`j`$ to variable $`i`$. For a stable $`n \times n`$ matrix $`A`$ and indices $`p, q`$ let

```math
G(\lambda) = \left[(\lambda I - A)^{-1}\right]_{pq}.
```

This is the **response** of $`x_p`$ to an input at $`x_q`$. It means the following. Add the input $`u e^{\lambda t}`$ to the equation of $`x_q`$ and look for a solution of the form $`x(t) = v e^{\lambda t}`$. Then $`(\lambda I - A)v = u e_q`$, where $`e_q`$ is the $`q`$-th unit vector, so $`v_p = G(\lambda)\,u`$. The number $`v_p`$ is the size of the reaction of $`x_p`$. Below we write $`x_p`$, $`a`$, $`b`$ and so on for these sizes, so that $`\dot x`$ becomes $`\lambda x`$. Where we divide by $`\lambda`$, we first simplify the fractions, and the final formulas then also hold at $`\lambda = 0`$.

 Let $`s = \pm 1`$. Call $`(A, p, q, s)`$ **admissible** with $`\omega_0 > 0`$ if

```math
\begin{aligned}
s\,G(0) &< 0, \\
s\,\mathrm{Im}\,G(i\omega) &< 0 \quad \text{for } 0 < \omega < \omega_0, \\
s\,\mathrm{Im}\,G(i\omega) &> 0 \quad \text{for } \omega > \omega_0.
\end{aligned}
```

Let $`\varepsilon, \beta > 0`$. The **long step** adds four coordinates $`a, b, c, d`$ and six entries:

```math
\dot d = \varepsilon s\,x_p, \qquad \dot c = d, \qquad \dot b = c - \beta a, \qquad \dot a = b, \qquad \dot x_q = (\ldots) + a.
```

The **short step** adds $`a, b`$ and three entries: $`\dot b = \varepsilon s\,x_p`$, $`\dot a = b`$, $`\dot x_q = (\ldots) + a`$.

![The long step: a chain from x_p through d, c, b, a back to x_q, with one extra link from a back to b](pictures/long-step.svg)

> **Lemma 1.** Let $`\chi_A`$ be the characteristic polynomial of $`A`$. After a step the characteristic polynomial is $`\chi_A f`$, where $`f(\lambda) = \lambda^2(\lambda^2 + \beta) - \varepsilon s\,G(\lambda)`$ for the long step and $`f(\lambda) = \lambda^2 - \varepsilon s\,G(\lambda)`$ for the short step.
>
> After a long step the response $`\tilde G`$ of $`b`$ to an input at $`a`$ is $`\tilde G = -1 + \lambda^4/f`$. If $`G(0) \ne 0`$, then $`f(0) \ne 0`$ and $`\tilde G(0) = -1`$. Wherever $`f(i\omega) \ne 0`$, the number $`\mathrm{Im}\,\tilde G(i\omega)`$ equals $`\varepsilon \omega^4 / |f(i\omega)|^2`$ times $`s\,\mathrm{Im}\,G(i\omega)`$.

*Proof.* In the long step the new coordinates give $`a = \varepsilon s\,x_p / P`$ with $`P = \lambda^2(\lambda^2 + \beta)`$. The new block has determinant $`P`$, and eliminating it changes $`\lambda I - A`$ by $`-(\varepsilon s/P)\,e_q e_p^T`$. By the determinant lemma the characteristic polynomial is $`P \chi_A (1 - \varepsilon s\,G/P) = \chi_A f`$. The short step is the same with $`P = \lambda^2`$.

For the response put an input $`w`$ at $`a`$. With $`\kappa = -\beta + \varepsilon s\,G/\lambda^2`$ we get $`\lambda a = b + w`$ and $`\lambda b = \kappa a`$, so

```math
\tilde G = \frac{b}{w} = \frac{\kappa}{\lambda^2 - \kappa} = -1 + \frac{\lambda^2}{\lambda^2 - \kappa} = -1 + \frac{\lambda^4}{f}.
```

If $`G(0) \ne 0`$, then $`f(0) = -\varepsilon s\,G(0) \ne 0`$, so $`\tilde G(0) = -1`$. The last formula follows from $`\mathrm{Im}(1/f) = -\mathrm{Im} f / |f|^2`$ and $`\mathrm{Im} f(i\omega) = -\varepsilon s\,\mathrm{Im}\,G(i\omega)`$. ∎

**Counting roots.** Let $`F`$ be a real monic polynomial of degree $`N`$ without roots on the imaginary axis and with $`k`$ roots in the right half-plane. As $`\omega`$ goes from $`0`$ to $`\infty`$, the net change of a continuous argument of $`F(i\omega)`$ is $`(N - 2k)\,\pi/2`$. (Count each root as often as it occurs. While $`\omega`$ goes from $`-\infty`$ to $`\infty`$, the factor $`i\omega - r`$ turns by $`+\pi`$ if the root $`r`$ is on the left and by $`-\pi`$ if it is on the right. Because $`F`$ is real, $`F(-i\omega)`$ is the mirror image of $`F(i\omega)`$, so each half of the way gives half of the total.) For $`\chi_A`$ it is $`n\pi/2`$. Since $`A`$ is stable, $`\chi_A(i\omega) \ne 0`$ for all real $`\omega`$. So $`\chi_A f`$ has no root on the imaginary axis if $`f(i\omega) \ne 0`$ there, and the changes of argument of $`\chi_A`$ and $`f`$ add up. Hence the new matrix is stable if $`f(i\omega) \ne 0`$ for all $`\omega \ge 0`$ and the net change for $`f`$ is

- $`2\pi`$ after a long step, where the degree is $`n + 4`$,
- $`\pi`$ after a short step, where the degree is $`n + 2`$.

> **Lemma 2.** Let $`(A, p, q, s)`$ be admissible with $`\omega_0`$. Put $`y = \omega_0^2`$ and $`g = s\,G(i\omega_0)`$, which is a real number.
>
> 1. If $`R := y(\beta - y) + \varepsilon g > 0`$, the long step gives a stable matrix $`\tilde A`$, $`(\tilde A, b, a, +1)`$ is admissible with the same $`\omega_0`$, and $`\tilde G(i\omega_0) = -1 - y^2/R`$.
> 2. If $`y + \varepsilon g > 0`$, the short step gives a stable matrix.

*Proof of 1.* We follow $`f(i\omega) = \omega^2(\omega^2 - \beta) - \varepsilon s\,G(i\omega)`$.

- At $`\omega = 0`$ it is positive.
- For $`0 < \omega < \omega_0`$ its imaginary part is positive.
- At $`\omega_0`$ it is the negative number $`-R`$.
- For $`\omega > \omega_0`$ its imaginary part is negative, and as $`\omega \to \infty`$ it is asymptotic to $`\omega^4`$.

So it is never 0, and a continuous argument goes from $`0`$ through $`\pi`$ to $`2\pi`$. Hence $`\tilde A`$ is stable. The rest is Lemma 1: $`\tilde G(0) = -1 < 0`$, because $`G(0) \ne 0`$, $`\mathrm{Im}\,\tilde G`$ has the sign of $`s\,\mathrm{Im}\,G`$ at every $`\omega > 0`$, and $`f(i\omega_0) = -R`$.

*Proof of 2.* Now $`f(i\omega) = -\omega^2 - \varepsilon s\,G(i\omega)`$. It is positive at $`0`$, has positive imaginary part up to $`\omega_0`$, equals $`-(y + \varepsilon g) < 0`$ there, has negative imaginary part afterwards, and is asymptotic to $`-\omega^2`$. The argument goes from $`0`$ to $`\pi`$, stays between $`\pi`$ and $`2\pi`$, and tends back to $`\pi`$. The net change is $`\pi`$. ∎

![The curve f starts on the positive real axis, passes through the upper half, crosses the negative real axis at minus R, and returns through the lower half to the positive side: one full turn around 0](pictures/curve.svg)

## 3. Proof of Theorem 1

**The matrices.** Let $`n \ge 6`$ be even. All nonzero entries of $`M_n`$ are $`1`$ except

- $`(1,1) = (6,2) = -1`$,
- $`(6,1) = -14/5`$,
- $`(4k, 4k-1) = -28/5`$ for $`1 \le k \le \lfloor (n-2)/4 \rfloor`$.

The other positions of $`M_6`$ are $`(1,6), (2,3), (3,4), (4,5), (5,6)`$. For even $`n > 6`$ we add rows in groups:

- for each $`t`$ with $`1 \le t \le \lfloor (n-6)/4 \rfloor`$ a group of four, $`4t+3, \ldots, 4t+6`$, with the entries $`(4t-1, 4t+3)`$, $`(4t+3, 4t+4)`$, $`(4t+4, 4t+3)`$, $`(4t+4, 4t+5)`$, $`(4t+5, 4t+6)`$, $`(4t+6, 4t)`$;
- if $`n \equiv 0`$ mod 4, at the end a group of two, $`4t+3, 4t+4`$ with $`t = (n-4)/4`$, with the entries $`(4t-1, 4t+3)`$, $`(4t+3, 4t+4)`$, $`(4t+4, 4t)`$.

This is Cavers' pattern, with the numbers of Cavers' Example 4.3 (1) extended to all even $`n \ge 6`$.

![The 14 by 14 matrix as a grid: the block of 6 rows and two groups of four rows, each with six new entries](pictures/matrix-14.svg)

**The start.** Coordinates 1 and 6 alone, with $`\dot x_1 = -x_1 + x_6`$ and $`\dot x_6 = -\tfrac{14}{5} x_1`$, form a stable matrix with characteristic polynomial $`\lambda^2 + \lambda + \tfrac{14}{5}`$. The response of $`x_6`$ to an input at $`x_6`$ is

```math
G_0(\lambda) = \frac{\lambda + 1}{\lambda^2 + \lambda + 14/5}, \qquad G_0(0) = \frac{5}{14}, \qquad \mathrm{Im}\,G_0(i\omega) = \frac{\omega\,(9/5 - \omega^2)}{|14/5 - \omega^2 + i\omega|^2}.
```

So it is admissible with $`s = -1`$ and $`y = \omega_0^2 = 9/5`$. At $`\omega_0`$ we have $`14/5 - \omega_0^2 = 1`$, so $`G_0(i\omega_0) = 1`$ and $`g = -1`$.

**From the start to 6 rows.** The remaining rows of $`M_6`$ are $`\dot x_5 = x_6`$, $`\dot x_4 = x_5 - \tfrac{28}{5} x_3`$, $`\dot x_3 = x_4`$, $`\dot x_2 = x_3`$, and $`x_6`$ receives $`-x_2`$. This is a long step with $`\varepsilon = 1`$, $`s = -1`$, $`\beta = 28/5`$, except that the coordinates in the loop come in a different order and the negative sign stands on the way back. That changes neither $`f`$ nor the new response. Put $`P = \lambda^2(\lambda^2 + \beta)`$. Without an input $`x_2 = x_6/P`$, so row 6 receives $`-x_6/P`$, and $`f = P + G_0`$ as before. With an input $`w`$ at $`x_3`$ we get $`\lambda x_3 = x_4 + w`$, and from $`x_2 = x_3/\lambda`$, $`x_6 = -G_0 x_2`$, $`x_5 = x_6/\lambda`$ also $`\lambda x_4 = (-\beta - G_0/\lambda^2)\,x_3`$. These are the two equations for $`a`$ and $`b`$ in the proof of Lemma 1. So Lemma 2 (1) holds with $`a = x_3`$, $`b = x_4`$.

**All other groups.** The group of four with number $`t`$ is the long step with $`s = +1`$, $`\varepsilon = 1`$, $`\beta = 28/5`$, $`p = 4t`$, $`q = 4t-1`$ and $`a, b, c, d = 4t+3, 4t+4, 4t+5, 4t+6`$. The next group again has $`p = b`$ and $`q = a`$, as Lemma 2 requires. The final group of two is the short step with $`s = +1`$, $`\varepsilon = 1`$, $`p = n-4`$, $`q = n-5`$ and $`a, b = n-1, n`$.

**Every step is allowed.** We have $`y(\beta - y) = \tfrac95 \cdot \tfrac{19}5 = 6.84`$. By Lemma 2 the numbers $`R`$ of the long steps are

```math
R_1 = 6.84 - 1 = 5.84, \qquad R_{k+1} = 6.84 - 1 - \frac{y^2}{R_k} = 5.84 - \frac{3.24}{R_k}.
```

If $`R_k \ge 5`$ then $`R_{k+1} \ge 5.84 - 0.648 > 5`$. So $`R_k > 5`$ for all $`k`$. For the short step $`y + \varepsilon g = 1.8 - 1 - 3.24/R_k > 0.8 - 0.648 > 0`$. So $`M_n`$ is stable for every even $`n \ge 6`$.

**Counting.** The start has 2 rows and 3 entries, and each step adds 3 entries per 2 rows. So $`M_n`$ has $`3n/2`$ entries. It is irreducible, because each step adds a path that leaves the old coordinates, runs through all new ones and returns.

**Odd n from 7 up.** Cavers' pattern adds to $`B = M_{n-1}`$ one row and column with the entries $`(2, n)`$ and $`(n, 3)`$. Put $`\varepsilon > 0`$ at $`(2, n)`$ and $`1`$ at $`(n, 3)`$. The characteristic polynomial is

```math
\chi_B(\lambda)\left(\lambda - \varepsilon\left[(\lambda I - B)^{-1}\right]_{32}\right).
```

Row 2 of $`B`$ is $`e_3^T`$, so $`e_3^T B^{-1} = e_2^T`$ and $`[(-B)^{-1}]_{32} = -1`$. At $`\varepsilon = 0`$ the eigenvalue 0 is simple, because $`B`$ is invertible. For small $`\varepsilon`$ it moves along a smooth real curve $`\lambda(\varepsilon)`$ with $`\lambda(\varepsilon) = \varepsilon\,[(\lambda(\varepsilon) I - B)^{-1}]_{32}`$ (implicit function theorem). Its derivative at $`\varepsilon = 0`$ is $`[(-B)^{-1}]_{32} = -1`$, so $`\lambda(\varepsilon) = -\varepsilon + O(\varepsilon^2) < 0`$. The eigenvalues of $`B`$ move only a little and stay on the left. So the matrix is stable, with $`3(n-1)/2 + 2 = \lceil 3n/2 \rceil`$ entries. It is irreducible, because the new variable has a link from variable 3 and a link to variable 2. This proves (a). Part (b) follows, since $`m_2, \ldots, m_5 = 3, 5, 6, 8`$ are [known](https://doi.org/10.1016/j.laa.2011.08.011). ∎

**Remark.** Cavers' second choice has $`-2`$ and $`-4`$ in place of $`-14/5`$ and $`-28/5`$, for $`n \equiv 2`$ mod 4. It gives $`y = 1`$, $`R_1 = 2`$ and $`R_{k+1} = 2 - 1/R_k`$, so $`R_k = (k+1)/k > 0`$. These matrices are stable for all such $`n`$ too.

## 4. Theorem 2: one more entry is enough

> **Lemma 3.** A stable $`A`$ has a stationary instability if and only if some principal minor of $`-A`$ is negative.

Here $`A[S]`$ is the submatrix of $`A`$ whose rows and columns belong to the same set $`S`$ of indices, and a **principal minor** is the determinant of such a submatrix. The lemma is a known fact in other words ([Banaji and Pantea](https://doi.org/10.1137/15M1034441), Remark 2.11, about $`P_0`$ matrices, which are the matrices without a negative principal minor).

*Proof.* For $`x > 0`$ and diagonal $`D = \mathrm{diag}(d_i) \ge 0`$,

```math
\det(xI - A + D) = \sum_S \det(-A[S]) \prod_{i \notin S} (x + d_i),
```

where $`S`$ runs through all sets of indices and the empty set contributes a positive term. If no principal minor of $`-A`$ is negative, this is positive for all $`x > 0`$. If $`\det(-A[S]) < 0`$, fix a small $`x > 0`$ with $`\det(xI - A[S]) < 0`$. Let $`D`$ be $`0`$ on $`S`$ and $`t`$ elsewhere. The leading term in $`t`$ is $`t^{n-|S|} \det(xI - A[S])`$, so the determinant is negative for some large $`t`$. Keep this $`t`$. For large $`x`$ the determinant is positive, so there is a positive real root. ∎

**At most one entry more.** Let $`n \ge 4`$. We show $`T_n \le m_n + 1`$. Let $`A`$ be stable and irreducible with $`m_n`$ entries. Irreducibility needs at least $`n`$ entries off the diagonal. If the diagonal had no zero, there would be at least $`2n`$ entries, but $`m_n \le \lceil 3n/2 \rceil < 2n`$. So some diagonal entry is $`0`$. Replace it by a small $`\delta > 0`$. The new matrix is still stable, and its negative has the negative $`1 \times 1`$ minor $`-\delta`$. For even $`n`$ this gives $`T_n \le 3n/2 + 1`$. Clearly $`m_n \le T_n`$.

## 5. Theorem 2: odd n

For odd $`n`$ we have to show $`T_n \le \lceil 3n/2 \rceil`$, so we cannot afford the extra entry. We start from a small matrix $`A`$ for which $`-A`$ has a negative principal minor, and extend $`A`$. A step does not change the old block, so this minor stays.

> **Lemma 4.** Let $`A`$ be stable with $`s\,G(0) < 0`$, $`s\,\mathrm{Im}\,G(i\omega) < 0`$ for all small $`\omega > 0`$, and $`s\,\mathrm{Im}\,G(i\omega_1) > 0`$ for some $`\omega_1 > 0`$. Then the long step with $`\beta = \omega_1^2`$ and small enough $`\varepsilon > 0`$ gives a stable $`\tilde A`$, and $`(\tilde A, b, a, +1)`$ satisfies the same conditions with the same $`\omega_1`$.

*Proof.* Choose $`0 < \delta < u < \omega_1 < v`$ such that $`s\,\mathrm{Im}\,G(i\omega)`$ is negative on $`(0, \delta]`$ and positive on $`[u, v]`$. Here $`f(i\omega) = \omega^2(\omega^2 - \omega_1^2) - \varepsilon s\,G(i\omega)`$, where the first term is negative on $`[\delta, u]`$ and at least $`v^2(v^2 - \omega_1^2) > 0`$ for $`\omega \ge v`$, and $`G`$ is bounded on the imaginary axis. So for small $`\varepsilon`$ the path $`f(i\omega)`$ starts at a positive number and lies in

- the upper half-plane for $`0 < \omega \le \delta`$,
- the left half-plane for $`\delta \le \omega \le u`$,
- the lower half-plane for $`u \le \omega \le v`$,
- the right half-plane for $`\omega \ge v`$.

So it is never 0. A continuous argument starts at 0 and stays in $`(0, \pi)`$, $`(\pi/2, 3\pi/2)`$, $`(\pi, 2\pi)`$ and $`(3\pi/2, 5\pi/2)`$ on the four parts. As $`f(i\omega)`$ is asymptotic to $`\omega^4`$, the argument tends to $`2\pi`$, and $`\tilde A`$ is stable. The conditions for $`\tilde A`$ follow from Lemma 1, since $`G(0) \ne 0`$. ∎

**Two starting matrices.** For $`\omega > 0`$ put $`y = \omega^2`$ and $`I(y) = |\chi_A(i\omega)|^2 \, s\,\mathrm{Im}\,G(i\omega)/\omega`$. This has the sign of $`s\,\mathrm{Im}\,G(i\omega)`$, and it is a polynomial in $`y`$. The reason: $`G = N/\chi_A`$ with a real polynomial $`N`$, so $`|\chi_A(i\omega)|^2\,\mathrm{Im}\,G(i\omega)`$ is the imaginary part of $`N(i\omega)\,\chi_A(-i\omega)`$, which contains only odd powers of $`\omega`$. In Lemma 4 we take $`\omega_1 = 1`$ for the first matrix and $`\omega_1 = \sqrt3`$ for the second.

*5 rows, 8 entries* (the network of [Diego et al.](https://arxiv.org/abs/1708.09645)):

```math
A_5 = \begin{pmatrix} 0 & 1 & 0 & 0 & 0 \\ 0 & 0 & 1 & 0 & 1 \\ 0 & 0 & 0 & 1 & -\tfrac43 \\ 0 & 0 & -\tfrac73 & -\tfrac53 & 0 \\ -1 & 0 & 0 & 0 & 0 \end{pmatrix}
```

The principal minor of $`-A_5`$ on $`1, 2, 3, 5`$ is $`-4/3`$. Take $`p = 2`$, $`q = 1`$, $`s = 1`$. Then $`s\,G(0) = -1`$ and $`I(y) = y\left(-y^2 + \tfrac{17}{9} y - \tfrac{7}{27}\right)`$. So $`I < 0`$ for small $`y > 0`$, and $`I(1) = 17/27 > 0`$.

![The network of the 5-row matrix: a loop through 1, 5, 3 and 2, a direct link from 5 to 2, and variable 4 attached to variable 3](pictures/five.svg)

*7 rows, 11 entries:*

```math
A_7 = \begin{pmatrix} 0 & 0 & 121 & 0 & 0 & 481 & 0 \\ 0 & -6 & 0 & 0 & 1 & 4 & 0 \\ 0 & 0 & 0 & 0 & 0 & 0 & 1 \\ 1 & 0 & 0 & 0 & 0 & 0 & 0 \\ 0 & -25 & 0 & 0 & 0 & 0 & 0 \\ 0 & 0 & -1 & 0 & 1 & 0 & 0 \\ 0 & 0 & 0 & -1 & 0 & 0 & 0 \end{pmatrix}
```

The principal minor of $`-A_7`$ on $`1, 3, 4, 6, 7`$ is $`-481`$. Take $`p = 4`$, $`q = 7`$, $`s = -1`$. Then $`s\,G(0) = -1`$ and $`I(y) = y^2\left(-481 y^2 + 6734 y - 12025\right)`$. So $`I < 0`$ for small $`y > 0`$, and $`I(3) = 34632 > 0`$.

Both matrices are stable and irreducible. The program [check.py](check.py) checks all these facts with exact fractions. It prints the minor, $`s\,G(0)`$ and the positive value of $`I`$. Lean proves what the argument needs: stability, irreducibility, the number of entries, the negative minor and the conditions of Lemma 4. By Lemma 4 we can add four rows and six entries again and again. This gives all odd $`n \ge 5`$ with $`(3n+1)/2 = \lceil 3n/2 \rceil`$ entries. By Lemma 3 they have a stationary instability. ∎

## 6. What stays open

Is $`m_n = \lceil 3n/2 \rceil`$ for all $`n \ge 2`$, as Cavers asks? Is $`T_n = \lfloor 3n/2 \rfloor + 1`$ for all $`n \ge 4`$? Only the upper bounds are proved. For odd $`n \ge 5`$, a positive answer to the first question gives one to the second, because $`m_n \le T_n \le \lceil 3n/2 \rceil`$.

## 7. How the Lean proof differs

The folder [lean](lean/README.md) contains proofs of Theorems 1 and 2, for all $`n`$, that Lean 4 with Mathlib has checked. They use only the three standard axioms of Lean. They do not follow curves around 0.

- **Theorem 1.** For even $`n \ge 6`$ Lean uses algebra: an inequality for imaginary parts passes from the last group of rows back to the first and contradicts the first rows. For odd $`n`$ it uses a compactness argument in place of the small change of eigenvalues. For $`n = 2`$ to $`5`$, where Section 3 uses the literature, Lean has its own small matrices.
- **Theorem 2.** Lean uses the same matrices as Sections 4 and 5. In Lemma 4 it follows a path of matrices from a clearly stable one to the new one and shows that no eigenvalue meets the imaginary axis on the way. Of Lemma 3 it proves the direction that is needed: a negative principal minor of $`-A`$ gives a stationary instability.

The [Lean README](lean/README.md) gives the details.

## 8. Credits

The results of others are linked where they are used. How AI was used, and what Claude, OpenAI Codex and I each did, is described in the [README](README.md#how-ai-was-used). No mathematician has reviewed this work yet. Searches on 28 December 2026 found no earlier proof of the two general bounds. If you know one, please open an issue.
