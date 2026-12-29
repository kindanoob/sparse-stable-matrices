"""Exact checks for PROOF.md: stable irreducible matrices with at most ceil(3n/2) nonzero entries.

Needs only Python 3.9 or newer. All numbers are whole numbers or exact fractions, so there are no rounding errors.
    python check.py        Theorem 1 for all sizes from 6 to 60
    python check.py 100    Theorem 1 for all sizes from 6 to 100
Both also check the starting matrices of Theorem 2 and their extensions, which cover all odd sizes from 5 to 31,
and at the end they damage the input in several ways, feed unstable and unconnected matrices to the tests, and make sure that all of this is found.

The program tests the theorems for many sizes. It does not replace the proof, which covers every size.
Entry (i, j) means row i, column j, counted from 1.
"""
import sys
from fractions import Fraction as F
from math import lcm


# ---------- general tools ----------

def characteristic(A, n):
    """Coefficients c[0..n] of det(x I - A) = c[0] x^n + ... + c[n], integer matrices B[0..n-1] and a number q with
    adjugate(x I - A) = sum of B[k] / q^k * x^(n-1-k) (Faddeev and LeVerrier for q A). A is a dict (i, j) -> value."""
    q = lcm(*[F(v).denominator for v in A.values()])
    rows = [[] for _ in range(n)]
    for (i, j), v in A.items():
        rows[i - 1].append((j - 1, int(v * q)))
    B = [[int(i == j) for j in range(n)] for i in range(n)]
    c, Bs = [F(1)], [B]
    for k in range(1, n + 1):
        P = [[sum(v * B[j][m] for j, v in row) for m in range(n)] for row in rows]
        trace = sum(P[i][i] for i in range(n))
        need(trace % k == 0, "division in Faddeev-LeVerrier")
        ck = -trace // k
        c.append(F(ck, q ** k))
        for i in range(n):
            P[i][i] += ck
        B = P
        if k < n:
            Bs.append(B)
    need(all(v == 0 for row in B for v in row), "Cayley-Hamilton")      # a check of the calculation itself
    return c, Bs, q


def is_stable(c):
    """Routh's test for monic polynomials with Fraction coefficients: True exactly if all roots of c[0] x^n + ... + c[n] have negative real part."""
    a, b = list(c[0::2]), list(c[1::2])
    while b:
        if a[0] <= 0 or b[0] <= 0:
            return False
        r = a[0] / b[0]
        a, b = b, [a[k + 1] - (r * b[k + 1] if k + 1 < len(b) else 0) for k in range(len(a) - 1)]
    return a[0] > 0


def well_formed(A, n):
    """All positions lie in the matrix, and no stored value is zero."""
    return all(1 <= i <= n and 1 <= j <= n and v != 0 for (i, j), v in A.items())


def strongly_connected(A, n):
    for turned in (False, True):
        seen, todo = {1}, [1]
        while todo:
            v = todo.pop()
            for (i, j) in A:
                if turned:
                    i, j = j, i
                if i == v and j not in seen:
                    seen.add(j)
                    todo.append(j)
        if len(seen) < n:
            return False
    return True


def determinant(M):
    M, d = [list(map(F, r)) for r in M], F(1)
    for k in range(len(M)):
        p = next((i for i in range(k, len(M)) if M[i][k]), None)
        if p is None:
            return F(0)
        if p != k:
            M[k], M[p], d = M[p], M[k], -d
        d *= M[k][k]
        for i in range(k + 1, len(M)):
            r = M[i][k] / M[k][k]
            M[i] = [x - r * y for x, y in zip(M[i], M[k])]
    return d


def value(p, x):
    return sum(v * x ** k for k, v in enumerate(p))


def times(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def response(A, n, p, q, data=None):
    """For G(x) = [(x I - A)^(-1)] in row p, column q: returns G(0) and polynomials I, R, D in y = w^2 with
    Im G(iw) = w I(y) / D(y) and Re G(iw) = R(y) / D(y), D > 0 for stable A."""
    c, Bs, s = data or characteristic(A, n)
    chi = c[::-1]
    num = [F(Bs[k][p - 1][q - 1], s ** k) for k in range(n)][::-1]
    even = lambda f: [v * (-1) ** k for k, v in enumerate(f[0::2])]
    odd = lambda f: [v * (-1) ** k for k, v in enumerate(f[1::2])]
    a, b, e, o = even(num), odd(num) or [F(0)], even(chi), odd(chi)
    minus = lambda f, g, sign: [(f[k] if k < len(f) else 0) + sign * (g[k] if k < len(g) else 0) for k in range(max(len(f), len(g)))]
    return num[0] / chi[0], minus(times(b, e), times(a, o), -1), minus(times(a, e), [F(0)] + times(b, o), 1), \
        minus(times(e, e), [F(0)] + times(o, o), 1)


# ---------- Theorem 1: Cavers' matrices ----------

def cavers_pattern(n):
    """The positions of M_n, copied from Section 4.1 of Cavers (2021)."""
    if n % 2:
        return cavers_pattern(n - 1) | {(2, n), (n, 3)}
    P = {(1, 1), (1, 6), (2, 3), (3, 4), (4, 3), (4, 5), (5, 6), (6, 1), (6, 2)}
    t = 1
    while 4 * t + 6 <= n:
        P |= {(4*t-1, 4*t+3), (4*t+3, 4*t+4), (4*t+4, 4*t+3), (4*t+4, 4*t+5), (4*t+5, 4*t+6), (4*t+6, 4*t)}
        t += 1
    if n % 4 == 0:
        P |= {(4*t-1, 4*t+3), (4*t+3, 4*t+4), (4*t+4, 4*t)}
    return P


def cavers_matrix(n, gamma, beta, eps=None):
    A = {p: F(1) for p in cavers_pattern(n)}
    A[1, 1] = A[6, 2] = F(-1)
    A[6, 1] = -gamma
    for (i, j) in A:
        if i == j + 1 and i % 4 == 0:
            A[i, j] = -beta
    if n % 2:
        A[2, n] = eps
    return A


def expected_matrix(n, gamma, beta, eps):
    """The same matrix, described a second time row by row, in the way Figures 2 and 3 of Cavers show it:
    N is the last even size, and every row lists its columns and values."""
    N = n - n % 2
    rows = {1: {1: F(-1), 6: F(1)}, 2: {3: F(1)}, 6: {1: -gamma, 2: F(-1)}}
    for r in range(3, N + 1):
        kind = (r - 3) % 4                       # place in its group of four: 0, 1, 2, 3
        if kind == 0:
            rows[r] = {r + 1: F(1)}
            if r + 4 <= N:
                rows[r][r + 4] = F(1)
        elif kind == 1:
            rows[r] = {r - 1: -beta, r + 1: F(1)} if r + 2 <= N else {r - 4: F(1)}
        elif kind == 2:
            rows[r] = {r + 1: F(1)}
        elif r > 6:
            rows[r] = {r - 6: F(1)}
    if n > N:
        rows[2][n] = eps
        rows[n] = {3: F(1)}
    return {(r, c): v for r, row in rows.items() for c, v in row.items()}


def check_even_or_odd(A, n, gamma, beta, eps):
    need(well_formed(A, n), "a position or a zero value, n = %d" % n)
    need(A == expected_matrix(n, gamma, beta, eps), "not Cavers' pattern and numbers, n = %d" % n)
    need(len(A) == (3 * n + 1) // 2 and strongly_connected(A, n), "entries or connection, n = %d" % n)


# the numbers gamma and beta of Cavers' Example 4.3, written a second time
CONSTANTS = {"14/5 and 28/5": (F("2.8"), F("5.6")), "2 and 4": (F(2), F(4))}


def check_constants(name, gamma, beta):
    need((gamma, beta) == CONSTANTS[name], "the numbers %s" % name)


def theorem_1(limit):
    print("Theorem 1: Cavers' matrices")
    for name, gamma, beta, sizes in (("14/5 and 28/5", F(14, 5), F(28, 5), range(6, limit + 1)),
                                     ("2 and 4", F(2), F(4), range(6, limit + 1, 4))):
        check_constants(name, gamma, beta)
        y = gamma - 1
        R, count = y * (beta - y) - 1, 0
        for n in sizes:
            eps = F(1, 8)
            while True:
                A = cavers_matrix(n, gamma, beta, eps)
                data = characteristic(A, n)
                if is_stable(data[0]):
                    break
                need(n % 2 == 1 and eps > F(1, 10 ** 9), "not stable, n = %d" % n)
                eps /= 2
            check_even_or_odd(A, n, gamma, beta, eps)
            if n % 4 == 2:                       # what Lemma 2 predicts for the response, p = n-2, q = n-3
                g0, I, Re, D = response(A, n, n - 2, n - 3, data)
                need(g0 == -1 and value(I, y) == 0 and value(Re, y) / value(D, y) == -1 - y * y / R, "values of the response (Lemma 2), n = %d" % n)
                k = next(i for i, v in enumerate(I) if v)
                need([v != 0 for v in I[k:]].count(True) == 2 and I[k] < 0 < I[k + 1], "sign of the imaginary part (Lemma 2), n = %d" % n)
                R = y * (beta - y) - 1 - y * y / R
            count += 1
        print("  numbers %-14s %3d sizes from 6 to %d: Cavers' pattern, stable, connected, 3n/2 entries (rounded up)" % (name, count, sizes[-1]))


# ---------- Theorem 2: odd sizes with a stationary instability ----------

def read(text):
    return {tuple(map(int, t.split("=")[0].split(","))): F(t.split("=")[1]) for t in text.split()}


SEEDS = (                                        # size, matrix, set S, p, q, s, y
    (5, read("1,2=1 2,3=1 2,5=1 3,4=1 3,5=-4/3 4,3=-7/3 4,4=-5/3 5,1=-1"), (1, 2, 3, 5), 2, 1, 1, F(1)),
    (7, read("1,3=121 1,6=481 2,2=-6 2,5=1 2,6=4 3,7=1 4,1=1 5,2=-25 6,3=-1 6,5=1 7,4=-1"), (1, 3, 4, 6, 7), 4, 7, -1, F(3)),
)

# A second copy of the two matrices, as full tables, and the exact values that belong to them:
# the principal minor of -A on S, s G(0), the coefficients of I(y) from y^0 on, and I at the point y.
TABLES = {
    5: ("""0 1 0 0 0
           0 0 1 0 1
           0 0 0 1 -4/3
           0 0 -7/3 -5/3 0
           -1 0 0 0 0""",
        F(-4, 3), F(-1), [F(0), F(-7, 27), F(17, 9), F(-1)], F(17, 27)),
    7: ("""0 0 121 0 0 481 0
           0 -6 0 0 1 4 0
           0 0 0 0 0 0 1
           1 0 0 0 0 0 0
           0 -25 0 0 0 0 0
           0 0 -1 0 1 0 0
           0 0 0 -1 0 0 0""",
        F(-481), F(-1), [F(0), F(0), F(-12025), F(6734), F(-481)], F(34632)),
}


def check_seed(n, A, S, p, q, s, y):
    need(well_formed(A, n), "a position or a zero value in a starting matrix")
    text, minor, g0, I, at_y = TABLES[n]
    table = [[F(v) for v in line.split()] for line in text.splitlines()]
    need(A == {(i + 1, j + 1): v for i, row in enumerate(table) for j, v in enumerate(row) if v}, "starting matrix, n = %d" % n)
    need(is_stable(characteristic(A, n)[0]), "starting matrix not stable")
    G0, J, _, _ = response(A, n, p, q)
    J = [s * v for v in J]                       # now J is the polynomial I(y) of PROOF.md
    while J and J[-1] == 0:
        J.pop()
    need(determinant([[-A.get((i, j), F(0)) for j in S] for i in S]) == minor and s * G0 == g0 and J == I
         and value(J, y) == at_y, "exact values of the starting matrix, n = %d" % n)
    print("  start with %d rows: principal minor of -A = %s, s G(0) = %s, I(%s) = %s" % (n, minor, g0, y, at_y))


def check_step(A, B, n, p, q, s, y, eps):
    """B must be A with the six entries of the long step for the new rows n+1, ..., n+4 (a, b, c, d in PROOF.md)."""
    new = {(n + 4, p): eps * s, (n + 3, n + 4): 1, (n + 2, n + 3): 1, (n + 2, n + 1): -y, (n + 1, n + 2): 1, (q, n + 1): 1}
    need(eps > 0 and not set(new) & set(A) and B == {**A, **new}, "long step from n = %d" % n)


def theorem_2():
    print("Theorem 2: odd sizes")
    for n, A, S, p, q, s, y in SEEDS:
        check_seed(n, A, S, p, q, s, y)
        sizes = []
        while True:
            need(well_formed(A, n) and len(A) == (3 * n + 1) // 2 and strongly_connected(A, n), "entries or connection, n = %d" % n)
            minor = determinant([[-A.get((i, j), F(0)) for j in S] for i in S])
            need(minor < 0, "minor")
            g0, I, _, _ = response(A, n, p, q)
            low = next(v for v in I if v)
            need(s * g0 < 0 and s * low < 0 < s * value(I, y), "conditions of Lemma 4, n = %d" % n)
            sizes.append(n)
            if n + 4 > 31:
                break
            eps = F(1)
            while True:                          # rows a, b, c, d of Section 2
                a, b, cc, d = n + 1, n + 2, n + 3, n + 4
                B = dict(A)
                B.update({(d, p): eps * s, (cc, d): F(1), (b, cc): F(1), (b, a): -y, (a, b): F(1), (q, a): F(1)})
                check_step(A, B, n, p, q, s, y, eps)
                if is_stable(characteristic(B, n + 4)[0]):
                    break
                eps /= 16
                need(eps > F(1, 10 ** 60), "no small eps found")
            A, n, p, q, s = B, n + 4, b, a, 1
        print("  sizes %s: stable, connected, (3n+1)/2 entries, negative principal minor" % ", ".join(map(str, sizes)))


# ---------- does the program notice mistakes? ----------

def damage_test():
    print("Damaged input")
    numbers = F(14, 5), F(28, 5), F(1, 8)
    seven, five = SEEDS[1], SEEDS[0]

    def move(A, old, new):
        B = dict(A)
        B[new] = B.pop(old)
        return B

    def step(back, forth):                       # the first long step from the 5-row matrix, p = 2, q = 1
        A, eps = five[1], F(1, 4096)
        check_step(A, {**A, (9, 2): eps, (8, 9): F(1), (7, 8): F(1), (7, 6): back, (6, 7): F(1), (1, 6): forth}, 5, 2, 1, 1, F(1), eps)

    step(F(-1), F(1))                            # the correct step must pass
    M7, M8 = cavers_matrix(7, *numbers), cavers_matrix(8, *numbers)
    tests = [
        ("one entry of M_7 moved", lambda: check_even_or_odd(move(M7, (7, 3), (7, 5)), 7, *numbers)),
        ("one number of M_8 changed", lambda: check_even_or_odd({**M8, (6, 1): F(-3)}, 8, *numbers)),
        ("one entry of M_8 replaced by a zero", lambda: check_even_or_odd({**M8, (2, 3): F(0)}, 8, *numbers)),
        ("5-row matrix with a rescaled coordinate", lambda: check_seed(5, {**five[1], (1, 2): F(1, 2), (2, 3): F(2), (2, 5): F(2)}, *five[2:])),
        ("7-row matrix with one number changed", lambda: check_seed(7, {**seven[1], (6, 5): F(2)}, *seven[2:])),
        ("14/5 replaced by 29/10", lambda: check_constants("14/5 and 28/5", F(29, 10), F(28, 5))),
        ("an entry 1 of a long step replaced by 2", lambda: step(F(-1), F(2))),
        ("an entry -beta of a long step changed a little", lambda: step(F(-999, 1000), F(1))),
    ]
    # stable, but variable 3 stands alone, or has a link in one direction only
    apart = {(1, 2): F(1), (2, 1): F(-1), (2, 2): F(-1), (3, 3): F(-1)}
    need(is_stable(characteristic(apart, 3)[0]) and not any(strongly_connected(B, 3) for B in
         (apart, {**apart, (1, 3): F(1)}, {**apart, (3, 1): F(1)})), "connection test")
    # connected, but one sign is wrong; and x^3 + x^2 + x + 2, which has only positive coefficients
    unstable = {**M8, (4, 3): F(28, 5)}
    need(strongly_connected(unstable, 8) and not is_stable(characteristic(unstable, 8)[0])
         and not is_stable([F(1), F(1), F(1), F(2)]), "stability test")
    print("  found: matrices that are not connected, and ones that are not stable")
    for what, run in tests:
        try:
            run()
        except Failed:
            print("  found: " + what)
        else:
            need(False, "damage not noticed: " + what)


class Failed(Exception):
    pass


def need(condition, what):
    if not condition:
        raise Failed(what)


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    if limit < 6:
        sys.exit("Please give a size of at least 6.")
    try:
        theorem_1(limit)
        theorem_2()
        damage_test()
    except Failed as e:
        sys.exit("FAILED: %s" % e)
    print("ALL CHECKS PASSED")
