import Cavers.Stationary

/-!
# Stable matrices with at most `⌈3n/2⌉` nonzero entries

Conjectures 4.2 and 4.5 of M. Cavers, Linear Algebra and its Applications 613 (2021) 87-114,
and the theorem that a stationary instability needs at most one more entry.

To see what is proved, read the statements here and these definitions:
`HasEig`, `Stable`, `Irred`, `nnz`, `m` in `Cavers/Basic.lean`,
`StatInst` in `Cavers/Minor.lean`, `T` in `Cavers/Stationary.lean`, and
`six`, `four`, `two`, `pat`, `evenPattern`, `pattern` in `Cavers/Pattern.lean`.
For natural numbers `(3 * n + 1) / 2` is `3n/2` rounded up.
-/
open Cavers

/-- **Conjecture 4.2.** For `n ≥ 6` Cavers' pattern `M_n` is irreducible, has `⌈3n/2⌉` nonzero
entries, and is the pattern of a stable real matrix. Positions are counted from 1. -/
theorem conjecture_4_2 (n : ℕ) (hn : 6 ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j ≠ 0 ↔ ((i : ℕ) + 1, (j : ℕ) + 1) ∈ pattern n) ∧
    Irred A ∧ Stable A ∧ nnz A = (3 * n + 1) / 2 := by
  obtain ⟨w, hw, hs⟩ := pattern_stable hn
  obtain ⟨h1, h2, h3⟩ := pattern_facts hn
  exact ⟨toMatrix (pattern n) w n, toMatrix_ne hw, irred_toMatrix hw h1 (by omega) h3, hs,
    by rw [nnz_toMatrix hw h1, h2]⟩

/-- **Conjecture 4.5.** For `n ≥ 2` there is a stable irreducible real `n × n` matrix with exactly
`⌈3n/2⌉` nonzero entries. So the smallest possible number `m n` is at most `⌈3n/2⌉`. -/
theorem conjecture_4_5 (n : ℕ) (hn : 2 ≤ n) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ nnz A = (3 * n + 1) / 2) ∧
    m n ≤ (3 * n + 1) / 2 :=
  ⟨exists_matrix hn, Nat.sInf_le (exists_matrix hn)⟩

/-- **Theorem 2.** For `n ≥ 4` a stationary instability needs at most one entry more than stability
alone, and at most `⌊3n/2⌋ + 1` entries. -/
theorem theorem_2 (n : ℕ) (hn : 4 ≤ n) : m n ≤ T n ∧ T n ≤ m n + 1 ∧ T n ≤ 3 * n / 2 + 1 := by
  have h1 := exists_one_more (n := n) (by omega)
  have h2 : T n ≤ m n + 1 := Nat.sInf_le h1
  have h3 := (conjecture_4_5 n (by omega)).2
  refine ⟨?_, h2, ?_⟩
  · obtain ⟨A, a1, a2, -, a3⟩ : T n ∈ {k | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        Irred A ∧ Stable A ∧ StatInst A ∧ nnz A = k} := Nat.sInf_mem ⟨_, h1⟩
    exact Nat.sInf_le ⟨A, a1, a2, a3⟩
  · by_cases h : n % 2 = 0
    · omega
    · have : T n ≤ (3 * n + 1) / 2 := Nat.sInf_le (exists_odd (by omega) (by omega))
      omega

/-- **Theorem 2, odd `n`.** For odd `n ≥ 5` there is a stable irreducible `n × n` matrix with a
stationary instability and exactly `⌈3n/2⌉` nonzero entries. -/
theorem theorem_2_odd (n : ℕ) (hn : 5 ≤ n) (h : n % 2 = 1) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ StatInst A ∧ nnz A = (3 * n + 1) / 2) ∧
    T n ≤ (3 * n + 1) / 2 :=
  ⟨exists_odd hn h, Nat.sInf_le (exists_odd hn h)⟩

#print axioms conjecture_4_2
#print axioms conjecture_4_5
#print axioms theorem_2
#print axioms theorem_2_odd
