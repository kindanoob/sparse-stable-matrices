import Cavers.Border
import Cavers.Even

/-! # Odd sizes, and the sizes 2 to 5 -/
open Complex Finset

namespace Cavers

/-- a weight function with one entry changed to `e` -/
noncomputable def change (w : ℕ → ℕ → ℝ) (a b : ℕ) (e : ℝ) (i j : ℕ) : ℝ :=
  if i = a ∧ j = b then e else w i j

lemma change_ne {w : ℕ → ℕ → ℝ} (hw : ∀ i j, w i j ≠ 0) (a b : ℕ) {e : ℝ} (he : e ≠ 0) (i j : ℕ) :
    change w a b e i j ≠ 0 := by
  unfold change; split_ifs
  · exact he
  · exact hw i j

/-- one more index: the positions `(a, N+1)` and `(N+1, b)` keep the matrix stable, if `(a, b)` is
the only position in row `a` and has the entry 1 -/
lemma border_positions {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ → ℝ} {N : ℕ} (hS : Within S N)
    (hB : Stable (toMatrix S w N)) (a b : ℕ) (hab : (a, b) ∈ S)
    (hrow : ∀ k, (a, k) ∈ S ↔ k = b) (w1 : w a b = 1) (w2 : w (N + 1) b = 1) :
    ∃ e : ℝ, 0 < e ∧
      Stable (toMatrix (S ∪ {(a, N + 1), (N + 1, b)}) (change w a (N + 1) e) (N + 1)) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hS a b hab
  have hout : ∀ i j, (N + 1 ≤ i ∨ N + 1 ≤ j) → (i, j) ∉ S := by
    intro i j h h'
    have := hS i j h'
    omega
  refine border_stable (toMatrix S w N) hB _ ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ?_ ?_ ?_ ?_ ?_
  · intro j
    have e1 : a - 1 + 1 = a := by omega
    simp only [toMatrix, Matrix.of_apply, e1, hrow]
    by_cases h : (j : ℕ) + 1 = b
    · have : j = ⟨b - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [if_pos h, if_pos this, h, w1]
    · have : j ≠ ⟨b - 1, by omega⟩ := fun h' => h (by rw [h']; simp; omega)
      rw [if_neg h, if_neg this]
  · intro e i j
    have hi := i.2
    have hj := j.2
    have h1 : ((i : ℕ) + 1, (j : ℕ) + 1) ∈ S ∪ {(a, N + 1), (N + 1, b)} ↔
        ((i : ℕ) + 1, (j : ℕ) + 1) ∈ S := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · exact h
        · omega
      · exact Or.inl
    have h2 : change w a (N + 1) e ((i : ℕ) + 1) ((j : ℕ) + 1) = w (i + 1) (j + 1) := by
      rw [change, if_neg (by omega)]
    simp only [toMatrix, Matrix.of_apply, Fin.val_castSucc, h1, h2]
  · intro e i
    have hi := i.2
    have h1 : ((i : ℕ) + 1, N + 1) ∈ S ∪ {(a, N + 1), (N + 1, b)} ↔ (i : ℕ) + 1 = a := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · exact absurd h (hout _ _ (Or.inr le_rfl))
        · omega
      · intro h; right; left; exact ⟨h, trivial⟩
    simp only [toMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, h1]
    by_cases h : (i : ℕ) + 1 = a
    · have : i = ⟨a - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [if_pos h, if_pos this, change, if_pos ⟨h, rfl⟩]
    · have : i ≠ ⟨a - 1, by omega⟩ := fun h' => h (by rw [h']; simp; omega)
      rw [if_neg h, if_neg this]
  · intro e j
    have hj := j.2
    have h1 : (N + 1, (j : ℕ) + 1) ∈ S ∪ {(a, N + 1), (N + 1, b)} ↔ (j : ℕ) + 1 = b := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · exact absurd h (hout _ _ (Or.inl le_rfl))
        · omega
      · intro h; right; right; exact ⟨trivial, h⟩
    simp only [toMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, h1]
    by_cases h : (j : ℕ) + 1 = b
    · have : j = ⟨b - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [if_pos h, if_pos this, change, if_neg (by omega), h, w2]
    · have : j ≠ ⟨b - 1, by omega⟩ := fun h' => h (by rw [h']; simp; omega)
      rw [if_neg h, if_neg this]
  · intro e
    have h1 : (N + 1, N + 1) ∉ S ∪ {(a, N + 1), (N + 1, b)} := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (h | h)
      · exact hout _ _ (Or.inl le_rfl) h
      · omega
    simp only [toMatrix, Matrix.of_apply, Fin.val_last]
    rw [if_neg h1]

/-- row 2 of the even patterns has the single position `(2, 3)` -/
lemma even_row2 (n : ℕ) (k : ℕ) : (2, k) ∈ evenPattern n ↔ k = 3 := by
  rw [evenPattern]
  split_ifs
  · rw [mem_pat, Row]; omega
  · rw [mem_short, Row']; omega

/-- for every `n ≥ 6` some nonzero numbers at Cavers' positions give a stable matrix -/
theorem pattern_stable {n : ℕ} (hn : 6 ≤ n) :
    ∃ w : ℕ → ℕ → ℝ, (∀ i j, w i j ≠ 0) ∧ Stable (toMatrix (pattern n) w n) := by
  by_cases h : n % 2 = 0
  · refine ⟨weight, weight_ne, ?_⟩
    rw [pattern, if_pos h]
    exact even_stable hn h
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hN : 6 ≤ N := by omega
    have hN2 : N % 2 = 0 := by omega
    obtain ⟨e, he, hs⟩ := border_positions (even_facts hN hN2).1 (even_stable hN hN2) 2 3
      ((even_row2 N 3).2 rfl) (even_row2 N) (by simp [weight])
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    refine ⟨_, change_ne weight_ne 2 (N + 1) he.ne', ?_⟩
    rw [pattern, if_neg h, Nat.add_sub_cancel]
    exact hs

/-! ### Sizes 2 to 5 -/

def S2 : Finset (ℕ × ℕ) := {(1, 1), (1, 2), (2, 1)}
def S4 : Finset (ℕ × ℕ) := {(1, 1), (1, 3), (2, 4), (3, 1), (3, 2), (4, 3)}

noncomputable def w2 (i j : ℕ) : ℝ := if i = 1 then -1 else 1
noncomputable def w4 (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 1 then -1 else if i = 1 then -3 else if i = 4 then -1 else 1

lemma w2_ne (i j : ℕ) : w2 i j ≠ 0 := by unfold w2; split_ifs <;> norm_num
lemma w4_ne (i j : ℕ) : w4 i j ≠ 0 := by unfold w4; split_ifs <;> norm_num

lemma S2_within : Within S2 2 := by
  intro i j h
  simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  omega

lemma S4_within : Within S4 4 := by
  intro i j h
  simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  omega

lemma S2_stable : Stable (toMatrix S2 w2 2) := by
  refine stable_of _ fun l hre him x hx => ?_
  have h1 := hx 0
  have h2 := hx 1
  simp [Fin.sum_univ_succ, toMatrix, S2, w2] at h1 h2
  have h3 : (l ^ 2 + l + 1) * x 1 = 0 := by linear_combination -h1 - (l + 1) * h2
  have h4 : l ^ 2 + l + 1 ≠ 0 := by
    intro h
    have i1 := congrArg Complex.re h
    have i2 := congrArg Complex.im h
    simp [pow_two] at i1 i2
    have : l.im * (2 * l.re + 1) = 0 := by linarith
    have : l.im = 0 := (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [this] at i1
    nlinarith
  have h5 : x 1 = 0 := (mul_eq_zero.1 h3).resolve_left h4
  have h6 : x 0 = 0 := by rw [h2, h5, mul_zero]
  funext i
  fin_cases i
  · exact h6
  · exact h5

lemma quartic_ne {z : ℂ} (hre : 0 ≤ z.re) : z ^ 4 + z ^ 3 + 3 * z ^ 2 + z + 1 ≠ 0 := by
  intro h0
  obtain ⟨a, b⟩ := z
  simp only at hre
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at h1 h2
  have h3 : b * (4 * a ^ 3 + 3 * a ^ 2 + 6 * a + 1 - b ^ 2 * (4 * a + 1)) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with hb | hb
  · subst hb
    have : a ^ 4 + a ^ 3 + 3 * a ^ 2 + a + 1 = 0 := by linarith
    have : 0 < a ^ 4 + a ^ 3 + 3 * a ^ 2 + a + 1 := by positivity
    linarith
  · have h4 : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 + a ^ 3 - 3 * a * b ^ 2 + 3 * a ^ 2
        - 3 * b ^ 2 + a + 1 = 0 := by linarith
    have h5 : b ^ 2 * (4 * a + 1) = 4 * a ^ 3 + 3 * a ^ 2 + 6 * a + 1 := by linarith
    have h6 : (a ^ 4 + a ^ 3 + 3 * a ^ 2 + a + 1) * (4 * a + 1) ^ 2
        - (6 * a ^ 2 + 3 * a + 3) * (4 * a ^ 3 + 3 * a ^ 2 + 6 * a + 1) * (4 * a + 1)
        + (4 * a ^ 3 + 3 * a ^ 2 + 6 * a + 1) ^ 2 = 0 := by
      rw [← h5]
      linear_combination (4 * a + 1) ^ 2 * h4
    have h7 : (a ^ 4 + a ^ 3 + 3 * a ^ 2 + a + 1) * (4 * a + 1) ^ 2
        - (6 * a ^ 2 + 3 * a + 3) * (4 * a ^ 3 + 3 * a ^ 2 + 6 * a + 1) * (4 * a + 1)
        + (4 * a ^ 3 + 3 * a ^ 2 + 6 * a + 1) ^ 2 < 0 := by
      have p1 := pow_nonneg hre 2
      have p2 := pow_nonneg hre 3
      have p3 := pow_nonneg hre 4
      have p4 := pow_nonneg hre 5
      have p5 := pow_nonneg hre 6
      ring_nf
      nlinarith
    linarith

lemma S4_stable : Stable (toMatrix S4 w4 4) := by
  refine stable_of _ fun l hre him x hx => ?_
  have h1 := hx 0
  have h2 := hx 1
  have h3 := hx 2
  have h4 := hx 3
  simp [Fin.sum_univ_succ, toMatrix, S4, w4] at h1 h2 h3 h4
  have e : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have h5 : (l ^ 4 + l ^ 3 + 3 * l ^ 2 + l + 1) * x 1 = 0 := by
    linear_combination h1 + (l + 1) * h3 - (l ^ 2 + l + 3) * h4 - l * (l ^ 2 + l + 3) * h2
  have x1 : x 1 = 0 := (mul_eq_zero.1 h5).resolve_left (quartic_ne hre)
  have x3 : x 3 = 0 := by rw [h2, x1, mul_zero]
  have x2 : x 2 = 0 := by rw [x3, mul_zero] at h4; simpa using h4
  have x0 : x 0 = 0 := by rw [x1, x2] at h3; simpa using h3
  funext i
  rcases e i with h | h | h | h <;> rw [h] <;> assumption

lemma reach_all {S : Finset (ℕ × ℕ)} {n : ℕ} (c : ℕ)
    (h : ∀ a, 1 ≤ a → a ≤ n → Reach S a c ∧ Reach S c a) :
    ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach S a b :=
  fun a b a1 a2 b1 b2 => (h a a1 a2).1.trans (h b b1 b2).2

/-- what we need from a finite set of positions -/
lemma exists_of {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hw : ∀ i j, w i j ≠ 0)
    (hS : Within S n) (hs : Stable (toMatrix S w n))
    (h : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach S a b) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ nnz A = S.card :=
  ⟨_, irred_toMatrix hw hS hn h, hs, nnz_toMatrix hw hS⟩

/-- for every `n ≥ 2` there is a stable irreducible matrix with `⌈3n/2⌉` nonzero entries -/
theorem exists_matrix {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ nnz A = (3 * n + 1) / 2 := by
  by_cases h6 : 6 ≤ n
  · obtain ⟨w, hw, hs⟩ := pattern_stable h6
    obtain ⟨h1, h2, h3⟩ := pattern_facts h6
    rw [← h2]
    exact exists_of (by omega) hw h1 hs h3
  · obtain h | h | h | h : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    all_goals subst h
    · refine exists_of (S := S2) (by omega) w2_ne S2_within S2_stable (reach_all 1 ?_)
      have a : Reach S2 1 2 := .single (by decide)
      have b : Reach S2 2 1 := .single (by decide)
      intro k h1 h2
      interval_cases k
      · exact ⟨.refl, .refl⟩
      · exact ⟨b, a⟩
    · obtain ⟨e, he, hs⟩ := border_positions S2_within S2_stable 2 1 (by decide)
        (by intro k; simp [S2]) (by simp [w2]) (by simp [w2])
      refine exists_of (S := S2 ∪ {(2, 2 + 1), (2 + 1, 1)}) (by omega) (change_ne w2_ne _ _ he.ne')
        ?_ hs (reach_all 1 ?_)
      · intro i j h
        simp only [S2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
        omega
      · have a : Reach (S2 ∪ {(2, 2 + 1), (2 + 1, 1)}) 1 2 := .single (by decide)
        have b : Reach (S2 ∪ {(2, 2 + 1), (2 + 1, 1)}) 2 1 := .single (by decide)
        have c : Reach (S2 ∪ {(2, 2 + 1), (2 + 1, 1)}) 2 3 := .single (by decide)
        have d : Reach (S2 ∪ {(2, 2 + 1), (2 + 1, 1)}) 3 1 := .single (by decide)
        intro k h1 h2
        interval_cases k
        · exact ⟨.refl, .refl⟩
        · exact ⟨b, a⟩
        · exact ⟨d, a.trans c⟩
    · refine exists_of (S := S4) (by omega) w4_ne S4_within S4_stable (reach_all 3 ?_)
      have a : Reach S4 1 3 := .single (by decide)
      have b : Reach S4 2 4 := .single (by decide)
      have c : Reach S4 3 1 := .single (by decide)
      have d : Reach S4 3 2 := .single (by decide)
      have e : Reach S4 4 3 := .single (by decide)
      intro k h1 h2
      interval_cases k
      · exact ⟨a, c⟩
      · exact ⟨b.trans e, d⟩
      · exact ⟨.refl, .refl⟩
      · exact ⟨e, d.trans b⟩
    · obtain ⟨ε, he, hs⟩ := border_positions S4_within S4_stable 2 4 (by decide)
        (by intro k; simp [S4]) (by simp [w4]) (by simp [w4])
      refine exists_of (S := S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) (by omega) (change_ne w4_ne _ _ he.ne')
        ?_ hs (reach_all 3 ?_)
      · intro i j h
        simp only [S4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
        omega
      · have a : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 1 3 := .single (by decide)
        have b : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 2 4 := .single (by decide)
        have c : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 3 1 := .single (by decide)
        have d : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 3 2 := .single (by decide)
        have e : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 4 3 := .single (by decide)
        have f : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 2 5 := .single (by decide)
        have g : Reach (S4 ∪ {(2, 4 + 1), (4 + 1, 4)}) 5 4 := .single (by decide)
        intro k h1 h2
        interval_cases k
        · exact ⟨a, c⟩
        · exact ⟨b.trans e, d⟩
        · exact ⟨.refl, .refl⟩
        · exact ⟨e, d.trans b⟩
        · exact ⟨g.trans e, d.trans f⟩

end Cavers
