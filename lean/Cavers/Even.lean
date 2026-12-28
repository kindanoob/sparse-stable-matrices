import Cavers.Chain
import Cavers.Pattern

/-! # The even sizes -/
open Complex Finset

namespace Cavers

/-- Cavers' numbers (Example 4.3 (1)): all entries are 1 except these -/
noncomputable def weight (i j : ℕ) : ℝ :=
  if (i = 1 ∧ j = 1) ∨ (i = 6 ∧ j = 2) then -1
  else if i = 6 ∧ j = 1 then -(14 / 5)
  else if i % 4 = 0 ∧ j + 1 = i then -(28 / 5)
  else 1

lemma weight_ne (i j : ℕ) : weight i j ≠ 0 := by
  unfold weight; split_ifs <;> norm_num

/-- the eigenvector equations have only the zero solution -/
lemma equations_zero {l : ℂ} (hre : 0 ≤ l.re) (him : 0 ≤ l.im) {X : ℕ → ℂ} {t : ℕ}
    (r1 : l * X 1 = -X 1 + X 6) (r2 : l * X 2 = X 3) (r6 : l * X 6 = -(14 / 5) * X 1 - X 2)
    (r3 : ∀ s ≤ t, l * X (4 * s + 3) = X (4 * s + 4) + X (4 * s + 7))
    (r4 : ∀ s ≤ t, l * X (4 * s + 4) = -(28 / 5) * X (4 * s + 3) + X (4 * s + 5))
    (r5 : ∀ s ≤ t, l * X (4 * s + 5) = X (4 * s + 6))
    (r0 : ∀ s < t, l * X (4 * s + 10) = X (4 * s + 4))
    (hend : X (4 * t + 7) = 0 ∨
      (l * X (4 * t + 7) = X (4 * t + 8) ∧ l * X (4 * t + 8) = X (4 * t + 4))) :
    X 1 = 0 ∧ X 2 = 0 ∧ X (4 * t + 7) = 0 ∧ ∀ s ≤ t, X (4 * s + 3) = 0 ∧ X (4 * s + 4) = 0 ∧
      X (4 * s + 5) = 0 ∧ X (4 * s + 6) = 0 := by
  by_cases hl : l = 0
  · subst hl
    simp only [zero_mul] at r1 r2 r6 r3 r4 r5 r0 hend
    have h6 : ∀ s ≤ t, X (4 * s + 6) = 0 := fun s hs => (r5 s hs).symm
    have h7t : X (4 * t + 7) = 0 := by
      rcases hend with h | ⟨-, h⟩
      · exact h
      · have := r3 t le_rfl
        rw [← h, zero_add] at this
        exact this.symm
    have h4 : ∀ s ≤ t, X (4 * s + 4) = 0 := by
      intro s hs
      rcases hs.lt_or_eq with h | h
      · exact (r0 s h).symm
      · subst h
        have := r3 s le_rfl
        rw [h7t, add_zero] at this
        exact this.symm
    have h3 : ∀ s ≤ t, X (4 * s + 3) = 0 := by
      intro s hs
      cases s with
      | zero => exact r2.symm
      | succ s =>
        have := r3 s (by omega)
        rw [h4 s (by omega), zero_add] at this
        exact this.symm
    have h60 : X 6 = 0 := h6 0 (Nat.zero_le _)
    have h1 : X 1 = 0 := by rw [h60] at r1; linear_combination r1
    refine ⟨h1, by rw [h1] at r6; linear_combination r6, h7t, fun s hs => ⟨h3 s hs, h4 s hs, ?_, h6 s hs⟩⟩
    have := r4 s hs
    rw [h3 s hs] at this
    linear_combination -this
  · let P : ℕ → ℂ := fun s => X (4 * s + 3)
    let Q : ℕ → ℂ := fun s => Nat.casesOn s (l * X 6 + X 3) fun s => l * X (4 * s + 3)
    have hQ : ∀ s ≤ t, Q s = l * X (4 * s + 6) + X (4 * s + 3) := by
      intro s hs
      cases s with
      | zero => rfl
      | succ s =>
        change l * X (4 * s + 3) = l * X (4 * s + 10) + X (4 * s + 7)
        rw [r3 s (by omega), r0 s (by omega)]
    have hstep : ∀ s ≤ t, l * Q s = ((l ^ 2) ^ 2 + 28 / 5 * l ^ 2 + 1) * Q (s + 1)
        - (l ^ 2) ^ 2 * P (s + 1) := by
      intro s hs
      rw [hQ s hs]
      change _ = _ * (l * X (4 * s + 3)) - _ * X (4 * s + 7)
      linear_combination (-l ^ 2) * r5 s hs - l ^ 3 * r4 s hs - l ^ 4 * r3 s hs
    have hc : (l ^ 2 + 14 / 5 + l) * Q 0 = (l ^ 2 + 9 / 5) * P 0 := by
      change (l ^ 2 + 14 / 5 + l) * (l * X 6 + X 3) = (l ^ 2 + 9 / 5) * X 3
      linear_combination l * (l + 1) * r6 - 14 / 5 * l * r1 - (l + 1) * r2
    -- the chain and what follows from it
    have main : X (4 * t + 7) = 0 ∧ ∀ s ≤ t, P s = 0 ∧ Q s = 0 := by
      rcases hend with h | ⟨h, h'⟩
      · refine ⟨h, chain_zero hre him hl (L := t) (Or.inl ?_) (fun s _ => rfl)
          (fun s hs => hstep s hs.le) hc⟩
        rw [hQ t le_rfl]
        change _ = _ * X (4 * t + 3)
        have h3 := r3 t le_rfl
        rw [h, add_zero] at h3
        linear_combination (-l) * r5 t le_rfl - l ^ 2 * r4 t le_rfl - l ^ 3 * h3
      · have := chain_zero hre him hl (L := t + 1) (P := P) (Q := Q) (Or.inr ?_) (fun s _ => rfl)
          (fun s hs => hstep s (by omega)) hc
        · exact ⟨(this (t + 1) le_rfl).1, fun s hs => this s (by omega)⟩
        · change l * X (4 * t + 3) = _ * X (4 * t + 7)
          linear_combination r3 t le_rfl - l * h - h'
    obtain ⟨h7, hPQ⟩ := main
    have cancel : ∀ {y : ℂ}, l * y = 0 → y = 0 := fun h => (mul_eq_zero.1 h).resolve_left hl
    have h3 : ∀ s ≤ t, X (4 * s + 3) = 0 := fun s hs => (hPQ s hs).1
    have h6 : ∀ s ≤ t, X (4 * s + 6) = 0 := by
      intro s hs
      have := (hPQ s hs).2
      rw [hQ s hs, h3 s hs, add_zero] at this
      exact cancel this
    have h5 : ∀ s ≤ t, X (4 * s + 5) = 0 := fun s hs => cancel (by rw [r5 s hs, h6 s hs])
    have h4 : ∀ s ≤ t, X (4 * s + 4) = 0 := fun s hs =>
      cancel (by rw [r4 s hs, h3 s hs, h5 s hs]; ring)
    have h2 : X 2 = 0 := cancel (by rw [r2]; exact h3 0 (Nat.zero_le _))
    have h60 : X 6 = 0 := h6 0 (Nat.zero_le _)
    refine ⟨?_, h2, h7, fun s hs => ⟨h3 s hs, h4 s hs, h5 s hs, h6 s hs⟩⟩
    rw [h60, h2] at r6
    linear_combination (5 / 14) * r6

/-- an eigenvector as a function on all natural numbers, counted from 1 -/
noncomputable def ext {n : ℕ} (x : Fin n → ℂ) (k : ℕ) : ℂ :=
  if h : 1 ≤ k ∧ k ≤ n then x ⟨k - 1, by omega⟩ else 0

lemma ext_succ {n : ℕ} (x : Fin n → ℂ) (j : Fin n) : ext x (j + 1) = x j := by
  have : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n := ⟨by omega, j.2⟩
  simp only [ext, this, and_self, dif_pos, Nat.add_sub_cancel]

lemma ext_out {n : ℕ} (x : Fin n → ℂ) {k : ℕ} (h : n < k) : ext x k = 0 := by
  rw [ext, dif_neg (by omega)]

lemma pat_stable (t : ℕ) : Stable (toMatrix (pat t) weight (4 * t + 6)) := by
  refine stable_of _ fun l hre him x hx => ?_
  have row := row_eq (pat_within t) hx (ext_succ x)
  have one : ∀ i j, 1 ≤ i → i ≤ 4 * t + 6 → (∀ k, (i, k) ∈ pat t ↔ k ∈ ({j} : Finset ℕ)) →
      weight i j = 1 → l * ext x i = ext x j := by
    intro i j h1 h2 h3 h4
    rw [row i h1 h2 _ h3, Finset.sum_singleton, h4]; simp
  have hz := equations_zero (X := ext x) (t := t) hre him ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (Or.inl (ext_out x (by omega)))
  · obtain ⟨h1, h2, -, h⟩ := hz
    funext j
    rw [← ext_succ x j]
    have hj := j.2
    obtain ⟨k, hk⟩ : ∃ k, k = (j : ℕ) + 1 := ⟨_, rfl⟩
    rw [← hk]
    by_cases k1 : k = 1
    · rw [k1]; exact h1
    by_cases k2 : k = 2
    · rw [k2]; exact h2
    obtain ⟨a, b, c, d⟩ := h ((k - 3) / 4) (by omega)
    obtain e | e | e | e : k = 4 * ((k - 3) / 4) + 3 ∨ k = 4 * ((k - 3) / 4) + 4 ∨
        k = 4 * ((k - 3) / 4) + 5 ∨ k = 4 * ((k - 3) / 4) + 6 := by omega
    all_goals rw [e]; assumption
  · rw [row 1 le_rfl (by omega) {1, 6} (by intro k; rw [mem_pat, Row]; simp <;> omega),
      Finset.sum_pair (by norm_num)]
    simp [weight]
  · exact one 2 3 (by omega) (by omega) (by intro k; rw [mem_pat, Row]; simp <;> omega) (by simp [weight])
  · rw [row 6 (by omega) (by omega) {1, 2} (by intro k; rw [mem_pat, Row]; simp <;> omega),
      Finset.sum_pair (by norm_num)]
    simp [weight]; ring
  · intro s hs
    by_cases h : s < t
    · rw [row (4 * s + 3) (by omega) (by omega) {4 * s + 4, 4 * s + 7}
        (by intro k; rw [mem_pat, Row]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      have w1 : weight (4 * s + 3) (4 * s + 4) = 1 := by
        rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have w2 : weight (4 * s + 3) (4 * s + 7) = 1 := by
        rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [w1, w2]; simp
    · rw [ext_out x (k := 4 * s + 7) (by omega), add_zero]
      exact one _ _ (by omega) (by omega)
        (by intro k; rw [mem_pat, Row]; simp only [Finset.mem_singleton]; omega)
        (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  · intro s hs
    rw [row (4 * s + 4) (by omega) (by omega) {4 * s + 3, 4 * s + 5}
      (by intro k; rw [mem_pat, Row]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    have w1 : weight (4 * s + 4) (4 * s + 3) = -(28 / 5) := by
      rw [weight, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have w2 : weight (4 * s + 4) (4 * s + 5) = 1 := by
      rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [w1, w2]; push_cast; ring
  · intro s hs
    exact one _ _ (by omega) (by omega)
      (by intro k; rw [mem_pat, Row]; simp only [Finset.mem_singleton]; omega)
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  · intro s hs
    exact one _ _ (by omega) (by omega)
      (by intro k; rw [mem_pat, Row]; simp only [Finset.mem_singleton]; omega)
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])

/-- the columns of row `i` in `M_(4t+8)`, written out directly -/
def Row' (t i j : ℕ) : Prop :=
  (i = 1 ∧ (j = 1 ∨ j = 6)) ∨ (i = 2 ∧ j = 3) ∨ (i = 6 ∧ (j = 1 ∨ j = 2)) ∨
    (3 ≤ i ∧ i % 4 = 3 ∧ i ≤ 4 * t + 8 ∧ (j = i + 1 ∨ (j = i + 4 ∧ j ≤ 4 * t + 8))) ∨
    (4 ≤ i ∧ i % 4 = 0 ∧ i ≤ 4 * t + 6 ∧ (j + 1 = i ∨ j = i + 1)) ∨
    (5 ≤ i ∧ i % 4 = 1 ∧ i ≤ 4 * t + 6 ∧ j = i + 1) ∨
    (10 ≤ i ∧ i % 4 = 2 ∧ i ≤ 4 * t + 6 ∧ j + 6 = i) ∨ (i = 4 * t + 8 ∧ j = 4 * t + 4)

lemma mem_short (t i j : ℕ) : (i, j) ∈ pat t ∪ two t ↔ Row' t i j := by
  rw [Finset.mem_union, mem_pat]
  simp only [two, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (h | h)
    · rcases h with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · rcases h with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · by_cases hi : i ≤ 4 * t + 6 ∧ ¬ (i = 4 * t + 3 ∧ j = 4 * t + 7)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (by omega)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inr (Or.inr (Or.inr h))

lemma short_stable (t : ℕ) : Stable (toMatrix (pat t ∪ two t) weight (4 * t + 8)) := by
  refine stable_of _ fun l hre him x hx => ?_
  have row := row_eq (short_within t) hx (ext_succ x)
  have one : ∀ i j, 1 ≤ i → i ≤ 4 * t + 8 → (∀ k, (i, k) ∈ pat t ∪ two t ↔ k ∈ ({j} : Finset ℕ)) →
      weight i j = 1 → l * ext x i = ext x j := by
    intro i j h1 h2 h3 h4
    rw [row i h1 h2 _ h3, Finset.sum_singleton, h4]; simp
  have r7 : l * ext x (4 * t + 7) = ext x (4 * t + 8) :=
    one _ _ (by omega) (by omega)
      (by intro k; rw [mem_short, Row']; simp only [Finset.mem_singleton]; omega)
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  have hz := equations_zero (X := ext x) (t := t) hre him ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (Or.inr ⟨?_, ?_⟩)
  · obtain ⟨h1, h2, h7, h⟩ := hz
    have h8 : ext x (4 * t + 8) = 0 := by
      rw [← r7, h7, mul_zero]
    funext j
    rw [← ext_succ x j]
    have hj := j.2
    obtain ⟨k, hk⟩ : ∃ k, k = (j : ℕ) + 1 := ⟨_, rfl⟩
    rw [← hk]
    by_cases k1 : k = 1
    · rw [k1]; exact h1
    by_cases k2 : k = 2
    · rw [k2]; exact h2
    by_cases k7 : k = 4 * t + 7
    · rw [k7]; exact h7
    by_cases k8 : k = 4 * t + 8
    · rw [k8]; exact h8
    obtain ⟨a, b, c, d⟩ := h ((k - 3) / 4) (by omega)
    obtain e | e | e | e : k = 4 * ((k - 3) / 4) + 3 ∨ k = 4 * ((k - 3) / 4) + 4 ∨
        k = 4 * ((k - 3) / 4) + 5 ∨ k = 4 * ((k - 3) / 4) + 6 := by omega
    all_goals rw [e]; assumption
  · rw [row 1 le_rfl (by omega) {1, 6} (by intro k; rw [mem_short, Row']; simp <;> omega),
      Finset.sum_pair (by norm_num)]
    simp [weight]
  · exact one 2 3 (by omega) (by omega) (by intro k; rw [mem_short, Row']; simp <;> omega) (by simp [weight])
  · rw [row 6 (by omega) (by omega) {1, 2} (by intro k; rw [mem_short, Row']; simp <;> omega),
      Finset.sum_pair (by norm_num)]
    simp [weight]; ring
  · intro s hs
    rw [row (4 * s + 3) (by omega) (by omega) {4 * s + 4, 4 * s + 7}
      (by intro k; rw [mem_short, Row']; simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    have w1 : weight (4 * s + 3) (4 * s + 4) = 1 := by
      rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have w2 : weight (4 * s + 3) (4 * s + 7) = 1 := by
      rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [w1, w2]; simp
  · intro s hs
    rw [row (4 * s + 4) (by omega) (by omega) {4 * s + 3, 4 * s + 5}
      (by intro k; rw [mem_short, Row']; simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    have w1 : weight (4 * s + 4) (4 * s + 3) = -(28 / 5) := by
      rw [weight, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have w2 : weight (4 * s + 4) (4 * s + 5) = 1 := by
      rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [w1, w2]; push_cast; ring
  · intro s hs
    exact one _ _ (by omega) (by omega)
      (by intro k; rw [mem_short, Row']; simp only [Finset.mem_singleton]; omega)
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  · intro s hs
    exact one _ _ (by omega) (by omega)
      (by intro k; rw [mem_short, Row']; simp only [Finset.mem_singleton]; omega)
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  · exact r7
  · exact one (4 * t + 8) (4 * t + 4) (by omega) (by omega)
      (by
        intro k
        rw [mem_short, Row', Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h | h | h | h) <;> omega
        · intro h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))))))
      (by rw [weight, if_neg (by omega), if_neg (by omega), if_neg (by omega)])

/-- Cavers' matrices are stable for every even `n ≥ 6` -/
theorem even_stable {n : ℕ} (hn : 6 ≤ n) (h2 : n % 2 = 0) :
    Stable (toMatrix (evenPattern n) weight n) := by
  by_cases h : n % 4 = 2
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 6 := ⟨(n - 6) / 4, by omega⟩
    have e : evenPattern (4 * t + 6) = pat t := by
      rw [evenPattern, if_pos h]; congr 1; omega
    rw [e]; exact pat_stable t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 8 := ⟨(n - 8) / 4, by omega⟩
    have e : evenPattern (4 * t + 8) = pat t ∪ two t := by
      have : (4 * t + 8 - 8) / 4 = t := by omega
      rw [evenPattern, if_neg h, this]
    rw [e]; exact short_stable t

end Cavers
