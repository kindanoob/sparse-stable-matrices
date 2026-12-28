import Cavers.Basic

/-! # Cavers' patterns

The positions are copied from Section 4.1 of M. Cavers, Linear Algebra Appl. 613 (2021) 87-114. -/
namespace Cavers

/-- the positions of `M_6` -/
def six : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 6), (2, 3), (3, 4), (4, 3), (4, 5), (5, 6), (6, 1), (6, 2)}

/-- the six new positions for the rows `4t+7, ..., 4t+10` -/
def four (t : ℕ) : Finset (ℕ × ℕ) :=
  {(4 * t + 3, 4 * t + 7), (4 * t + 7, 4 * t + 8), (4 * t + 8, 4 * t + 7),
    (4 * t + 8, 4 * t + 9), (4 * t + 9, 4 * t + 10), (4 * t + 10, 4 * t + 4)}

/-- the three new positions for the rows `4t+7, 4t+8` -/
def two (t : ℕ) : Finset (ℕ × ℕ) :=
  {(4 * t + 3, 4 * t + 7), (4 * t + 7, 4 * t + 8), (4 * t + 8, 4 * t + 4)}

/-- the pattern `M_(4t+6)` -/
def pat : ℕ → Finset (ℕ × ℕ)
  | 0 => six
  | t + 1 => pat t ∪ four t

/-- Cavers' pattern `M_n` for even `n ≥ 6` -/
def evenPattern (n : ℕ) : Finset (ℕ × ℕ) :=
  if n % 4 = 2 then pat ((n - 6) / 4) else pat ((n - 8) / 4) ∪ two ((n - 8) / 4)

/-- Cavers' pattern `M_n` for `n ≥ 6` -/
def pattern (n : ℕ) : Finset (ℕ × ℕ) :=
  if n % 2 = 0 then evenPattern n else evenPattern (n - 1) ∪ {(2, n), (n, 3)}

/-- the columns of row `i` in `M_(4t+6)`, written out directly -/
def Row (t i j : ℕ) : Prop :=
  (i = 1 ∧ (j = 1 ∨ j = 6)) ∨ (i = 2 ∧ j = 3) ∨ (i = 6 ∧ (j = 1 ∨ j = 2)) ∨
    (3 ≤ i ∧ i % 4 = 3 ∧ i ≤ 4 * t + 6 ∧ (j = i + 1 ∨ (j = i + 4 ∧ j ≤ 4 * t + 6))) ∨
    (4 ≤ i ∧ i % 4 = 0 ∧ i ≤ 4 * t + 6 ∧ (j + 1 = i ∨ j = i + 1)) ∨
    (5 ≤ i ∧ i % 4 = 1 ∧ i ≤ 4 * t + 6 ∧ j = i + 1) ∨
    (10 ≤ i ∧ i % 4 = 2 ∧ i ≤ 4 * t + 6 ∧ j + 6 = i)

lemma mem_pat_zero (i j : ℕ) : (i, j) ∈ pat 0 ↔ Row 0 i j := by
  constructor
  · intro h
    simp only [pat, six, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Row]
  · intro h
    have hij : i ≤ 6 ∧ j ≤ 6 := by
      rcases h with h | h | h | h | h | h | h <;> omega
    obtain ⟨hi, hj⟩ := hij
    revert h
    interval_cases i <;> interval_cases j <;> simp [Row, pat, six]

lemma mem_pat (t i j : ℕ) : (i, j) ∈ pat t ↔ Row t i j := by
  induction t with
  | zero => exact mem_pat_zero i j
  | succ t ih =>
    rw [pat, Finset.mem_union, ih]
    simp only [four, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    clear ih
    constructor
    · rintro (h | h)
      · rcases h with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      · rcases h with h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · intro h
      by_cases hi : i ≤ 4 * t + 6 ∧ ¬ (i = 4 * t + 3 ∧ j = 4 * t + 7)
      · refine Or.inl ?_
        rcases h with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      · refine Or.inr ?_
        rcases h with h | h | h | h | h | h | h <;> omega

lemma pat_within (t : ℕ) : Within (pat t) (4 * t + 6) := by
  intro i j h
  rw [mem_pat] at h
  rcases h with h | h | h | h | h | h | h <;> omega

lemma pat_card (t : ℕ) : (pat t).card = 6 * t + 9 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pat, Finset.card_union_of_disjoint, ih]
    · have : (four t).card = 6 := by
        rw [four]
        repeat rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
        rfl
      omega
    · rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      have := pat_within t i j h1
      simp only [four, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
      omega

/-- connected by a path of positions -/
abbrev Reach (S : Finset (ℕ × ℕ)) := Relation.ReflTransGen (fun a b => (a, b) ∈ S)

lemma Reach.mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) {a b : ℕ} (hr : Reach S a b) : Reach T a b :=
  Relation.ReflTransGen.mono (fun _ _ h' => h h') _ _ hr

/-- every index reaches 4, and 4 reaches every index -/
lemma pat_reach (t : ℕ) : ∀ a, 1 ≤ a → a ≤ 4 * t + 6 → Reach (pat t) a 4 ∧ Reach (pat t) 4 a := by
  induction t with
  | zero =>
    have e : ∀ a b, (a, b) ∈ six → Reach (pat 0) a b := fun a b h => .single h
    have h16 := e 1 6 (by decide)
    have h23 := e 2 3 (by decide)
    have h34 := e 3 4 (by decide)
    have h43 := e 4 3 (by decide)
    have h45 := e 4 5 (by decide)
    have h56 := e 5 6 (by decide)
    have h61 := e 6 1 (by decide)
    have h62 := e 6 2 (by decide)
    have h64 := (h62.trans h23).trans h34
    have h46 := h45.trans h56
    intro a h1 h2
    have h2' : a ≤ 6 := by omega
    interval_cases a
    · exact ⟨h16.trans h64, h46.trans h61⟩
    · exact ⟨h23.trans h34, h46.trans h62⟩
    · exact ⟨h34, h43⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨h56.trans h64, h45⟩
    · exact ⟨h64, h46⟩
  | succ t ih =>
    have hsub : pat t ⊆ pat (t + 1) := Finset.subset_union_left
    have e : ∀ a b, (a, b) ∈ four t → Reach (pat (t + 1)) a b :=
      fun a b h => .single (Finset.mem_union_right _ h)
    have e1 := e (4 * t + 3) (4 * t + 7) (by simp [four])
    have e2 := e (4 * t + 7) (4 * t + 8) (by simp [four])
    have e3 := e (4 * t + 8) (4 * t + 9) (by simp [four])
    have e4 := e (4 * t + 9) (4 * t + 10) (by simp [four])
    have e5 := e (4 * t + 10) (4 * t + 4) (by simp [four])
    have a3 := (ih (4 * t + 3) (by omega) (by omega)).2.mono hsub
    have a4 := (ih (4 * t + 4) (by omega) (by omega)).1.mono hsub
    have b10 := e5.trans a4
    have b9 := e4.trans b10
    have b8 := e3.trans b9
    have b7 := e2.trans b8
    have c7 := a3.trans e1
    have c8 := c7.trans e2
    have c9 := c8.trans e3
    have c10 := c9.trans e4
    intro a h1 h2
    by_cases h : a ≤ 4 * t + 6
    · exact ⟨(ih a h1 h).1.mono hsub, (ih a h1 h).2.mono hsub⟩
    · obtain h | h | h | h : a = 4 * t + 7 ∨ a = 4 * t + 8 ∨ a = 4 * t + 9 ∨ a = 4 * t + 10 := by omega
      all_goals subst h
      · exact ⟨b7, c7⟩
      · exact ⟨b8, c8⟩
      · exact ⟨b9, c9⟩
      · exact ⟨b10, c10⟩

lemma short_within (t : ℕ) : Within (pat t ∪ two t) (4 * t + 8) := by
  intro i j h
  rw [Finset.mem_union] at h
  rcases h with h | h
  · have := pat_within t i j h
    omega
  · simp only [two, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega

lemma short_card (t : ℕ) : (pat t ∪ two t).card = 6 * t + 12 := by
  rw [Finset.card_union_of_disjoint, pat_card]
  · have : (two t).card = 3 := by
      rw [two]
      repeat rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rfl
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    have := pat_within t i j h1
    simp only [two, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
    omega

lemma short_reach (t : ℕ) : ∀ a, 1 ≤ a → a ≤ 4 * t + 8 →
    Reach (pat t ∪ two t) a 4 ∧ Reach (pat t ∪ two t) 4 a := by
  have hsub : pat t ⊆ pat t ∪ two t := Finset.subset_union_left
  have e : ∀ a b, (a, b) ∈ two t → Reach (pat t ∪ two t) a b :=
    fun a b h => .single (Finset.mem_union_right _ h)
  have e1 := e (4 * t + 3) (4 * t + 7) (by simp [two])
  have e2 := e (4 * t + 7) (4 * t + 8) (by simp [two])
  have e5 := e (4 * t + 8) (4 * t + 4) (by simp [two])
  have a3 := (pat_reach t (4 * t + 3) (by omega) (by omega)).2.mono hsub
  have a4 := (pat_reach t (4 * t + 4) (by omega) (by omega)).1.mono hsub
  have b8 := e5.trans a4
  have b7 := e2.trans b8
  have c7 := a3.trans e1
  have c8 := c7.trans e2
  intro a h1 h2
  by_cases h : a ≤ 4 * t + 6
  · exact ⟨(pat_reach t a h1 h).1.mono hsub, (pat_reach t a h1 h).2.mono hsub⟩
  · obtain h | h : a = 4 * t + 7 ∨ a = 4 * t + 8 := by omega
    all_goals subst h
    · exact ⟨b7, c7⟩
    · exact ⟨b8, c8⟩

/-- all facts about the even patterns -/
lemma even_facts {n : ℕ} (hn : 6 ≤ n) (h2 : n % 2 = 0) :
    Within (evenPattern n) n ∧ 2 * (evenPattern n).card = 3 * n ∧
    ∀ a, 1 ≤ a → a ≤ n → Reach (evenPattern n) a 4 ∧ Reach (evenPattern n) 4 a := by
  by_cases h : n % 4 = 2
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 6 := ⟨(n - 6) / 4, by omega⟩
    have e : evenPattern (4 * t + 6) = pat t := by
      rw [evenPattern, if_pos h]; congr 1; omega
    rw [e]
    exact ⟨pat_within t, by rw [pat_card]; ring, pat_reach t⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 8 := ⟨(n - 8) / 4, by omega⟩
    have e : evenPattern (4 * t + 8) = pat t ∪ two t := by
      have : (4 * t + 8 - 8) / 4 = t := by omega
      rw [evenPattern, if_neg h, this]
    rw [e]
    exact ⟨short_within t, by rw [short_card]; ring, short_reach t⟩

/-- the pattern `M_n` has `⌈3n/2⌉` positions, all within `1..n`, and is strongly connected -/
lemma pattern_facts {n : ℕ} (hn : 6 ≤ n) :
    Within (pattern n) n ∧ (pattern n).card = (3 * n + 1) / 2 ∧
    ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach (pattern n) a b := by
  by_cases h : n % 2 = 0
  · obtain ⟨h1, h2, h3⟩ := even_facts hn h
    rw [pattern, if_pos h]
    exact ⟨h1, by omega, fun a b a1 a2 b1 b2 => (h3 a a1 a2).1.trans (h3 b b1 b2).2⟩
  · obtain ⟨h1, h2, h3⟩ := even_facts (n := n - 1) (by omega) (by omega)
    rw [pattern, if_neg h]
    have hsub : evenPattern (n - 1) ⊆ evenPattern (n - 1) ∪ {(2, n), (n, 3)} :=
      Finset.subset_union_left
    have e1 : Reach (evenPattern (n - 1) ∪ {(2, n), (n, 3)}) 2 n := .single (by simp)
    have e2 : Reach (evenPattern (n - 1) ∪ {(2, n), (n, 3)}) n 3 := .single (by simp)
    have key : ∀ a, 1 ≤ a → a ≤ n → Reach (evenPattern (n - 1) ∪ {(2, n), (n, 3)}) a 4 ∧
        Reach (evenPattern (n - 1) ∪ {(2, n), (n, 3)}) 4 a := by
      intro a a1 a2
      by_cases ha : a = n
      · subst ha
        exact ⟨e2.trans ((h3 3 (by omega) (by omega)).1.mono hsub),
          ((h3 2 (by omega) (by omega)).2.mono hsub).trans e1⟩
      · exact ⟨(h3 a a1 (by omega)).1.mono hsub, (h3 a a1 (by omega)).2.mono hsub⟩
    refine ⟨?_, ?_, fun a b a1 a2 b1 b2 => (key a a1 a2).1.trans (key b b1 b2).2⟩
    · intro i j hij
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
      rcases hij with hij | hij
      · have := h1 i j hij
        omega
      · omega
    · rw [Finset.card_union_of_disjoint]
      · have : ({(2, n), (n, 3)} : Finset (ℕ × ℕ)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton, Prod.mk.injEq]; omega)]
          rfl
        omega
      · rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ h4 h5
        have := h1 i j h4
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h5
        omega

end Cavers
