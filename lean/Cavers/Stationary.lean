import Cavers.Grow
import Cavers.Seeds
import Cavers.Small

/-! # Theorem 2: matrices with a stationary instability -/
open Finset

namespace Cavers

/-- the smallest number of nonzero entries of a stable irreducible `n × n` matrix with a stationary
diffusion-driven instability -/
noncomputable def T (n : ℕ) : ℕ :=
  sInf {k | ∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ StatInst A ∧ nnz A = k}

open Classical in
lemma nnz_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    nnz A = ∑ i, ∑ j, if A i j ≠ 0 then 1 else 0 := by
  rw [nnz, Finset.card_filter, Fintype.sum_prod_type]

/-! ### One more entry -/

/-- in a connected matrix every row has an entry off the diagonal -/
lemma exists_off_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Irred A) (hn : 2 ≤ n)
    (i : Fin n) : ∃ j, j ≠ i ∧ A i j ≠ 0 := by
  by_contra h
  push_neg at h
  have key : ∀ j, Relation.ReflTransGen (fun a b => A a b ≠ 0) i j → j = i := by
    intro j hj
    induction hj with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      by_contra h'
      exact hbc (h _ h')
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  exact hj (key j (hA i j))

lemma exists_zero_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Irred A) (hn : 2 ≤ n)
    (h : nnz A < 2 * n) : ∃ i, A i i = 0 := by
  classical
  by_contra h0
  push_neg at h0
  have h2 : ∀ i ∈ (univ : Finset (Fin n)), 2 ≤ ∑ j, if A i j ≠ 0 then 1 else 0 := by
    intro i _
    obtain ⟨j, hj, hij⟩ := exists_off_diag hA hn i
    rw [← Finset.card_filter, ← Finset.card_pair hj]
    refine Finset.card_le_card fun k hk => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa using hij
    · simpa using h0 k
  have h3 := Finset.sum_le_sum h2
  rw [← nnz_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  omega

/-- one extra entry on a zero diagonal place gives a stationary instability -/
lemma add_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Irred A) (hs : Stable A) {i0 : Fin n}
    (h0 : A i0 i0 = 0) : ∃ B : Matrix (Fin n) (Fin n) ℝ,
      Irred B ∧ Stable B ∧ StatInst B ∧ nnz B = nnz A + 1 := by
  classical
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Matrix.of fun i j =>
    if i = i0 ∧ j = i0 then t else A i j
  have hB0 : B 0 = A := by
    ext i j
    simp only [B, Matrix.of_apply]
    split_ifs with h
    · rw [h.1, h.2, h0]
    · rfl
  have hBc : Continuous B := by
    refine continuous_matrix fun i j => ?_
    simp only [B, Matrix.of_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  have h1 : ∀ᶠ t in nhds (0 : ℝ), Stab (B t) :=
    (isOpen_stab.preimage hBc).mem_nhds (by
      change Stab (B 0); rw [hB0]; exact (stab_iff A).2 hs)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have ht : 0 < η / 2 := by positivity
  have hst : Stab (B (η / 2)) := by
    apply h2
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith
  refine ⟨B (η / 2), ?_, (stab_iff _).1 hst, statInst_of_negMinor ⟨1, fun _ => i0, ?_, ?_⟩, ?_⟩
  · intro v w
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (hA v w)
    simp only [B, Matrix.of_apply]
    split_ifs
    · exact ht.ne'
    · exact hab
  · intro a b _; exact Subsingleton.elim a b
  · rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, Matrix.neg_apply, B, Matrix.of_apply, and_self, if_true]
    linarith
  · rw [nnz, nnz]
    have : (univ.filter fun p : Fin n × Fin n => B (η / 2) p.1 p.2 ≠ 0)
        = insert (i0, i0) (univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0) := by
      ext ⟨i, j⟩
      rw [mem_filter, mem_insert, mem_filter]
      simp only [B, Matrix.of_apply, mem_univ, true_and, Prod.mk.injEq]
      by_cases h : i = i0 ∧ j = i0
      · simp [h, ht.ne']
      · simp [h]
    rw [this, Finset.card_insert_of_notMem]
    simp [h0]

/-! ### Odd sizes -/

/-- everything the induction needs -/
def Chain (n : ℕ) : Prop := ∃ (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (s w : ℝ),
  (s = 1 ∨ s = -1) ∧ 0 < w ∧ Good A p q s w ∧ Irred A ∧ NegMinor A ∧ 2 * nnz A = 3 * n + 1

lemma Good.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℝ} {p q : ι} {s w : ℝ} (h : Good A p q s w) :
    Good (A.submatrix e.symm e.symm) (e p) (e q) s w := by
  have inp : ∀ l u (x : κ → ℂ), Inp (A.submatrix e.symm e.symm) (e q) l u x →
      Inp A q l u (x ∘ e) := by
    intro l u x hx i
    have := hx (e i)
    rw [← e.sum_comp] at this
    simpa using this
  obtain ⟨hA, g, h1, h2, h3, h4⟩ := h
  refine ⟨fun l hl x hx => ?_, g, h1, h2, fun ω hω u x hx => ?_, h4⟩
  · have := hA l hl _ (inp_eqn (inp l 0 x (eqn_inp (e q) hx)))
    funext i
    have := congrFun this (e.symm i)
    simpa using this
  · exact h3 ω hω u _ (inp _ u x hx)

lemma chain_step {n : ℕ} (h : Chain n) : Chain (n + 4) := by
  classical
  obtain ⟨A, p, q, s, w, hs, hw, hg, hirr, hmin, hcard⟩ := h
  obtain ⟨ε, hε, hg'⟩ := step_good hs hw hg
  have hk : ε * s ≠ 0 := by
    refine mul_ne_zero hε.ne' ?_
    rcases hs with h | h <;> rw [h] <;> norm_num
  set B := step A p q (w ^ 2) 0 (ε * s) with hB
  have p1 : ∀ i j, B (.inl i) (.inl j) = A i j := fun i j => rfl
  have p2 : ∀ i j, B (.inl i) (.inr j) = if i = q ∧ j = 0 then 1 else 0 := fun i j => rfl
  have p3 : ∀ i j, B (.inr i) (.inl j) = if i = 3 ∧ j = p then ε * s else 0 := fun i j => rfl
  have p4 : ∀ i j, B (.inr i) (.inr j) = loop (w ^ 2) 0 i j := fun i j => rfl
  clear_value B
  let e : Fin n ⊕ Fin 4 ≃ Fin (n + 4) := finSumFinEquiv
  refine ⟨B.submatrix e.symm e.symm, e (.inr 1), e (.inr 0), 1, w, .inl rfl, hw, hg'.reindex e,
    ?_, ?_, ?_⟩
  · -- connected
    have hw2 : w ^ 2 ≠ 0 := by positivity
    let R := Relation.ReflTransGen fun a b : Fin n ⊕ Fin 4 => B a b ≠ 0
    have old : ∀ i j : Fin n, R (.inl i) (.inl j) := fun i j =>
      Relation.ReflTransGen.lift Sum.inl (fun a b hab => by change B _ _ ≠ 0; rwa [p1]) _ _ (hirr i j)
    have eq0 : R (.inl q) (.inr 0) := .single (by simp [p2])
    have e01 : R (.inr 0) (.inr 1) := .single (by simp [p4, loop])
    have e12 : R (.inr 1) (.inr 2) := .single (by simp [p4, loop])
    have e23 : R (.inr 2) (.inr 3) := .single (by simp [p4, loop])
    have e3p : R (.inr 3) (.inl p) := .single (by rw [p3, if_pos ⟨rfl, rfl⟩]; exact hk)
    have b3 := e3p.trans (old p q)
    have b2 := e23.trans b3
    have b1 := e12.trans b2
    have b0 := e01.trans b1
    have c1 := eq0.trans e01
    have c2 := c1.trans e12
    have c3 := c2.trans e23
    have key : ∀ i, R i (.inl q) ∧ R (.inl q) i := by
      rintro (i | i)
      · exact ⟨old i q, old q i⟩
      · fin_cases i
        · exact ⟨b0, eq0⟩
        · exact ⟨b1, c1⟩
        · exact ⟨b2, c2⟩
        · exact ⟨b3, c3⟩
    intro v v'
    have := Relation.ReflTransGen.lift (p := fun a b => B.submatrix e.symm e.symm a b ≠ 0) e
      (fun a b hab => by
        change B (e.symm (e a)) (e.symm (e b)) ≠ 0
        rwa [e.symm_apply_apply, e.symm_apply_apply])
      _ _ ((key (e.symm v)).1.trans (key (e.symm v')).2)
    change Relation.ReflTransGen _ (e (e.symm v)) (e (e.symm v')) at this
    rwa [e.apply_symm_apply, e.apply_symm_apply] at this
  · exact hmin.embed (fun i => e (.inl i)) (e.injective.comp Sum.inl_injective)
      (fun i j => by simp [p1])
  · have hw2 : w ^ 2 ≠ 0 := by positivity
    have h1 : nnz (B.submatrix e.symm e.symm) = nnz A + 6 := by
      rw [nnz_eq_sum, nnz_eq_sum, ← e.sum_comp]
      have : ∀ i, (∑ j, if B.submatrix e.symm e.symm (e i) j ≠ 0 then 1 else 0)
          = ∑ j, if B i j ≠ 0 then 1 else 0 := by
        intro i
        rw [← e.sum_comp]
        simp
      simp only [this]
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Fin.sum_univ_four]
      simp only [p1, p2, p3, p4]
      have hw' : w ≠ 0 := hw.ne'
      have hs' : s ≠ 0 := right_ne_zero_of_mul hk
      simp [loop, hw', hs', hε.ne']
    omega

lemma chain_odd (t : ℕ) : Chain (4 * t + 5) ∧ Chain (4 * t + 7) := by
  induction t with
  | zero =>
    constructor
    · refine ⟨A5, 1, 0, 1, 1, .inl rfl, one_pos, A5_good, ?_, A5_minor, ?_⟩
      · let R := Relation.ReflTransGen fun a b : Fin 5 => A5 a b ≠ 0
        have a : R 0 1 := .single (by simp [A5])
        have b : R 1 2 := .single (by simp [A5])
        have c : R 1 4 := .single (by simp [A5])
        have d : R 2 3 := .single (by simp [A5])
        have e : R 3 2 := .single (by norm_num [A5])
        have f : R 2 4 := .single (by norm_num [A5])
        have g : R 4 0 := .single (by simp [A5])
        have key : ∀ i, R i 0 ∧ R 0 i := by
          intro i
          fin_cases i
          · exact ⟨.refl, .refl⟩
          · exact ⟨c.trans g, a⟩
          · exact ⟨f.trans g, a.trans b⟩
          · exact ⟨e.trans (f.trans g), (a.trans b).trans d⟩
          · exact ⟨g, a.trans c⟩
        exact fun v v' => (key v).1.trans (key v').2
      · rw [nnz_eq_sum]
        simp [Fin.sum_univ_succ, Fin.succ_ne_zero, A5]
    · refine ⟨A7, 3, 6, -1, Real.sqrt 3, .inr rfl, by positivity, A7_good, ?_, A7_minor, ?_⟩
      · let R := Relation.ReflTransGen fun a b : Fin 7 => A7 a b ≠ 0
        have a : R 0 2 := .single (by simp [A7])
        have b : R 0 5 := .single (by simp [A7])
        have c : R 1 4 := .single (by simp [A7])
        have c' : R 1 5 := .single (by simp [A7])
        have d : R 2 6 := .single (by simp [A7])
        have e : R 3 0 := .single (by simp [A7])
        have f : R 4 1 := .single (by simp [A7])
        have g : R 5 2 := .single (by simp [A7])
        have g' : R 5 4 := .single (by simp [A7])
        have k : R 6 3 := .single (by simp [A7])
        have h6 := k.trans e
        have h2 := d.trans h6
        have h5 := g.trans h2
        have key : ∀ i, R i 0 ∧ R 0 i := by
          intro i
          fin_cases i
          · exact ⟨.refl, .refl⟩
          · exact ⟨c'.trans h5, (b.trans g').trans f⟩
          · exact ⟨h2, a⟩
          · exact ⟨e, (a.trans d).trans k⟩
          · exact ⟨(f.trans c').trans h5, b.trans g'⟩
          · exact ⟨h5, b⟩
          · exact ⟨h6, a.trans d⟩
        exact fun v v' => (key v).1.trans (key v').2
      · rw [nnz_eq_sum]
        simp [Fin.sum_univ_succ, Fin.succ_ne_zero, A7]
  | succ t ih => exact ⟨chain_step ih.1, chain_step ih.2⟩

/-- for odd `n ≥ 5` there is such a matrix with `⌈3n/2⌉` entries -/
theorem exists_odd {n : ℕ} (hn : 5 ≤ n) (h : n % 2 = 1) : ∃ A : Matrix (Fin n) (Fin n) ℝ,
    Irred A ∧ Stable A ∧ StatInst A ∧ nnz A = (3 * n + 1) / 2 := by
  have : Chain n := by
    obtain h' | h' : n % 4 = 1 ∨ n % 4 = 3 := by omega
    · have := (chain_odd ((n - 5) / 4)).1
      rwa [show 4 * ((n - 5) / 4) + 5 = n by omega] at this
    · have := (chain_odd ((n - 7) / 4)).2
      rwa [show 4 * ((n - 7) / 4) + 7 = n by omega] at this
  obtain ⟨A, p, q, s, w, -, -, hg, hirr, hmin, hcard⟩ := this
  exact ⟨A, hirr, (stab_iff A).1 hg.stab, statInst_of_negMinor hmin, by omega⟩

/-- a matrix with the smallest number `m n` of entries and one entry more -/
theorem exists_one_more {n : ℕ} (hn : 2 ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℝ,
    Irred A ∧ Stable A ∧ StatInst A ∧ nnz A = m n + 1 := by
  have hm : m n ∈ {k | ∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ nnz A = k} :=
    Nat.sInf_mem ⟨_, exists_matrix hn⟩
  have hle : m n ≤ (3 * n + 1) / 2 := Nat.sInf_le (exists_matrix hn)
  obtain ⟨A, hA, hs, hk⟩ := hm
  obtain ⟨i, hi⟩ := exists_zero_diag hA hn (by omega)
  rw [← hk]
  exact add_entry hA hs hi

end Cavers
