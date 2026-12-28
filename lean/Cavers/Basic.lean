import Cavers.Tac
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Definitions -/
open Matrix Complex Finset

namespace Cavers

/-- `z` is an eigenvalue of the real matrix `A` -/
def HasEig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Prop :=
  (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z

/-- every eigenvalue has negative real part -/
def Stable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ z : ℂ, HasEig A z → z.re < 0

/-- the nonzero entries lead from every index to every other one -/
def Irred {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v w, Relation.ReflTransGen (fun a b => A a b ≠ 0) v w

/-- number of nonzero entries -/
noncomputable def nnz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  by classical exact (univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card

/-- the smallest number of nonzero entries of a stable irreducible `n × n` matrix -/
noncomputable def m (n : ℕ) : ℕ :=
  sInf {k | ∃ A : Matrix (Fin n) (Fin n) ℝ, Irred A ∧ Stable A ∧ nnz A = k}

/-! ### Eigenvectors -/

/-- `x` satisfies the eigenvector equations for `l` -/
def EigEq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℂ) (x : Fin n → ℂ) : Prop :=
  ∀ i, ∑ j, (A i j : ℂ) * x j = l * x i

lemma hasEig_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℂ) :
    HasEig A l ↔ ∃ x, x ≠ 0 ∧ EigEq A l x := by
  classical
  rw [HasEig, Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, eq_comm]
  rfl

/-- to prove stability it is enough to exclude eigenvalues in the closed first quadrant -/
lemma stable_of {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ l : ℂ, 0 ≤ l.re → 0 ≤ l.im → ∀ x, EigEq A l x → x = 0) : Stable A := by
  intro l hl
  by_contra hre
  push_neg at hre
  obtain ⟨x, hx, hE⟩ := (hasEig_iff A l).1 hl
  rcases le_total 0 l.im with hi | hi
  · exact hx (h l hre hi x hE)
  · have hE' : EigEq A ((starRingEnd ℂ) l) fun i => (starRingEnd ℂ) (x i) := by
      intro i
      have := congrArg (starRingEnd ℂ) (hE i)
      simpa [map_sum, map_mul, conj_ofReal] using this
    have := h _ (by simpa using hre) (by simpa using hi) _ hE'
    refine hx (funext fun i => ?_)
    have h1 := congrFun this i
    simpa using h1

lemma stable_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Stable A) {l : ℂ} (hl : 0 ≤ l.re)
    {x : Fin n → ℂ} (hx : EigEq A l x) : x = 0 := by
  by_contra h
  exact absurd (hA l ((hasEig_iff A l).2 ⟨x, h, hx⟩)) (not_lt.2 hl)

/-! ### Matrices given by a finite set of positions -/

/-- the `n × n` matrix with entry `w i j` at the positions `(i, j)` in `S`, counted from 1 -/
noncomputable def toMatrix (S : Finset (ℕ × ℕ)) (w : ℕ → ℕ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if ((i : ℕ) + 1, (j : ℕ) + 1) ∈ S then w (i + 1) (j + 1) else 0

/-- all positions lie in `1..n` -/
def Within (S : Finset (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ i j, (i, j) ∈ S → (1 ≤ i ∧ i ≤ n) ∧ (1 ≤ j ∧ j ≤ n)

lemma toMatrix_ne {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ → ℝ} {n : ℕ} (hw : ∀ i j, w i j ≠ 0)
    (i j : Fin n) : toMatrix S w n i j ≠ 0 ↔ ((i : ℕ) + 1, (j : ℕ) + 1) ∈ S := by
  rw [toMatrix, Matrix.of_apply]
  by_cases h : ((i : ℕ) + 1, (j : ℕ) + 1) ∈ S
  · simp [h, hw]
  · simp [h]

lemma nnz_toMatrix {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ → ℝ} {n : ℕ} (hw : ∀ i j, w i j ≠ 0)
    (hS : Within S n) : nnz (toMatrix S w n) = S.card := by
  classical
  rw [nnz]
  refine Finset.card_bij (fun p _ => ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)) ?_ ?_ ?_
  · intro p hp
    exact (toMatrix_ne hw _ _).1 (Finset.mem_filter.1 hp).2
  · intro p _ q _ h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · rintro ⟨i, j⟩ hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS i j hp
    have e1 : i - 1 + 1 = i := by omega
    have e2 : j - 1 + 1 = j := by omega
    refine ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (toMatrix_ne hw _ _).2 ?_⟩
      simpa only [e1, e2] using hp
    · simp only [e1, e2]

/-- one eigenvector equation, for a row whose positions are the finite set `T` -/
lemma row_eq {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ → ℝ} {n : ℕ} (hS : Within S n) {l : ℂ}
    {x : Fin n → ℂ} (hx : EigEq (toMatrix S w n) l x) {X : ℕ → ℂ}
    (hX : ∀ j : Fin n, X (j + 1) = x j) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) (T : Finset ℕ)
    (hT : ∀ k, (i, k) ∈ S ↔ k ∈ T) : l * X i = ∑ k ∈ T, (w i k : ℂ) * X k := by
  classical
  have e1 : i - 1 + 1 = i := by omega
  have h := hx ⟨i - 1, by omega⟩
  have hXi : X i = x ⟨i - 1, by omega⟩ := by rw [← hX]; simp only [e1]
  rw [hXi, ← h]
  have hterm : ∀ j : Fin n, ((toMatrix S w n ⟨i - 1, by omega⟩ j : ℝ) : ℂ) * x j =
      if (j : ℕ) + 1 ∈ T then (w i (j + 1) : ℂ) * X (j + 1) else 0 := by
    intro j
    rw [toMatrix, Matrix.of_apply, ← hX]
    simp only [e1, hT]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => (j : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro j hj; exact (Finset.mem_filter.1 hj).2
  · intro a _ b _ h; exact Fin.ext (Nat.add_right_cancel h)
  · intro k hk
    obtain ⟨-, h3, h4⟩ := hS i k ((hT k).2 hk)
    have e2 : k - 1 + 1 = k := by omega
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa only [e2] using hk⟩, e2⟩
  · intro j _; rfl

/-- connections between positions carry over to the matrix -/
lemma irred_toMatrix {S : Finset (ℕ × ℕ)} {w : ℕ → ℕ → ℝ} {n : ℕ} (hw : ∀ i j, w i j ≠ 0)
    (hS : Within S n) (hn : 0 < n)
    (h : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Relation.ReflTransGen (fun a b => (a, b) ∈ S) a b) :
    Irred (toMatrix S w n) := by
  let f : ℕ → Fin n := fun k => if hk : k - 1 < n then ⟨k - 1, hk⟩ else ⟨0, hn⟩
  have hf : ∀ v : Fin n, f (v + 1) = v := by
    intro v
    simp only [f, Nat.add_sub_cancel, v.2, dif_pos]
  have hf' : ∀ k, 1 ≤ k → k ≤ n → ((f k : ℕ) + 1) = k := by
    intro k h1 h2
    have : k - 1 < n := by omega
    simp only [f, this, dif_pos]
    omega
  intro v w'
  rw [← hf v, ← hf w']
  refine Relation.ReflTransGen.lift f (fun a b hab => ?_) _ _
    (h (v + 1) (w' + 1) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS a b hab
  change toMatrix S w n (f a) (f b) ≠ 0
  rw [toMatrix_ne hw, hf' a h1 h2, hf' b h3 h4]
  exact hab

end Cavers
