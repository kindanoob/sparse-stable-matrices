import Cavers.Path
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # Stationary instability from a negative principal minor (Lemma 3) -/
open Matrix Filter Topology

namespace Cavers

/-- `A` has a stationary diffusion-driven instability: for some diagonal matrix with entries
`d i ≥ 0` the matrix `A - diag d` has a positive real eigenvalue -/
def StatInst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧ ∃ x : ℝ, 0 < x ∧ HasEig (A - Matrix.diagonal d) x

/-- some principal minor of `-A` is negative; `f` lists its rows -/
def NegMinor {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∃ (k : ℕ) (f : Fin k → ι), Function.Injective f ∧ ((-A).submatrix f f).det < 0

lemma NegMinor.embed {ι κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (h : NegMinor A)
    (e : ι → κ) (he : Function.Injective e) (hB : ∀ i j, B (e i) (e j) = A i j) : NegMinor B := by
  obtain ⟨k, f, hf, hd⟩ := h
  refine ⟨k, e ∘ f, he.comp hf, ?_⟩
  have : (-B).submatrix (e ∘ f) (e ∘ f) = (-A).submatrix f f := by
    ext i j; simp [hB]
  rwa [this]

theorem statInst_of_negMinor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : NegMinor A) :
    StatInst A := by
  classical
  obtain ⟨k, f, hf, hd⟩ := h
  -- rows outside the minor are divided by `1 / t`
  let N : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Matrix.of fun i j =>
    if i ∈ Set.range f then (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) i j
    else t * (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) i j + (1 : Matrix (Fin n) (Fin n) ℝ) i j
  have hNc : Continuous fun t => (N t).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [N, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> fun_prop
  have hN0 : (N 0).det = ((-A).submatrix f f).det := by
    rw [Matrix.twoBlockTriangular_det' (N 0) (fun i => i ∉ Set.range f)]
    · have h1 : ((N 0).toBlock (fun i => i ∉ Set.range f) fun i => i ∉ Set.range f) = 1 := by
        ext i j
        have hi : (i : Fin n) ∉ Set.range f := i.2
        simp only [Matrix.toBlock_apply, N, Matrix.of_apply, if_neg hi,
          zero_mul, zero_add, Matrix.one_apply, Subtype.ext_iff]
      rw [h1, Matrix.det_one, one_mul]
      let e : Fin k ≃ {i // ¬ (i ∉ Set.range f)} :=
        (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun i => not_not.symm)
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1
      ext i j
      have hi : f i ∈ Set.range f := ⟨i, rfl⟩
      change N 0 (f i) (f j) = _
      simp only [N, Matrix.of_apply, if_pos hi]
      simp
    · intro i hi j hj
      have hj' : j ∈ Set.range f := not_not.1 hj
      have hij : i ≠ j := fun h => hi (h ▸ hj')
      simp only [N, Matrix.of_apply, if_neg hi, zero_mul, zero_add, Matrix.one_apply_ne hij]
  -- a small `t > 0` with negative determinant
  obtain ⟨t, ht, htn⟩ : ∃ t : ℝ, 0 < t ∧ (N t).det < 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (N t).det < 0 :=
      (hNc.tendsto 0).eventually (gt_mem_nhds (by rw [hN0]; exact hd))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨η / 2, by positivity, h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  let d : Fin n → ℝ := fun i => if i ∈ Set.range f then 0 else 1 / t
  refine ⟨d, fun i => ?_, ?_⟩
  · simp only [d]; split_ifs <;> positivity
  -- the characteristic polynomial is negative at `t`
  set p := (A - Matrix.diagonal d).charpoly with hp
  have hneg : p.eval t < 0 := by
    have h1 : N t = Matrix.diagonal (fun i => if i ∈ Set.range f then 1 else t) *
        (Matrix.scalar (Fin n) t - (A - Matrix.diagonal d)) := by
      ext i j
      rw [Matrix.diagonal_mul]
      simp only [N, d, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hi : i ∈ Set.range f <;> by_cases hij : i = j
      · simp only [if_pos hi, if_pos hij]; ring
      · simp only [if_pos hi, if_neg hij]; ring
      · simp only [if_neg hi, if_pos hij]; field_simp; ring
      · simp only [if_neg hi, if_neg hij]; ring
    rw [h1, Matrix.det_mul, Matrix.det_diagonal] at htn
    rw [hp, Matrix.eval_charpoly]
    refine (pos_iff_neg_of_mul_neg htn).1 (Finset.prod_pos fun i _ => ?_)
    split_ifs
    · exact one_pos
    · exact ht
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : p = 1 := by rw [hp, Matrix.charpoly, Matrix.det_isEmpty]
      rw [this, Polynomial.eval_one] at hneg
      linarith
    · exact h
  have htop : Tendsto (fun y => p.eval y) atTop atTop := by
    refine Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := p) ?_ ?_
    · rw [hp, Matrix.charpoly_degree_eq_dim]; simpa using hn
    · rw [(Matrix.charpoly_monic _).leadingCoeff]; exact zero_le_one
  obtain ⟨T, hT, hT'⟩ := ((htop.eventually_ge_atTop 0).and (eventually_ge_atTop t)).exists
  have hpc : Continuous fun y => p.eval y := by fun_prop
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hT' hpc.continuousOn ⟨hneg.le, hT⟩
  refine ⟨y, ht.trans_le hy.1, ?_⟩
  rw [HasEig, Matrix.charpoly_map]
  have h0 : p.IsRoot y := hy0
  exact h0.map (f := algebraMap ℝ ℂ)

end Cavers
