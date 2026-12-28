import Cavers.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # One more row and column with two small-cost entries

If row `i0` of a stable `B` has a single entry 1 in column `j0`, a new last index with the entries
`ε` in row `i0` and `1` in column `j0` keeps the matrix stable for some `ε > 0`. -/
open Complex Filter Topology

namespace Cavers

lemma border_stable {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (hB : Stable B)
    (C : ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i0 j0 : Fin N)
    (hrow : ∀ j, B i0 j = if j = j0 then 1 else 0)
    (h1 : ∀ e i j, C e (Fin.castSucc i) (Fin.castSucc j) = B i j)
    (h2 : ∀ e i, C e (Fin.castSucc i) (Fin.last N) = if i = i0 then e else 0)
    (h3 : ∀ e j, C e (Fin.last N) (Fin.castSucc j) = if j = j0 then 1 else 0)
    (h4 : ∀ e, C e (Fin.last N) (Fin.last N) = 0) :
    ∃ e : ℝ, 0 < e ∧ Stable (C e) := by
  by_contra hno
  push_neg at hno
  -- for every `k` an eigenvector of norm 1 for `ε = 1 / (k + 1)`
  have hex : ∀ k : ℕ, ∃ l : ℂ, ∃ x : Fin (N + 1) → ℂ, 0 ≤ l.re ∧ ‖x‖ = 1 ∧
      EigEq (C (1 / ((k : ℝ) + 1))) l x := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have := hno _ hk
    rw [Stable] at this
    push_neg at this
    obtain ⟨l, hl, hre⟩ := this
    obtain ⟨x, hx, hE⟩ := (hasEig_iff _ l).1 hl
    have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hx)
    refine ⟨l, ((‖x‖ : ℂ)⁻¹) • x, hre, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    · intro i
      have := hE i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  choose l x hre hnorm hE using hex
  -- the equations, split into the old block and the new row
  have eOld : ∀ k (i : Fin N), ∑ j, (B i j : ℂ) * x k (Fin.castSucc j)
      + (if i = i0 then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else 0) * x k (Fin.last N)
      = l k * x k (Fin.castSucc i) := by
    intro k i
    have := hE k (Fin.castSucc i)
    rw [Fin.sum_univ_castSucc] at this
    rw [← this, h2]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [h1]
    · split_ifs <;> simp
  have eNew : ∀ k, x k (Fin.castSucc j0) = l k * x k (Fin.last N) := by
    intro k
    have := hE k (Fin.last N)
    rw [Fin.sum_univ_castSucc, h4] at this
    rw [← this]
    simp only [h3]
    simp [apply_ite Complex.ofReal, ite_mul]
  have eRow : ∀ k, x k (Fin.castSucc j0) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * x k (Fin.last N)
      = l k * x k (Fin.castSucc i0) := by
    intro k
    rw [← eOld k i0]
    simp only [hrow]
    simp [apply_ite Complex.ofReal, ite_mul]
  -- the new coordinate is never larger than coordinate `i0`
  have hle : ∀ k, ‖x k (Fin.last N)‖ ≤ ‖x k (Fin.castSucc i0)‖ := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hr := eRow k
    generalize 1 / ((k : ℝ) + 1) = e at hk hr
    have h5 : (l k + e) * x k (Fin.last N) = l k * x k (Fin.castSucc i0) := by
      rw [← hr, eNew k]; ring
    have h6 : ‖l k‖ ≤ ‖l k + e‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
      nlinarith [hre k]
    have h7 : 0 < ‖l k + e‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have := congrArg Complex.re h
      simp at this
      linarith [hre k]
    have h8 : ‖l k + e‖ * ‖x k (Fin.last N)‖ = ‖l k‖ * ‖x k (Fin.castSucc i0)‖ := by
      rw [← norm_mul, h5, norm_mul]
    have h9 : ‖l k + e‖ * ‖x k (Fin.last N)‖ ≤ ‖l k + e‖ * ‖x k (Fin.castSucc i0)‖ := by
      rw [h8]; gcongr
    exact le_of_mul_le_mul_left h9 h7
  -- a bound for the eigenvalues
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ k, ‖l k‖ ≤ K := by
    refine ⟨∑ i, ∑ j, ‖(B i j : ℂ)‖ + 2, fun k => ?_⟩
    have hx1 : ∀ i, ‖x k i‖ ≤ 1 := fun i => (norm_le_pi_norm (x k) i).trans (hnorm k).le
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hS : 0 ≤ ∑ i, ∑ j, ‖(B i j : ℂ)‖ := by positivity
    have hcoord : ∀ i, ‖l k * x k i‖ ≤ ∑ i, ∑ j, ‖(B i j : ℂ)‖ + 2 := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [← eNew k]; linarith [hx1 (Fin.castSucc j0)]
      · rw [← eOld k i]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans ?_
          refine le_trans (Finset.sum_le_sum fun j _ => ?_)
            (Finset.single_le_sum (f := fun i => ∑ j, ‖(B i j : ℂ)‖)
              (fun i _ => by positivity) (Finset.mem_univ i))
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hx1 _)
        · rw [norm_mul]
          have : ‖(if i = i0 then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else 0)‖ ≤ 1 := by
            split_ifs
            · rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]; exact hk1
            · simp
          nlinarith [hx1 (Fin.last N), norm_nonneg (x k (Fin.last N))]
    have : ‖l k • x k‖ ≤ ∑ i, ∑ j, ‖(B i j : ℂ)‖ + 2 :=
      (pi_norm_le_iff_of_nonneg (by linarith)).2 hcoord
    rwa [norm_smul, hnorm k, mul_one] at this
  -- pass to a convergent subsequence
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) K ×ˢ Metric.sphere (0 : Fin (N + 1) → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨⟨l', x'⟩, hmem, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun k => (l k, x k))
    fun k => ⟨by simpa using hK k, by simpa using hnorm k⟩
  have hl' : Tendsto (fun k => l (φ k)) atTop (𝓝 l') := (continuous_fst.tendsto _).comp hlim
  have hx' : Tendsto (fun k => x (φ k)) atTop (𝓝 x') := (continuous_snd.tendsto _).comp hlim
  have hxi : ∀ i, Tendsto (fun k => x (φ k) i) atTop (𝓝 (x' i)) := tendsto_pi_nhds.1 hx'
  have he : Tendsto (fun k => ((1 / (((φ k : ℕ) : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (Complex.continuous_ofReal.tendsto 0).comp (h5.comp hφ.tendsto_atTop)
    rw [Complex.ofReal_zero] at this
    exact this
  have hre' : 0 ≤ l'.re :=
    ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hl') fun k => hre (φ k)
  -- the limit is an eigenvector of `B`, so its old part vanishes
  have hB0 : (fun i : Fin N => x' (Fin.castSucc i)) = 0 := by
    refine stable_eig hB hre' fun i => ?_
    have h5 : Tendsto (fun k => ∑ j, (B i j : ℂ) * x (φ k) (Fin.castSucc j)
        + (if i = i0 then ((1 / (((φ k : ℕ) : ℝ) + 1) : ℝ) : ℂ) else 0) * x (φ k) (Fin.last N))
        atTop (𝓝 (∑ j, (B i j : ℂ) * x' (Fin.castSucc j) + 0 * x' (Fin.last N))) := by
      refine Tendsto.add (tendsto_finsetSum _ fun j _ => (hxi _).const_mul _) (Tendsto.mul ?_ (hxi _))
      split_ifs
      · exact he
      · exact tendsto_const_nhds
    have h6 := hl'.mul (hxi (Fin.castSucc i))
    simp only [eOld] at h5
    have := tendsto_nhds_unique h5 h6
    rwa [zero_mul, add_zero] at this
  have hlast : x' (Fin.last N) = 0 := by
    have h5 := le_of_tendsto_of_tendsto' (hxi (Fin.last N)).norm (hxi (Fin.castSucc i0)).norm
      fun k => hle (φ k)
    rw [show x' (Fin.castSucc i0) = 0 from congrFun hB0 i0, norm_zero] at h5
    exact norm_le_zero_iff.1 h5
  have hzero : x' = 0 := by
    funext i
    refine Fin.lastCases hlast (fun i => congrFun hB0 i) i
  have : ‖x'‖ = 1 := by simpa using hmem.2
  rw [hzero, norm_zero] at this
  exact zero_ne_one this

end Cavers
