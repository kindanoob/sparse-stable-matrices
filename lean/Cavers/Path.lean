import Cavers.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Stability along a path of matrices

If a path of matrices starts at a stable one and never has an eigenvalue on the imaginary axis,
every matrix on it is stable. -/
open Complex Filter Topology

namespace Cavers

variable {ι : Type*} [Fintype ι]

/-- the eigenvector equations, for any finite index type -/
def Eqn (A : Matrix ι ι ℝ) (l : ℂ) (x : ι → ℂ) : Prop := ∀ i, ∑ j, (A i j : ℂ) * x j = l * x i

/-- no eigenvalue in the closed right half plane, for any finite index type -/
def Stab (A : Matrix ι ι ℝ) : Prop := ∀ l : ℂ, 0 ≤ l.re → ∀ x, Eqn A l x → x = 0

lemma stab_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Stab A ↔ Stable A := by
  constructor
  · intro h l hl
    by_contra hre
    obtain ⟨x, hx, hE⟩ := (hasEig_iff A l).1 hl
    exact hx (h l (not_lt.1 hre) x hE)
  · intro h l hl x hx
    exact stable_eig h hl hx

/-- complex conjugation of the equations -/
lemma Eqn.conj {A : Matrix ι ι ℝ} {l : ℂ} {x : ι → ℂ} (h : Eqn A l x) :
    Eqn A ((starRingEnd ℂ) l) fun i => (starRingEnd ℂ) (x i) := by
  intro i
  have := congrArg (starRingEnd ℂ) (h i)
  simpa [map_sum, map_mul, conj_ofReal] using this

lemma eigenvalue_bound {A : Matrix ι ι ℝ} {l : ℂ} {x : ι → ℂ} (h : Eqn A l x) (hx : ‖x‖ = 1) :
    ‖l‖ ≤ ∑ i, ∑ j, ‖(A i j : ℂ)‖ := by
  have : ‖l • x‖ ≤ ∑ i, ∑ j, ‖(A i j : ℂ)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← h i]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(A i j : ℂ)‖)
        (fun i _ => by positivity) (Finset.mem_univ i))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm x j).trans hx.le)
  rwa [norm_smul, hx, mul_one] at this

/-- small changes keep a matrix stable -/
lemma isOpen_stab : IsOpen {A : Matrix ι ι ℝ | Stab A} := by
  rw [← isClosed_compl_iff]
  have : SequentialSpace (Matrix ι ι ℝ) := inferInstanceAs (SequentialSpace (ι → ι → ℝ))
  refine IsSeqClosed.isClosed ?_
  intro A A' hA hlim
  have hex : ∀ k, ∃ l : ℂ, ∃ x : ι → ℂ, 0 ≤ l.re ∧ ‖x‖ = 1 ∧ Eqn (A k) l x := by
    intro k
    have := hA k
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Stab] at this
    push_neg at this
    obtain ⟨l, hl, x, hE, hx⟩ := this
    refine ⟨l, ((‖x‖ : ℂ)⁻¹) • x, hl, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    · intro i
      have := hE i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  choose l x hre hnorm hE using hex
  have hent : ∀ i j, Tendsto (fun k => ((A k i j : ℝ) : ℂ)) atTop (𝓝 (A' i j)) := fun i j =>
    (continuous_ofReal.tendsto _).comp (((continuous_apply_apply i j).tendsto A').comp hlim)
  have hb : Tendsto (fun k => ∑ i, ∑ j, ‖(A k i j : ℂ)‖) atTop (𝓝 (∑ i, ∑ j, ‖(A' i j : ℂ)‖)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hent i j).norm
  obtain ⟨K, hK⟩ := hb.bddAbove_range
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) K ×ˢ Metric.sphere (0 : ι → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨⟨l', x'⟩, hmem, φ, hφ, hlim'⟩ := hcomp.tendsto_subseq (x := fun k => (l k, x k))
    fun k => ⟨by simpa using (eigenvalue_bound (hE k) (hnorm k)).trans (hK ⟨k, rfl⟩),
      by simpa using hnorm k⟩
  have hl' : Tendsto (fun k => l (φ k)) atTop (𝓝 l') := (continuous_fst.tendsto _).comp hlim'
  have hx' : Tendsto (fun k => x (φ k)) atTop (𝓝 x') := (continuous_snd.tendsto _).comp hlim'
  have hxi : ∀ i, Tendsto (fun k => x (φ k) i) atTop (𝓝 (x' i)) := tendsto_pi_nhds.1 hx'
  intro hS
  have h0 : x' = 0 := by
    refine hS l' (ge_of_tendsto' ((continuous_re.tendsto _).comp hl') fun k => hre (φ k)) x' ?_
    intro i
    have h1 : Tendsto (fun k => ∑ j, ((A (φ k) i j : ℝ) : ℂ) * x (φ k) j) atTop
        (𝓝 (∑ j, (A' i j : ℂ) * x' j)) :=
      tendsto_finsetSum _ fun j _ => ((hent i j).comp hφ.tendsto_atTop).mul (hxi j)
    have h2 := hl'.mul (hxi i)
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    exact (hE (φ k) i).symm
  have : ‖x'‖ = 1 := by simpa using hmem.2
  rw [h0, norm_zero] at this
  exact zero_ne_one this

lemma prod_bound {l : ℂ} (hl : 0 < l.re) (S : Multiset ℂ) (hS : ∀ z ∈ S, z.re < 0) :
    l.re ^ S.card ≤ ‖(S.map fun z => l - z).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ, mul_comm]
    have h1 : l.re ≤ ‖l - a‖ := by
      have := (le_abs_self _).trans (abs_re_le_norm (l - a))
      rw [sub_re] at this
      linarith [hS a (Multiset.mem_cons_self a S)]
    exact mul_le_mul h1 (ih fun z hz => hS z (Multiset.mem_cons_of_mem hz)) (by positivity)
      (norm_nonneg _)

open Classical in
lemma eqn_iff_mulVec (A : Matrix ι ι ℝ) (l : ℂ) (x : ι → ℂ) :
    Eqn A l x ↔ (Matrix.scalar ι l - A.map (algebraMap ℝ ℂ)).mulVec x = 0 := by
  rw [Matrix.sub_mulVec, sub_eq_zero, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, eq_comm]
  rfl

open Classical in
lemma stab_det_bound {A : Matrix ι ι ℝ} (hA : Stab A) {l : ℂ} (hl : 0 < l.re) :
    l.re ^ Fintype.card ι ≤ ‖(Matrix.scalar ι l - A.map (algebraMap ℝ ℂ)).det‖ := by
  rw [← Matrix.eval_charpoly]
  set p := (A.map (algebraMap ℝ ℂ)).charpoly
  have hs := IsAlgClosed.splits p
  have hm : p.Monic := Matrix.charpoly_monic _
  have h1 : p.roots.card = Fintype.card ι := by
    rw [← hs.natDegree_eq_card_roots]; exact Matrix.charpoly_natDegree_eq_dim _
  have h2 : p.eval l = (p.roots.map fun z => l - z).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  rw [h2, ← h1]
  refine prod_bound hl _ fun z hz => ?_
  by_contra hre
  have h3 : p.eval z = 0 := (Polynomial.mem_roots'.1 hz).2
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h3
  obtain ⟨x, hx, hE⟩ := h3
  exact hx (hA z (not_lt.1 hre) x ((eqn_iff_mulVec A z x).2 hE))

/-- a limit of stable matrices has no eigenvalue in the open right half plane -/
lemma closure_stab {A : Matrix ι ι ℝ} (hA : A ∈ closure {A : Matrix ι ι ℝ | Stab A}) {l : ℂ}
    (hl : 0 < l.re) {x : ι → ℂ} (hx : Eqn A l x) : x = 0 := by
  classical
  have hc : IsClosed {A : Matrix ι ι ℝ | l.re ^ Fintype.card ι ≤
      ‖(Matrix.scalar ι l - A.map (algebraMap ℝ ℂ)).det‖} := by
    refine isClosed_le continuous_const (Continuous.norm (Continuous.matrix_det ?_))
    exact continuous_const.sub (continuous_id.matrix_map continuous_ofReal)
  have h1 := closure_minimal (fun B hB => stab_det_bound hB hl) hc hA
  by_contra h0
  have h2 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, h0, (eqn_iff_mulVec A l x).1 hx⟩
  rw [Set.mem_setOf_eq, h2, norm_zero] at h1
  exact absurd h1 (not_le.2 (by positivity))

/-- stability cannot be lost without an eigenvalue on the imaginary axis -/
lemma stab_path {M : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {r a : ℝ}
    (ha : a ∈ Set.Icc 0 r) (hs : Stab (M a))
    (h : ∀ t ∈ Set.Icc 0 r, ∀ w : ℝ, 0 ≤ w → ∀ x, Eqn (M t) (w * I) x → x = 0) :
    ∀ t ∈ Set.Icc 0 r, Stab (M t) := by
  have := (isPreconnected_Icc (a := (0 : ℝ)) (b := r)).subset_of_closure_inter_subset
    (u := {t | Stab (M t)}) (isOpen_stab.preimage hM) ⟨a, ha, hs⟩ ?_
  · exact fun t ht => this ht
  · rintro t ⟨h1, h2⟩ l hl x hx
    have h3 : M t ∈ closure {A : Matrix ι ι ℝ | Stab A} := map_mem_closure hM h1 fun _ h => h
    rcases hl.lt_or_eq with h4 | h4
    · exact closure_stab h3 h4 hx
    · have e : l = (l.im : ℂ) * I := by
        apply Complex.ext <;> simp [← h4]
      rcases le_total 0 l.im with h5 | h5
      · exact h t h2 _ h5 x (by rwa [← e])
      · have h6 := h t h2 (-l.im) (by linarith) _ (by
          have := hx.conj
          rw [show (starRingEnd ℂ) l = ((-l.im : ℝ) : ℂ) * I by
            apply Complex.ext <;> simp [← h4]] at this
          exact this)
        funext i
        have := congrFun h6 i
        simpa using this

end Cavers
