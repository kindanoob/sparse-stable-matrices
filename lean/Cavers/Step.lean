import Cavers.Path

/-! # The long step (Lemma 4)

Four new coordinates `a, b, c, d` with `d' = ε s x_p`, `c' = d`, `b' = c - β a`, `a' = b`,
`x_q' = ... + a`. For the proof all new coordinates also get the diagonal entry `-μ`. For `ε = 0`
and `μ > 0` the matrix is clearly stable. Then we raise `ε` a little and lower `μ` to 0, and no
eigenvalue meets the imaginary axis on the way. -/
open Complex

namespace Cavers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the inner part of the new block -/
def loop (β μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-μ, 1, 0, 0; -β, -μ, 1, 0; 0, 0, -μ, 1; 0, 0, 0, -μ]

/-- the matrix after a long step; `k = ε s` -/
def step (A : Matrix ι ι ℝ) (p q : ι) (β μ k : ℝ) : Matrix (ι ⊕ Fin 4) (ι ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks A (fun i j => if i = q ∧ j = 0 then 1 else 0)
    (fun i j => if i = 3 ∧ j = p then k else 0) (loop β μ)

section
variable (A : Matrix ι ι ℝ) (p q : ι) (β μ k : ℝ)
omit [Fintype ι]
@[simp] lemma step_ll (i j : ι) : step A p q β μ k (.inl i) (.inl j) = A i j := rfl
@[simp] lemma step_lr (i : ι) (j : Fin 4) :
    step A p q β μ k (.inl i) (.inr j) = if i = q ∧ j = 0 then 1 else 0 := rfl
@[simp] lemma step_rl (i : Fin 4) (j : ι) :
    step A p q β μ k (.inr i) (.inl j) = if i = 3 ∧ j = p then k else 0 := rfl
@[simp] lemma step_rr (i j : Fin 4) : step A p q β μ k (.inr i) (.inr j) = loop β μ i j := rfl
end

/-- the equations with an input `u` at `q` -/
def Inp (A : Matrix ι ι ℝ) (q : ι) (l u : ℂ) (x : ι → ℂ) : Prop :=
  ∀ i, l * x i = ∑ j, (A i j : ℂ) * x j + if i = q then u else 0

/-- what an input at `q` does in the matrix after a step, written out -/
lemma step_rows {A : Matrix ι ι ℝ} {p q : ι} {β μ k : ℝ} {l u : ℂ} {x : ι ⊕ Fin 4 → ℂ}
    (h : Inp (step A p q β μ k) (Sum.inr 0) l u x) :
    Inp A q l (x (.inr 0)) (fun i => x (.inl i)) ∧
    (l + μ) * x (.inr 0) = x (.inr 1) + u ∧
    (l + μ) * x (.inr 1) = x (.inr 2) - β * x (.inr 0) ∧
    (l + μ) * x (.inr 2) = x (.inr 3) ∧
    (l + μ) * x (.inr 3) = k * x (.inl p) := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have := h (.inl i)
    simp only [Fintype.sum_sum_type, step_ll, step_lr, Fin.sum_univ_four] at this
    rw [this]
    by_cases hi : i = q <;> simp [hi]
  · have := h (.inr 0)
    simp only [Fintype.sum_sum_type, step_rl, step_rr, Fin.sum_univ_four] at this
    simp [loop] at this
    linear_combination this
  · have := h (.inr 1)
    simp only [Fintype.sum_sum_type, step_rl, step_rr, Fin.sum_univ_four] at this
    simp [loop] at this
    linear_combination this
  · have := h (.inr 2)
    simp only [Fintype.sum_sum_type, step_rl, step_rr, Fin.sum_univ_four] at this
    simp [loop] at this
    linear_combination this
  · have := h (.inr 3)
    simp only [Fintype.sum_sum_type, step_rl, step_rr, Fin.sum_univ_four] at this
    simp [loop, apply_ite Complex.ofReal, ite_mul] at this
    linear_combination this

lemma eqn_inp {A : Matrix ι ι ℝ} {l : ℂ} {x : ι → ℂ} (q : ι) (h : Eqn A l x) : Inp A q l 0 x := by
  intro i; rw [h i]; simp

lemma inp_eqn {A : Matrix ι ι ℝ} {q : ι} {l : ℂ} {x : ι → ℂ} (h : Inp A q l 0 x) : Eqn A l x := by
  intro i; rw [h i]; simp

/-- What Lemma 4 needs to know about `A`: it is stable, and the response `g ω` of `x_p` to an input
at `x_q` with frequency `ω ≥ 0` has the right signs. Here `w` is the frequency `ω_1`. -/
structure Good (A : Matrix ι ι ℝ) (p q : ι) (s w : ℝ) : Prop where
  stab : Stab A
  resp : ∃ g : ℝ → ℂ, ContinuousOn g (Set.Ici 0) ∧ (∃ K, ∀ ω : ℝ, 0 ≤ ω → ‖g ω‖ ≤ K) ∧
    (∀ ω : ℝ, 0 ≤ ω → ∀ u x, Inp A q (ω * I) u x → x p = g ω * u) ∧
    s * (g 0).re < 0 ∧ (∃ δ, 0 < δ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ δ → s * (g ω).im < 0) ∧
    0 < s * (g w).im

/-- the number `P(iω)` of the new block -/
lemma P_parts (β μ ω : ℝ) :
    (((ω * I + μ : ℂ)) ^ 2 * ((ω * I + μ) ^ 2 + β)).re
      = ω ^ 2 * (ω ^ 2 - β) + μ ^ 2 * (μ ^ 2 - 6 * ω ^ 2 + β) ∧
    (((ω * I + μ : ℂ)) ^ 2 * ((ω * I + μ) ^ 2 + β)).im
      = 2 * μ * ω * (2 * (μ ^ 2 - ω ^ 2) + β) := by
  constructor <;> simp [pow_two] <;> ring

set_option maxHeartbeats 1000000 in
/-- the four regions in the proof of Lemma 4 in PROOF.md, with bounds that do not depend on `μ` and `ε` -/
lemma regions {g : ℝ → ℂ} {K s w δ : ℝ} (hw : 0 < w) (hg : ContinuousOn g (Set.Ici 0))
    (hs : s = 1 ∨ s = -1)
    (hK : ∀ ω, 0 ≤ ω → ‖g ω‖ ≤ K) (h0 : s * (g 0).re < 0) (hδ : 0 < δ)
    (hd : ∀ ω, 0 < ω → ω ≤ δ → s * (g ω).im < 0) (h1 : 0 < s * (g w).im) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (∀ μ ε : ℝ, 0 ≤ μ → μ ≤ r → 0 ≤ ε → ε ≤ r → (0 < μ ∨ 0 < ε) →
      ∀ ω : ℝ, 0 ≤ ω → ((ω * I + μ : ℂ)) ^ 2 * ((ω * I + μ) ^ 2 + (w ^ 2 : ℝ))
        - (ε * s : ℝ) * g ω ≠ 0) ∧
      ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ r → ∀ ω : ℝ, v ≤ ω →
        C * ω ^ 4 ≤ ‖((ω * I : ℂ)) ^ 2 * ((ω * I) ^ 2 + (w ^ 2 : ℝ)) - (ε * s : ℝ) * g ω‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 le_rfl)
  have hsre : ∀ ω, 0 ≤ ω → |s * (g ω).re| ≤ K := by
    intro ω hω
    have : |s| = 1 := by rcases hs with h | h <;> simp [h]
    rw [abs_mul, this, one_mul]
    exact (abs_re_le_norm _).trans (hK ω hω)
  -- an interval around `w` with positive imaginary part
  have hcont : ContinuousAt (fun ω => s * (g ω).im) w :=
    continuousAt_const.mul (continuous_im.continuousAt.comp (hg.continuousAt (Ici_mem_nhds hw)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds h1))
  obtain ⟨u, v, hu0, huw, hwv, hu, hv⟩ : ∃ u v, 0 < u ∧ u < w ∧ w < v ∧ 3 / 4 * w ^ 2 < u ^ 2 ∧
      ∀ ω, u ≤ ω → ω ≤ v → 0 < s * (g ω).im := by
    set t := min (η / 2) (w / 16) with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ η / 2 := min_le_left _ _
    have t2 : t ≤ w / 16 := min_le_right _ _
    refine ⟨w - t, w + t, by linarith, by linarith, by linarith, by nlinarith, fun ω a b => ?_⟩
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- a small `δ`
  obtain ⟨d, hd0, hdδ, hdw⟩ : ∃ d, 0 < d ∧ d ≤ δ ∧ 2 * d ^ 2 < w ^ 2 := by
    refine ⟨min δ (w / 2), by positivity, min_le_left _ _, ?_⟩
    have a : min δ (w / 2) ≤ w / 2 := min_le_right _ _
    have b : 0 < min δ (w / 2) := by positivity
    nlinarith
  have c1 : 0 < d ^ 2 * (w ^ 2 - u ^ 2) := by
    have : 0 < w ^ 2 - u ^ 2 := by nlinarith
    positivity
  have c2 : 0 < v ^ 2 - w ^ 2 := by nlinarith
  have hv0 : 0 < v := by linarith
  -- the common bound
  obtain ⟨r, hr0, hr1, hrw, hrc, hrv⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r < w ^ 2 / 4 ∧
      r * (1 + w ^ 2 + K) < d ^ 2 * (w ^ 2 - u ^ 2) ∧
      r * (6 * v ^ 2 + K) < v ^ 2 * (v ^ 2 - w ^ 2) / 2 := by
    have a1 : 0 < 1 + w ^ 2 + K := by positivity
    have a2 : 0 < 6 * v ^ 2 + K := by positivity
    set b1 := d ^ 2 * (w ^ 2 - u ^ 2) / (1 + w ^ 2 + K)
    set b2 := v ^ 2 * (v ^ 2 - w ^ 2) / 2 / (6 * v ^ 2 + K)
    have p1 : 0 < b1 := by positivity
    have p2 : 0 < b2 := by positivity
    set m := min 1 (min (w ^ 2 / 4) (min b1 b2))
    have m0 : 0 < m := by positivity
    have m1 : m ≤ 1 := min_le_left _ _
    have m2 : m ≤ w ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have m3 : m ≤ b1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have m4 : m ≤ b2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨m / 2, by positivity, by linarith, by linarith, ?_, ?_⟩
    · rw [← lt_div_iff₀ a1]; linarith
    · rw [← lt_div_iff₀ a2]; linarith
  refine ⟨r, hr0, hr1, ?_, v, (v ^ 2 - w ^ 2) / (2 * v ^ 2), hv0, by positivity, ?_⟩
  · intro μ ε hμ hμr hε hεr hpos ω hω hf
    obtain ⟨e1, e2⟩ := P_parts (w ^ 2) μ ω
    have f1 := congrArg Complex.re hf
    have f2 := congrArg Complex.im hf
    rw [sub_re, e1, re_ofReal_mul, zero_re, mul_assoc] at f1
    rw [sub_im, e2, im_ofReal_mul, zero_im, mul_assoc ε] at f2
    have m0 : 0 ≤ μ ^ 2 := by positivity
    have m1 : μ ^ 2 ≤ r := by nlinarith
    have k1 := abs_le.1 (hsre ω hω)
    have k2 : ε * (s * (g ω).re) ≤ r * K := by
      calc ε * (s * (g ω).re) ≤ ε * K := by gcongr; exact k1.2
        _ ≤ r * K := by gcongr
    have k3 : -(r * K) ≤ ε * (s * (g ω).re) := by
      have : ε * (-(s * (g ω).re)) ≤ r * K := by
        calc ε * (-(s * (g ω).re)) ≤ ε * K := by gcongr; linarith [k1.1]
          _ ≤ r * K := by gcongr
      linarith
    rcases hω.eq_or_lt with h | h
    · rw [← h] at f1
      have a1 : 0 ≤ ε * -(s * (g 0).re) := mul_nonneg hε (by linarith)
      have a2 : 0 ≤ μ ^ 2 * (μ ^ 2 + w ^ 2) := by positivity
      rcases hpos with h' | h'
      · have : 0 < μ ^ 2 * (μ ^ 2 + w ^ 2) := by positivity
        nlinarith
      · have : 0 < ε * -(s * (g 0).re) := mul_pos h' (by linarith)
        nlinarith
    rcases le_total ω d with h2 | h2
    · have a1 : 0 < 2 * (μ ^ 2 - ω ^ 2) + w ^ 2 := by nlinarith
      have a3 := hd ω h (h2.trans hdδ)
      have a2 : 0 ≤ ε * -(s * (g ω).im) := mul_nonneg hε (by linarith)
      have a4 : 0 ≤ 2 * μ * ω * (2 * (μ ^ 2 - ω ^ 2) + w ^ 2) := by positivity
      rcases hpos with h' | h'
      · have : 0 < 2 * μ * ω * (2 * (μ ^ 2 - ω ^ 2) + w ^ 2) := by positivity
        linarith
      · have : 0 < ε * -(s * (g ω).im) := mul_pos h' (by linarith)
        linarith
    rcases le_total ω u with h3 | h3
    · have a1 : d ^ 2 ≤ ω ^ 2 := by gcongr
      have a2 : ω ^ 2 ≤ u ^ 2 := by gcongr
      have a3 : d ^ 2 * (w ^ 2 - u ^ 2) ≤ ω ^ 2 * (w ^ 2 - ω ^ 2) := by
        have : 0 ≤ w ^ 2 - u ^ 2 := by nlinarith
        gcongr
      have a4 : μ ^ 2 * (μ ^ 2 - 6 * ω ^ 2 + w ^ 2) ≤ r * (1 + w ^ 2) := by
        calc _ ≤ μ ^ 2 * (1 + w ^ 2) := by gcongr; linarith [sq_nonneg ω]
          _ ≤ _ := by gcongr
      linarith
    rcases le_total ω v with h4 | h4
    · have a0 : u ^ 2 ≤ ω ^ 2 := by gcongr
      have a1 : 0 < -(2 * (μ ^ 2 - ω ^ 2) + w ^ 2) := by linarith
      have a3 := hv ω h3 h4
      have a2 : 0 ≤ ε * (s * (g ω).im) := mul_nonneg hε a3.le
      have a4 : 0 ≤ 2 * μ * ω * -(2 * (μ ^ 2 - ω ^ 2) + w ^ 2) := by positivity
      rcases hpos with h' | h'
      · have : 0 < 2 * μ * ω * -(2 * (μ ^ 2 - ω ^ 2) + w ^ 2) := by positivity
        linarith
      · have : 0 < ε * (s * (g ω).im) := mul_pos h' a3
        linarith
    · have a0 : v ^ 2 ≤ ω ^ 2 := by gcongr
      have a5 : 6 * r * v ^ 2 < v ^ 2 * (v ^ 2 - w ^ 2) := by nlinarith [mul_nonneg hr0.le hK0]
      have a6 : 6 * r < v ^ 2 - w ^ 2 := by
        have : v ^ 2 * (6 * r) < v ^ 2 * (v ^ 2 - w ^ 2) := by linarith
        exact lt_of_mul_lt_mul_left this (by positivity)
      have a1 : v ^ 2 * (v ^ 2 - w ^ 2 - 6 * r) ≤ ω ^ 2 * (ω ^ 2 - w ^ 2 - 6 * μ ^ 2) := by
        gcongr <;> linarith
      have a2 : 0 ≤ μ ^ 2 * (μ ^ 2 + w ^ 2) := by positivity
      linarith [mul_pos (pow_pos hv0 2) c2]
  · intro ε hε hεr ω hω
    have hω0 : 0 ≤ ω := hv0.le.trans hω
    obtain ⟨e1, -⟩ := P_parts (w ^ 2) 0 ω
    simp only [ofReal_zero, add_zero] at e1
    refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
    rw [sub_re, e1, re_ofReal_mul, mul_assoc ε]
    have k1 := abs_le.1 (hsre ω hω0)
    have k2 : ε * (s * (g ω).re) ≤ r * K := by
      calc ε * (s * (g ω).re) ≤ ε * K := by gcongr; exact k1.2
        _ ≤ r * K := by gcongr
    have a0 : v ^ 2 ≤ ω ^ 2 := by gcongr
    have a1 : v ^ 2 * (v ^ 2 - w ^ 2) ≤ ω ^ 2 * (ω ^ 2 - w ^ 2) := by gcongr
    have a2 : (v ^ 2 - w ^ 2) / (2 * v ^ 2) * ω ^ 4 ≤ ω ^ 2 * (ω ^ 2 - w ^ 2) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 ≤ ω ^ 2 * (w ^ 2 * (ω ^ 2 - v ^ 2)) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
      nlinarith
    have a3 : 0 ≤ r * (6 * v ^ 2) := by positivity
    linarith

end Cavers
