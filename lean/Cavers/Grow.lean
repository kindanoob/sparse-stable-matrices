import Cavers.Step

/-! # Proof of Lemma 4 -/
open Complex

namespace Cavers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma continuous_step (A : Matrix ι ι ℝ) (p q : ι) (β : ℝ) {μ k : ℝ → ℝ} (hμ : Continuous μ)
    (hk : Continuous k) : Continuous fun t => step A p q β (μ t) (k t) := by
  refine Continuous.matrix_fromBlocks continuous_const continuous_const ?_ ?_
  · refine continuous_matrix fun i j => ?_
    split_ifs
    · exact hk
    · exact continuous_const
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [loop] <;> first | exact hμ | exact continuous_const

/-- from the new coordinates being zero to the whole vector being zero -/
lemma all_zero {x : ι ⊕ Fin 4 → ℂ} (ho : (fun i => x (.inl i)) = 0) (ha : x (.inr 0) = 0)
    (hb : x (.inr 1) = 0) (hc : x (.inr 2) = 0) (hd : x (.inr 3) = 0) : x = 0 := by
  funext i
  rcases i with i | i
  · exact congrFun ho i
  · revert i
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨ha, hb, hc, hd⟩

/-- no eigenvalue on the imaginary axis -/
lemma axis {A : Matrix ι ι ℝ} {p q : ι} {β μ k ω : ℝ} {G : ℂ} (hA : Stab A)
    (hresp : ∀ u x, Inp A q (ω * I) u x → x p = G * u)
    (hf : ((ω * I + μ : ℂ)) ^ 2 * ((ω * I + μ) ^ 2 + (β : ℝ)) - (k : ℝ) * G ≠ 0)
    {x : ι ⊕ Fin 4 → ℂ} (hx : Eqn (step A p q β μ k) (ω * I) x) : x = 0 := by
  obtain ⟨r0, ra, rb, rc, rd⟩ := step_rows (eqn_inp (Sum.inr 0) hx)
  have hp := hresp _ _ r0
  have ha : x (.inr 0) = 0 := by
    refine (mul_eq_zero.1 (?_ : (((ω * I + μ : ℂ)) ^ 2 * ((ω * I + μ) ^ 2 + (β : ℝ))
      - (k : ℝ) * G) * x (.inr 0) = 0)).resolve_left hf
    linear_combination (ω * I + μ : ℂ) ^ 3 * ra + (ω * I + μ : ℂ) ^ 2 * rb
      + (ω * I + μ : ℂ) * rc + rd + ((k : ℝ) : ℂ) * hp
  rw [ha] at r0 ra rb
  have hb : x (.inr 1) = 0 := by linear_combination -ra
  rw [hb] at rb
  have hc : x (.inr 2) = 0 := by linear_combination -rb
  rw [hc] at rc
  have hd : x (.inr 3) = 0 := by linear_combination -rc
  exact all_zero (hA _ (by simp) _ (inp_eqn r0)) ha hb hc hd

/-- the start of the path: `ε = 0` and `μ > 0` -/
lemma start {A : Matrix ι ι ℝ} {p q : ι} {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (hA : Stab A) :
    Stab (step A p q (w ^ 2) r 0) := by
  intro l hl x hx
  obtain ⟨r0, ra, rb, rc, rd⟩ := step_rows (eqn_inp (Sum.inr 0) hx)
  have hz : 0 < (l + r).re := by rw [add_re, ofReal_re]; linarith
  have hz0 : l + r ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hd : x (.inr 3) = 0 := by
    refine (mul_eq_zero.1 (?_ : (l + r) * x (.inr 3) = 0)).resolve_left hz0
    rw [rd]; simp
  have hc : x (.inr 2) = 0 := by
    refine (mul_eq_zero.1 (?_ : (l + r) * x (.inr 2) = 0)).resolve_left hz0
    rw [rc, hd]
  have hq : (l + r) ^ 2 + (w ^ 2 : ℝ) ≠ 0 := by
    generalize l + r = z at hz
    intro h
    have i1 := congrArg Complex.re h
    have i2 := congrArg Complex.im h
    simp only [pow_two, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_re, zero_im,
      add_zero] at i1 i2
    have : z.im = 0 := by
      have : z.re * z.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hz.ne'
    rw [this] at i1
    nlinarith
  have ha : x (.inr 0) = 0 := by
    refine (mul_eq_zero.1 (?_ : ((l + r) ^ 2 + (w ^ 2 : ℝ)) * x (.inr 0) = 0)).resolve_left hq
    rw [hc] at rb
    linear_combination (l + r) * ra + rb
  rw [ha] at r0 ra
  have hb : x (.inr 1) = 0 := by linear_combination -ra
  exact all_zero (hA _ hl _ (inp_eqn r0)) ha hb hc hd

/-- the new response, from `b` to an input at `a` (Lemma 1) -/
lemma new_resp {A : Matrix ι ι ℝ} {p q : ι} {β k ω : ℝ} {G F : ℂ}
    (hresp : ∀ u x, Inp A q (ω * I) u x → x p = G * u)
    (hF : F = (ω * I : ℂ) ^ 2 * ((ω * I) ^ 2 + (β : ℝ)) - (k : ℝ) * G) (hF0 : F ≠ 0)
    {u : ℂ} {x : ι ⊕ Fin 4 → ℂ} (hx : Inp (step A p q β 0 k) (Sum.inr 0) (ω * I) u x) :
    x (.inr 1) = (-1 + (ω : ℂ) ^ 4 / F) * u := by
  obtain ⟨r0, ra, rb, rc, rd⟩ := step_rows hx
  simp only [ofReal_zero, add_zero] at ra rb rc rd
  have hp := hresp _ _ r0
  have h5 : F * x (.inr 0) = (ω * I) ^ 3 * u := by
    rw [hF]
    linear_combination (ω * I : ℂ) ^ 3 * ra + (ω * I : ℂ) ^ 2 * rb
      + (ω * I : ℂ) * rc + rd + ((k : ℝ) : ℂ) * hp
  have h6 : x (.inr 1) = ω * I * x (.inr 0) - u := by linear_combination -ra
  have h7 : x (.inr 0) = (ω * I) ^ 3 * u / F := by
    rw [eq_div_iff hF0]; linear_combination h5
  have h8 : (I : ℂ) ^ 4 = 1 := I_pow_four
  rw [h6, h7, add_mul, div_mul_eq_mul_div, mul_div_assoc']
  rw [show (ω * I : ℂ) * ((ω * I) ^ 3 * u) = (ω : ℂ) ^ 4 * u by
    linear_combination (ω : ℂ) ^ 4 * u * h8]
  ring

/-- the imaginary part of the new response has the same sign as before (Lemma 1) -/
lemma new_im {β s r ω : ℝ} {G F : ℂ}
    (hF : F = (ω * I : ℂ) ^ 2 * ((ω * I) ^ 2 + (β : ℝ)) - (r * s : ℝ) * G) :
    (-1 + (ω : ℂ) ^ 4 / F).im = ω ^ 4 * r / normSq F * (s * G.im) := by
  obtain ⟨-, e2⟩ := P_parts β 0 ω
  simp only [ofReal_zero, add_zero, mul_zero, zero_mul] at e2
  have e3 : F.im = -(r * s * G.im) := by
    rw [hF, sub_im, e2, im_ofReal_mul]; ring
  have e4 : ((ω : ℂ) ^ 4) = ((ω ^ 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [add_im, e4, div_eq_mul_inv, im_ofReal_mul, inv_im, e3]
  simp; ring

/-- **Lemma 4.** A long step keeps all the conditions. -/
theorem step_good {A : Matrix ι ι ℝ} {p q : ι} {s w : ℝ} (hs : s = 1 ∨ s = -1) (hw : 0 < w)
    (h : Good A p q s w) :
    ∃ ε, 0 < ε ∧ Good (step A p q (w ^ 2) 0 (ε * s)) (Sum.inr 1) (Sum.inr 0) 1 w := by
  obtain ⟨hA, g, hg, ⟨K, hK⟩, hresp, h0, ⟨δ, hδ, hd⟩, h1⟩ := h
  obtain ⟨r, hr0, hr1, hne, v, C, hv, hC, hfar⟩ := regions hw hg hs hK h0 hδ hd h1
  have mid : Stab (step A p q (w ^ 2) r (r * s)) :=
    stab_path (M := fun t => step A p q (w ^ 2) r (t * s))
      (continuous_step A p q _ continuous_const (continuous_id.mul continuous_const))
      (a := 0) ⟨le_rfl, hr0.le⟩ (by simpa using start hw hr0 hA)
      (fun t ht ω hω x hx => axis hA (hresp ω hω)
        (hne r t hr0.le le_rfl ht.1 ht.2 (.inl hr0) ω hω) hx) r ⟨hr0.le, le_rfl⟩
  have stab : Stab (step A p q (w ^ 2) 0 (r * s)) :=
    stab_path (M := fun t => step A p q (w ^ 2) t (r * s))
      (continuous_step A p q _ continuous_id continuous_const)
      (a := r) ⟨hr0.le, le_rfl⟩ mid
      (fun t ht ω hω x hx => axis hA (hresp ω hω)
        (hne t r ht.1 ht.2 hr0.le le_rfl (.inr hr0) ω hω) hx) 0 ⟨le_rfl, hr0.le⟩
  obtain ⟨f, hf0⟩ : ∃ f : ℝ → ℂ, ∀ ω, f ω = (ω * I : ℂ) ^ 2 * ((ω * I) ^ 2 + (w ^ 2 : ℝ))
      - (r * s : ℝ) * g ω := ⟨_, fun _ => rfl⟩
  have hf : ∀ ω, 0 ≤ ω → f ω ≠ 0 := by
    intro ω hω
    have := hne 0 r le_rfl hr0.le hr0.le le_rfl (.inr hr0) ω hω
    rw [hf0]
    simpa only [ofReal_zero, add_zero] using this
  have hfc : ContinuousOn f (Set.Ici 0) := by
    rw [show f = _ from funext hf0]
    exact ContinuousOn.sub (Continuous.continuousOn (by fun_prop)) (continuousOn_const.mul hg)
  have hGc : ContinuousOn (fun ω : ℝ => -1 + (ω : ℂ) ^ 4 / f ω) (Set.Ici 0) :=
    continuousOn_const.add (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hfc
      fun ω hω => hf ω hω)
  refine ⟨r, hr0, stab, fun ω => -1 + (ω : ℂ) ^ 4 / f ω, hGc, ?_, ?_, ?_, ⟨δ, hδ, ?_⟩, ?_⟩
  · obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := v)).exists_bound_of_continuousOn
      (hGc.mono fun x hx => hx.1)
    refine ⟨max K1 (1 + 1 / C), fun ω hω => ?_⟩
    rcases le_total ω v with h2 | h2
    · exact (hK1 ω ⟨hω, h2⟩).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_one, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hω]
      have h3 := hfar r hr0.le le_rfl ω h2
      rw [← hf0] at h3
      have h4 : 0 < ‖f ω‖ := norm_pos_iff.2 (hf ω hω)
      have : ω ^ 4 / ‖f ω‖ ≤ 1 / C := by
        rw [div_le_div_iff₀ h4 hC]; linarith
      linarith
  · intro ω hω u x hx
    exact new_resp (hresp ω hω) (hf0 ω) (hf ω hω) hx
  · simp
  · intro ω h2 h3
    rw [one_mul, new_im (hf0 ω)]
    exact mul_neg_of_pos_of_neg (div_pos (by positivity) (normSq_pos.2 (hf ω h2.le))) (hd ω h2 h3)
  · rw [one_mul, new_im (hf0 w)]
    exact mul_pos (div_pos (by positivity) (normSq_pos.2 (hf w hw.le))) h1

end Cavers
