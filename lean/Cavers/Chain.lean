import Cavers.Tac

/-!
# The algebra behind the stability proof

`l` is a possible eigenvalue with `0 ≤ re l`, and `z = l ^ 2`. Along the groups of four rows the
eigenvector equations become `l * P s = Q (s+1)` and `l * Q s = a * Q (s+1) - z ^ 2 * P (s+1)`
with `a = z ^ 2 + (28/5) * z + 1`. We show that this forces all `P s` and `Q s` to vanish.
No determinants, limits or curves are needed, only an identity for imaginary parts.
-/
open Complex

namespace Cavers

/-- the central inequality: one step maps the closed upper half plane into itself -/
lemma step_im (z e : ℂ) (R : ℝ) (hz : 0 ≤ z.im) (he : 0 ≤ e.im) (hR : 0 < R) :
    0 ≤ (((R : ℂ) * (z - 9 / 5) + 81 / 25 * e) / (R * (R - (z + 9 / 5) * e))).im := by
  have key : (((R : ℂ) * (z - 9 / 5) + 81 / 25 * e) * (starRingEnd ℂ) (R - (z + 9 / 5) * e)).im
      = z.im * ((R - 9 / 5 * e.re) ^ 2 + 81 / 25 * e.im ^ 2)
        + R * e.im * (z.re ^ 2 + z.im ^ 2) := by
    obtain ⟨a, b⟩ := z
    obtain ⟨c, d⟩ := e
    simp [Complex.mul_im, Complex.mul_re, Complex.div_re, Complex.div_im, normSq_apply]
    ring
  have h1 : 0 ≤ (((R : ℂ) * (z - 9 / 5) + 81 / 25 * e)
      * (starRingEnd ℂ) (R - (z + 9 / 5) * e)).im := by
    rw [key]; positivity
  have h2 : ((R : ℂ) * (z - 9 / 5) + 81 / 25 * e) / (R * (R - (z + 9 / 5) * e))
      = (((R * normSq (R - (z + 9 / 5) * e))⁻¹ : ℝ) : ℂ) *
        (((R : ℂ) * (z - 9 / 5) + 81 / 25 * e) * (starRingEnd ℂ) (R - (z + 9 / 5) * e)) := by
    rw [div_eq_mul_inv, mul_inv, Complex.inv_def (_ - _)]
    push_cast
    rw [mul_inv]
    ring
  rw [h2, Complex.im_ofReal_mul]
  exact mul_nonneg (inv_nonneg.2 (mul_nonneg hR.le (normSq_nonneg _))) h1

lemma next_R {R : ℝ} (hR : 4 / 5 ≤ R) : 4 / 5 ≤ 146 / 25 - 81 / 25 / R := by
  have h0 : 0 < R := by linarith
  have : 81 / 25 / R ≤ 81 / 20 := by
    rw [div_le_iff₀ h0]; linarith
  linarith

/-! ### Case A: `z` is not real -/

def GA (z P Q : ℂ) : Prop :=
  ∃ R : ℝ, ∃ e : ℂ, 4 / 5 ≤ R ∧ 0 ≤ e.im ∧ Q = ((z + 9 / 5) * e - R) * P

lemma GA_start (z P : ℂ) (hz : 0 < z.im) :
    GA z P ((z ^ 2 + 28 / 5 * z + 1) * P) := by
  refine ⟨146 / 25, z + 19 / 5, by norm_num, ?_, ?_⟩
  · have : ((19 / 5 : ℂ)).im = 0 := by
      rw [show (19 / 5 : ℂ) = ((19 / 5 : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    rw [add_im, this]; linarith
  · push_cast; ring

lemma GA_start' (z P : ℂ) : GA z P ((z + 1) * P) := by
  refine ⟨4 / 5, 1, by norm_num, by simp, ?_⟩
  push_cast; ring

lemma GA_step {l z P Q P1 Q1 : ℂ} (hl : l ≠ 0) (hz : 0 < z.im)
    (h1 : l * P = Q1) (h2 : l * Q = (z ^ 2 + 28 / 5 * z + 1) * Q1 - z ^ 2 * P1)
    (h : GA z P1 Q1) : GA z P Q := by
  obtain ⟨R, e, hR, he, hQ⟩ := h
  have hR0 : 0 < R := by linarith
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hD : (R : ℂ) - (z + 9 / 5) * e ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    obtain ⟨a, b⟩ := z
    obtain ⟨c, d⟩ := e
    simp [Complex.mul_im, Complex.mul_re, Complex.div_re, Complex.div_im, normSq_apply] at hre him hz he
    ring_nf at hre him
    have : R * b = -(d * ((a + 9 / 5) ^ 2 + b ^ 2)) := by
      linear_combination b * hre - (a + 9 / 5) * him
    have h3 : 0 < R * b := mul_pos hR0 hz
    have h4 : 0 ≤ d * ((a + 9 / 5) ^ 2 + b ^ 2) := by positivity
    linarith
  refine ⟨146 / 25 - 81 / 25 / R,
    z + 19 / 5 + ((R : ℂ) * (z - 9 / 5) + 81 / 25 * e) / (R * (R - (z + 9 / 5) * e)),
    next_R hR, ?_, ?_⟩
  · have : ((19 / 5 : ℂ)).im = 0 := by
      rw [show (19 / 5 : ℂ) = ((19 / 5 : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    rw [add_im, add_im, this]
    have := step_im z e R hz.le he hR0
    linarith
  · have key : ((z + 9 / 5) * (z + 19 / 5 + ((R : ℂ) * (z - 9 / 5) + 81 / 25 * e) /
        (R * (R - (z + 9 / 5) * e))) - ((146 / 25 - 81 / 25 / R : ℝ) : ℂ)) * (R - (z + 9 / 5) * e)
        = (z ^ 2 + 28 / 5 * z + 1) * (R - (z + 9 / 5) * e) + z ^ 2 := by
      push_cast
      generalize hDD : (R : ℂ) - (z + 9 / 5) * e = D at hD ⊢
      field_simp
      rw [← hDD]
      ring
    refine mul_left_cancel₀ hl ?_
    rw [h2]
    have h3 : l * P = -(((R : ℂ) - (z + 9 / 5) * e) * P1) := by rw [h1, hQ]; ring
    rw [mul_left_comm, h3, hQ]
    linear_combination P1 * key

lemma GA_end {l z P Q : ℂ} (hz : 0 < z.im) (hl : 0 < l.im)
    (hc : (z + 14 / 5 + l) * Q = (z + 9 / 5) * P) (h : GA z P Q) : P = 0 ∧ Q = 0 := by
  obtain ⟨R, e, hR, he, hQ⟩ := h
  have hR0 : 0 < R := by linarith
  suffices hP : P = 0 by exact ⟨hP, by rw [hQ, hP, mul_zero]⟩
  by_contra hP
  have i1 : ((9 / 5 : ℂ)).im = 0 := by
    rw [show (9 / 5 : ℂ) = ((9 / 5 : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
  have i2 : ((14 / 5 : ℂ)).im = 0 := by
    rw [show (14 / 5 : ℂ) = ((14 / 5 : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
  have hs : 0 < (z + 9 / 5).im := by rw [add_im, i1]; linarith
  have hc' : 0 < (z + 14 / 5 + l).im := by rw [add_im, add_im, i2]; linarith
  have hs0 : z + 9 / 5 ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hc0 : z + 14 / 5 + l ≠ 0 := fun h => by rw [h] at hc'; simp at hc'
  have h1 : (z + 14 / 5 + l) * ((z + 9 / 5) * e - R) = z + 9 / 5 := by
    refine mul_right_cancel₀ hP ?_
    rw [← hc, hQ]; ring
  have h2 : e = (R : ℂ) * (z + 9 / 5)⁻¹ + (z + 14 / 5 + l)⁻¹ := by
    generalize z + 14 / 5 + l = c at *
    generalize z + 9 / 5 = s at *
    field_simp
    linear_combination h1
  have h3 := congrArg Complex.im h2
  rw [add_im, Complex.im_ofReal_mul, Complex.inv_im, Complex.inv_im] at h3
  have h4 : 0 < (z + 9 / 5).im / normSq (z + 9 / 5) := div_pos hs (normSq_pos.2 hs0)
  have h5 : 0 < (z + 14 / 5 + l).im / normSq (z + 14 / 5 + l) := div_pos hc' (normSq_pos.2 hc0)
  rw [neg_div, neg_div] at h3
  have := mul_pos hR0 h4
  linarith

/-! ### Case B: `l` is a positive real number -/

def GB (P Q : ℂ) : Prop := ∃ t : ℝ, 1 ≤ t ∧ Q = t * P

lemma GB_step {r : ℝ} {P Q P1 Q1 : ℂ} (hr : 0 < r) (h1 : (r : ℂ) * P = Q1)
    (h2 : (r : ℂ) * Q = (((r : ℂ) ^ 2) ^ 2 + 28 / 5 * (r : ℂ) ^ 2 + 1) * Q1 - ((r : ℂ) ^ 2) ^ 2 * P1)
    (h : GB P1 Q1) : GB P Q := by
  obtain ⟨t, ht, hQ⟩ := h
  have ht0 : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(r ^ 2) ^ 2 + 28 / 5 * r ^ 2 + 1 - (r ^ 2) ^ 2 / t, ?_, ?_⟩
  · have : (r ^ 2) ^ 2 / t ≤ (r ^ 2) ^ 2 := div_le_self (by positivity) ht
    have : 0 < r ^ 2 := by positivity
    linarith
  · refine mul_left_cancel₀ hrc ?_
    rw [mul_left_comm, h1, h2, hQ]
    push_cast
    field_simp

lemma GB_end {r : ℝ} {P Q : ℂ} (hr : 0 < r)
    (hc : ((r : ℂ) ^ 2 + 14 / 5 + r) * Q = ((r : ℂ) ^ 2 + 9 / 5) * P) (h : GB P Q) :
    P = 0 ∧ Q = 0 := by
  obtain ⟨t, ht, hQ⟩ := h
  suffices hP : P = 0 by exact ⟨hP, by rw [hQ, hP, mul_zero]⟩
  by_contra hP
  have h1 : (((r ^ 2 + 14 / 5 + r) * t : ℝ) : ℂ) = ((r ^ 2 + 9 / 5 : ℝ) : ℂ) := by
    refine mul_right_cancel₀ hP ?_
    push_cast
    rw [← hc, hQ]; ring
  have h2 : (r ^ 2 + 14 / 5 + r) * t = r ^ 2 + 9 / 5 := by exact_mod_cast h1
  nlinarith [sq_nonneg r]

/-! ### Case C: `l = r * I` -/

def GC (r : ℝ) (P Q : ℂ) : Prop :=
  ∃ m : ℂ, ∃ p q R : ℝ, 4 / 5 ≤ R ∧ (q = 0 → p ≠ 0) ∧ (r ^ 2 = 9 / 5 → q = -(R * p)) ∧
    P = m * p ∧ Q = m * q

lemma GC_step {r : ℝ} {P Q P1 Q1 : ℂ} (hr : 0 < r) (h1 : ((r : ℂ) * I) * P = Q1)
    (h2 : ((r : ℂ) * I) * Q = ((-(r : ℂ) ^ 2) ^ 2 + 28 / 5 * (-(r : ℂ) ^ 2) + 1) * Q1
      - (-(r : ℂ) ^ 2) ^ 2 * P1)
    (h : GC r P1 Q1) : GC r P Q := by
  obtain ⟨m, p, q, R, hR, hpq, hy, hP, hQ⟩ := h
  have hR0 : 0 < R := by linarith
  have hrc : (r : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') I_ne_zero
  refine ⟨m / (r * I), q, ((r ^ 2) ^ 2 - 28 / 5 * r ^ 2 + 1) * q - (r ^ 2) ^ 2 * p,
    146 / 25 - 81 / 25 / R, next_R hR, ?_, ?_, ?_, ?_⟩
  · intro h0 hq
    rw [hq, mul_zero, zero_sub, neg_eq_zero] at h0
    have : 0 < (r ^ 2) ^ 2 := by positivity
    exact hpq hq ((mul_eq_zero.1 h0).resolve_left this.ne')
  · intro h9
    have hp : p = -(q / R) := by rw [hy h9]; field_simp
    rw [h9, hp]
    field_simp
    ring
  · refine mul_left_cancel₀ hrc ?_
    have hm : (r : ℂ) * I * (m / (r * I)) = m := mul_div_cancel₀ _ hrc
    rw [h1, hQ, ← mul_assoc, hm]
  · refine mul_left_cancel₀ hrc ?_
    have hm : (r : ℂ) * I * (m / (r * I)) = m := mul_div_cancel₀ _ hrc
    rw [h2, hQ, hP, ← mul_assoc _ (m / _), hm]
    push_cast
    ring

lemma GC_end {r : ℝ} {P Q : ℂ} (hr : 0 < r)
    (hc : (-(r : ℂ) ^ 2 + 14 / 5 + r * I) * Q = (-(r : ℂ) ^ 2 + 9 / 5) * P) (h : GC r P Q) :
    P = 0 ∧ Q = 0 := by
  obtain ⟨m, p, q, R, hR, hpq, hy, hP, hQ⟩ := h
  have hR0 : 0 < R := by linarith
  suffices hm : m = 0 by exact ⟨by rw [hP, hm, zero_mul], by rw [hQ, hm, zero_mul]⟩
  by_contra hm
  have h1 : (((-r ^ 2 + 14 / 5) * q : ℝ) : ℂ) + ((r * q : ℝ) : ℂ) * I
      = (((-r ^ 2 + 9 / 5) * p : ℝ) : ℂ) := by
    refine mul_left_cancel₀ hm ?_
    push_cast
    rw [hP, hQ] at hc
    linear_combination hc
  have him := congrArg Complex.im h1
  have hre := congrArg Complex.re h1
  rw [add_im, ofReal_im, ofReal_im, Complex.im_ofReal_mul, I_im] at him
  rw [add_re, ofReal_re, ofReal_re, Complex.re_ofReal_mul, I_re] at hre
  have hq : q = 0 := by
    have : r * q = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have hp := hpq hq
  rw [hq] at hre
  have h9 : r ^ 2 = 9 / 5 := by
    have : (-r ^ 2 + 9 / 5) * p = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hp
    linarith
  have := hy h9
  rw [hq] at this
  have : R * p = 0 := by linarith
  exact (mul_eq_zero.1 this).elim hR0.ne' hp

/-! ### All steps together -/

lemma down {G : ℂ → ℂ → Prop} {P Q : ℕ → ℂ} : ∀ {L : ℕ}, G (P L) (Q L) →
    (∀ s < L, G (P (s + 1)) (Q (s + 1)) → G (P s) (Q s)) → G (P 0) (Q 0)
  | 0, h0, _ => h0
  | L + 1, h0, hs =>
    down (L := L) (hs L (Nat.lt_succ_self L) h0) fun s h => hs s (Nat.lt_succ_of_lt h)

/-- the chain equations have only the zero solution if `0 ≤ re l`, `0 ≤ im l`, `l ≠ 0` -/
theorem chain_zero {l : ℂ} (hre : 0 ≤ l.re) (him : 0 ≤ l.im) (hl : l ≠ 0) {L : ℕ} {P Q : ℕ → ℂ}
    (h0 : Q L = ((l ^ 2) ^ 2 + 28 / 5 * l ^ 2 + 1) * P L ∨ Q L = (l ^ 2 + 1) * P L)
    (h1 : ∀ s < L, l * P s = Q (s + 1))
    (h2 : ∀ s < L, l * Q s = ((l ^ 2) ^ 2 + 28 / 5 * l ^ 2 + 1) * Q (s + 1) - (l ^ 2) ^ 2 * P (s + 1))
    (hc : (l ^ 2 + 14 / 5 + l) * Q 0 = (l ^ 2 + 9 / 5) * P 0) :
    ∀ s ≤ L, P s = 0 ∧ Q s = 0 := by
  have start : P 0 = 0 ∧ Q 0 = 0 := by
    rcases him.lt_or_eq with hi | hi
    · rcases hre.lt_or_eq with hr | hr
      · -- not real
        have hz : 0 < (l ^ 2).im := by
          have : (l ^ 2).im = 2 * (l.re * l.im) := by rw [pow_two, mul_im]; ring
          rw [this]; positivity
        refine GA_end hz hi hc (down (G := GA (l ^ 2)) (L := L) ?_ fun s hs => GA_step hl hz (h1 s hs) (h2 s hs))
        rcases h0 with h | h <;> rw [h]
        · exact GA_start _ _ hz
        · exact GA_start' _ _
      · -- purely imaginary
        have hlr : l = (l.im : ℂ) * I := by
          apply Complex.ext <;> simp [← hr]
        generalize l.im = r at hi hlr
        subst hlr
        have hz : ((r : ℂ) * I) ^ 2 = -(r : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
        simp only [hz] at h0 h2 hc
        refine GC_end hi hc (down (G := GC r) (L := L) ?_ fun s hs => GC_step hi (h1 s hs) (h2 s hs))
        rcases h0 with h | h
        · refine ⟨P L, 1, (r ^ 2) ^ 2 - 28 / 5 * r ^ 2 + 1, 146 / 25, by norm_num, fun _ => one_ne_zero,
            fun h9 => by rw [h9]; norm_num, by simp, by rw [h]; push_cast; ring⟩
        · refine ⟨P L, 1, 1 - r ^ 2, 4 / 5, le_rfl, fun _ => one_ne_zero,
            fun h9 => by rw [h9]; norm_num, by simp, by rw [h]; push_cast; ring⟩
    · -- real
      have hlr : l = (l.re : ℂ) := by apply Complex.ext <;> simp [← hi]
      have hr : 0 < l.re := lt_of_le_of_ne hre fun h => hl (by rw [hlr, ← h]; simp)
      generalize l.re = r at hr hlr
      subst hlr
      refine GB_end hr hc (down (G := GB) (L := L) ?_ fun s hs => GB_step hr (h1 s hs) (h2 s hs))
      rcases h0 with h | h
      · exact ⟨(r ^ 2) ^ 2 + 28 / 5 * r ^ 2 + 1, by nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)], by rw [h]; push_cast; ring⟩
      · exact ⟨r ^ 2 + 1, by nlinarith [sq_nonneg r], by rw [h]; push_cast; ring⟩
  intro s
  induction s with
  | zero => exact fun _ => start
  | succ s ih =>
    intro hs
    obtain ⟨hp, hq⟩ := ih (by omega)
    have hQ : Q (s + 1) = 0 := by rw [← h1 s (by omega), hp, mul_zero]
    refine ⟨?_, hQ⟩
    have := h2 s (by omega)
    rw [hq, hQ, mul_zero, mul_zero, zero_sub, eq_comm, neg_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ hl))

end Cavers
