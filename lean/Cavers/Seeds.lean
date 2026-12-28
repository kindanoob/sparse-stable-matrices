import Cavers.Step
import Cavers.Minor

/-! # The two starting matrices of Theorem 2 -/
open Complex

namespace Cavers

/-- `P / Q` has positive real part (and `Q ≠ 0`) -/
def Quot (P Q : ℂ) : Prop := Q ≠ 0 ∧ 0 < (P / Q).re

lemma quot_ne {P Q : ℂ} (h : Quot P Q) : P ≠ 0 := by
  rintro rfl
  have := h.2
  simp at this

/-- one step of a continued fraction; it replaces Routh's stability test -/
lemma quot_step {P Q l : ℂ} (hl : 0 ≤ l.re) {c : ℝ} (hc : 0 < c) (h : Quot P Q) :
    Quot (l * P + c * Q) P := by
  have hP := quot_ne h
  refine ⟨hP, ?_⟩
  have e : (l * P + c * Q) / P = l + c * (P / Q)⁻¹ := by
    have := h.1
    field_simp
  rw [e, add_re, re_ofReal_mul, inv_re]
  have : 0 < normSq (P / Q) := normSq_pos.2 (div_ne_zero hP h.1)
  have := mul_pos hc (div_pos h.2 this)
  linarith

lemma quot_start {l : ℂ} (hl : 0 ≤ l.re) {c : ℝ} (hc : 0 < c) : Quot (l + c) 1 := by
  refine ⟨one_ne_zero, ?_⟩
  rw [div_one, add_re, ofReal_re]; linarith

/-- how to check the conditions `Good` when the response is `N / X` -/
lemma good_of {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {p q : ι} {s w W : ℝ}
    {N X : ℂ → ℂ} (hw : 0 < w) (hN : Continuous N) (hX : Continuous X)
    (hne : ∀ l : ℂ, 0 ≤ l.re → X l ≠ 0) (hstab : Stab A)
    (hsol : ∀ l u x, Inp A q l u x → X l * x p = N l * u)
    (hfar : ∀ ω : ℝ, W ≤ ω → ‖N (ω * I)‖ ≤ ‖X (ω * I)‖)
    (h0 : s * (N 0 / X 0).re < 0) (J : ℝ → ℝ)
    (hJ : ∀ ω : ℝ, s * ((N (ω * I)).im * (X (ω * I)).re - (N (ω * I)).re * (X (ω * I)).im) = J ω)
    (hd : ∃ δ, 0 < δ ∧ ∀ ω, 0 < ω → ω ≤ δ → J ω < 0) (h1 : 0 < J w) : Good A p q s w := by
  have hX' : ∀ ω : ℝ, X (ω * I) ≠ 0 := fun ω => hne _ (by simp)
  have hc : Continuous fun ω : ℝ => N (ω * I) / X (ω * I) :=
    Continuous.div (by fun_prop) (by fun_prop) hX'
  have him : ∀ ω : ℝ, s * (N (ω * I) / X (ω * I)).im = J ω / normSq (X (ω * I)) := by
    intro ω
    rw [← hJ ω, div_im]; ring
  refine ⟨hstab, fun ω => N (ω * I) / X (ω * I), hc.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := W)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max K 1, fun ω hω => ?_⟩
    rcases le_total ω W with h | h
    · exact (hK ω ⟨hω, h⟩).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [norm_div]
      exact div_le_one_of_le₀ (hfar ω h) (norm_nonneg _)
  · intro ω _ u x hx
    have := hsol _ u x hx
    rw [div_mul_eq_mul_div, eq_div_iff (hX' ω)]
    linear_combination this
  · simpa using h0
  · obtain ⟨δ, hδ, h⟩ := hd
    refine ⟨δ, hδ, fun ω a b => ?_⟩
    rw [him]
    exact div_neg_of_neg_of_pos (h ω a b) (normSq_pos.2 (hX' ω))
  · rw [him]
    exact div_pos h1 (normSq_pos.2 (hX' w))

/-! ### Five rows, eight entries -/

/-- the network of Diego, Marcon, Müller and Sharpe -/
noncomputable def A5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 1; 0, 0, 0, 1, -4/3; 0, 0, -7/3, -5/3, 0; -1, 0, 0, 0, 0]

noncomputable def X5 (l : ℂ) : ℂ := l ^ 5 + 5 / 3 * l ^ 4 + 7 / 3 * l ^ 3 + l ^ 2 + l / 3 + 1 / 9

lemma X5_ne (l : ℂ) (hl : 0 ≤ l.re) : X5 l ≠ 0 := by
  have h1 := quot_start hl (c := 5 / 3) (by norm_num)
  have h2 := quot_step hl (c := 26 / 15) (by norm_num) h1
  have h3 := quot_step hl (c := 29 / 65) (by norm_num) h2
  have h4 := quot_step hl (c := 5 / 1131) (by norm_num) h3
  have h5 := quot_ne (quot_step hl (c := 13 / 87) (by norm_num) h4)
  intro h
  apply h5
  rw [← h, X5]
  push_cast
  ring

lemma A5_rows {l u : ℂ} {x : Fin 5 → ℂ} (h : Inp A5 0 l u x) :
    l * x 0 = x 1 + u ∧ l * x 1 = x 2 + x 4 ∧ l * x 2 = x 3 - 4 / 3 * x 4 ∧
    l * x 3 = -(7 / 3) * x 2 - 5 / 3 * x 3 ∧ l * x 4 = -x 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp [A5, Fin.sum_univ_succ, Fin.succ_ne_zero] at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

lemma A5_stab : Stab A5 := by
  intro l hl x hx
  obtain ⟨e1, e2, e3, e4, e5⟩ := A5_rows (eqn_inp 0 hx)
  have c : ∀ {y : ℂ}, X5 l * y = 0 → y = 0 := fun h => (mul_eq_zero.1 h).resolve_left (X5_ne l hl)
  funext i
  fin_cases i <;> refine c ?_ <;> simp only [X5]
  · change _ * x 0 = 0
    linear_combination (l ^ 4 + 5*l ^ 3/3 + 7*l ^ 2/3) * e1 + (l ^ 3 + 5*l ^ 2/3 + 7*l/3) * e2 + (l ^ 2 + 5*l/3) * e3 + (l) * e4 + (l ^ 2 + l/3 + 1/9) * e5
  · change _ * x 1 = 0
    linear_combination (-l ^ 2 - l/3 - 1/9) * e1 + (l ^ 4 + 5*l ^ 3/3 + 7*l ^ 2/3) * e2 + (l ^ 3 + 5*l ^ 2/3) * e3 + (l ^ 2) * e4 + (l ^ 3 + l ^ 2/3 + l/9) * e5
  · change _ * x 2 = 0
    linear_combination (4*l ^ 2/3 + 20*l/9) * e1 + (4*l/3 + 20/9) * e2 + (l ^ 4 + 5*l ^ 3/3 + l + 5/3) * e3 + (l ^ 3 + 1) * e4 + (-4*l ^ 3/3 - 20*l ^ 2/9) * e5
  · change _ * x 3 = 0
    linear_combination (-28*l/9) * e1 + (-28/9) * e2 + (-7*l ^ 3/3 - 7/3) * e3 + (l ^ 4 + l - 4/3) * e4 + (28*l ^ 2/9) * e5
  · change _ * x 4 = 0
    linear_combination (-l ^ 3 - 5*l ^ 2/3 - 7*l/3) * e1 + (-l ^ 2 - 5*l/3 - 7/3) * e2 + (-l - 5/3) * e3 + (-1) * e4 + (l ^ 4 + 5*l ^ 3/3 + 7*l ^ 2/3) * e5

lemma X5_axis (ω : ℝ) : X5 (ω * I) = ((5 / 3 * ω ^ 4 - ω ^ 2 + 1 / 9 : ℝ) : ℂ)
    + ((ω ^ 5 - 7 / 3 * ω ^ 3 + ω / 3 : ℝ) : ℂ) * I := by
  have h2 : (I : ℂ) ^ 2 = -1 := I_sq
  rw [X5]
  push_cast
  linear_combination (((ω : ℂ) ^ 5 * I + 5 / 3 * ω ^ 4) * (I ^ 2 - 1) + 7 / 3 * (ω : ℂ) ^ 3 * I
    + ω ^ 2) * h2

lemma A5_good : Good A5 1 0 1 1 := by
  refine good_of (W := 10) (N := fun l => -l ^ 2 - l / 3 - 1 / 9) (X := X5) one_pos (by fun_prop)
    (by unfold X5; fun_prop) X5_ne A5_stab ?_ ?_ ?_
    (fun ω => ω ^ 3 * (-ω ^ 4 + 17 / 9 * ω ^ 2 - 7 / 27)) ?_ ⟨1 / 3, by norm_num, ?_⟩ (by norm_num)
  · intro l u x hx
    obtain ⟨e1, e2, e3, e4, e5⟩ := A5_rows hx
    rw [X5]
    linear_combination (-l ^ 2 - l/3 - 1/9) * e1 + (l ^ 4 + 5*l ^ 3/3 + 7*l ^ 2/3) * e2 + (l ^ 3 + 5*l ^ 2/3) * e3 + (l ^ 2) * e4 + (l ^ 3 + l ^ 2/3 + l/9) * e5
  · intro ω hω
    refine le_trans ?_ (abs_im_le_norm _)
    refine le_trans ?_ (le_abs_self _)
    have e : (X5 (ω * I)).im = ω ^ 5 - 7 / 3 * ω ^ 3 + ω / 3 := by
      rw [X5_axis, add_im, ofReal_im, im_ofReal_mul, I_im]; ring
    rw [e]
    have h : ‖-(ω * I : ℂ) ^ 2 - ω * I / 3 - 1 / 9‖ ≤ ω ^ 2 + ω / 3 + 1 / 9 := by
      have a : ‖(ω : ℂ)‖ = ω := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_neg, norm_pow, norm_mul, a, norm_I, mul_one]
      · rw [norm_div, norm_mul, a, norm_I, mul_one]; norm_num
      · norm_num
    refine h.trans ?_
    have h2 : 100 ≤ ω ^ 2 := by nlinarith
    have h3 : 1000 ≤ ω ^ 3 := by nlinarith
    have h4 : 100 * ω ^ 3 ≤ ω ^ 5 := by nlinarith
    have h5 : 10 * ω ^ 2 ≤ ω ^ 3 := by nlinarith
    nlinarith
  · norm_num [X5]
  · intro ω
    rw [X5_axis]
    have e : -(ω * I : ℂ) ^ 2 - ω * I / 3 - 1 / 9
        = ((ω ^ 2 - 1 / 9 : ℝ) : ℂ) + ((-ω / 3 : ℝ) : ℂ) * I := by
      have h2 : (I : ℂ) ^ 2 = -1 := I_sq
      push_cast
      linear_combination (-(ω : ℂ) ^ 2) * h2
    simp only [e, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
    ring
  · intro ω h1 h2
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have : ω ^ 2 ≤ 1 / 9 := by nlinarith
    nlinarith [sq_nonneg (ω ^ 2)]

lemma A5_minor : NegMinor A5 := by
  refine ⟨4, ![0, 1, 2, 4], by decide, ?_⟩
  simp [A5, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  try norm_num

/-! ### Seven rows, eleven entries -/

/-- the second starting matrix -/
def A7 : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 0, 121, 0, 0, 481, 0;
     0, -6, 0, 0, 1, 4, 0;
     0, 0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0;
     0, -25, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 1, 0, 0;
     0, 0, 0, -1, 0, 0, 0]

noncomputable def X7 (l : ℂ) : ℂ :=
  l ^ 7 + 6 * l ^ 6 + 25 * l ^ 5 + 100 * l ^ 4 + 121 * l ^ 3 + 245 * l ^ 2 + 139 * l + 75

lemma X7_ne (l : ℂ) (hl : 0 ≤ l.re) : X7 l ≠ 0 := by
  have h1 := quot_start hl (c := 6) (by norm_num)
  have h2 := quot_step hl (c := 25 / 3) (by norm_num) h1
  have h3 := quot_step hl (c := 1057 / 150) (by norm_num) h2
  have h4 := quot_step hl (c := 316017 / 52850) (by norm_num) h3
  have h5 := quot_step hl (c := 323725 / 231483) (by norm_num) h4
  have h6 := quot_step hl (c := 2760884 / 2835831) (by norm_num) h5
  have h7 := quot_ne (quot_step hl (c := 16425 / 12949) (by norm_num) h6)
  intro h
  apply h7
  rw [← h, X7]
  push_cast
  ring

lemma A7_rows {l u : ℂ} {x : Fin 7 → ℂ} (h : Inp A7 6 l u x) :
    l * x 0 = 121 * x 2 + 481 * x 5 ∧ l * x 1 = -6 * x 1 + x 4 + 4 * x 5 ∧ l * x 2 = x 6 ∧
    l * x 3 = x 0 ∧ l * x 4 = -25 * x 1 ∧ l * x 5 = -x 2 + x 4 ∧ l * x 6 = -x 3 + u := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  rw [Fin.sum_univ_seven] at h0 h1 h2 h3 h4 h5 h6
  simp [A7] at h0 h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6

lemma A7_stab : Stab A7 := by
  intro l hl x hx
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := A7_rows (eqn_inp 6 hx)
  have c : ∀ {y : ℂ}, X7 l * y = 0 → y = 0 := fun h => (mul_eq_zero.1 h).resolve_left (X7_ne l hl)
  funext i
  fin_cases i <;> refine c ?_ <;> simp only [X7]
  · change _ * x 0 = 0
    linear_combination (l ^ 6 + 6*l ^ 5 + 25*l ^ 4 + 100*l ^ 3) * e1 + (-12025*l ^ 3) * e2 + (121*l ^ 5 + 245*l ^ 4 + 139*l ^ 3 + 75*l ^ 2) * e3 + (-121*l ^ 3 - 245*l ^ 2 - 139*l - 75) * e4 + (481*l ^ 4 + 2886*l ^ 3) * e5 + (481*l ^ 5 + 2886*l ^ 4 + 12025*l ^ 3) * e6 + (121*l ^ 4 + 245*l ^ 3 + 139*l ^ 2 + 75*l) * e7
  · change _ * x 1 = 0
    linear_combination (4*l) * e1 + (l ^ 6 + 121*l ^ 2 - 481*l) * e2 + (-4*l ^ 4) * e3 + (4*l ^ 2) * e4 + (l ^ 5 + 4*l ^ 4 + 121*l + 3) * e5 + (4*l ^ 5 + 484*l) * e6 + (-4*l ^ 3) * e7
  · change _ * x 2 = 0
    linear_combination (-l ^ 3 - 6*l ^ 2 - 25*l - 100) * e1 + (12025) * e2 + (l ^ 6 + 6*l ^ 5 + 25*l ^ 4 + 100*l ^ 3) * e3 + (-l ^ 4 - 6*l ^ 3 - 25*l ^ 2 - 100*l) * e4 + (-481*l - 2886) * e5 + (-481*l ^ 2 - 2886*l - 12025) * e6 + (l ^ 5 + 6*l ^ 4 + 25*l ^ 3 + 100*l ^ 2) * e7
  · change _ * x 3 = 0
    linear_combination (l ^ 5 + 6*l ^ 4 + 25*l ^ 3 + 100*l ^ 2) * e1 + (-12025*l ^ 2) * e2 + (121*l ^ 4 + 245*l ^ 3 + 139*l ^ 2 + 75*l) * e3 + (l ^ 6 + 6*l ^ 5 + 25*l ^ 4 + 100*l ^ 3) * e4 + (481*l ^ 3 + 2886*l ^ 2) * e5 + (481*l ^ 4 + 2886*l ^ 3 + 12025*l ^ 2) * e6 + (121*l ^ 3 + 245*l ^ 2 + 139*l + 75) * e7
  · change _ * x 4 = 0
    linear_combination (-100) * e1 + (-25*l ^ 5 - 3025*l + 12025) * e2 + (100*l ^ 3) * e3 + (-100*l) * e4 + (l ^ 6 + 6*l ^ 5 + 121*l ^ 2 + 245*l - 2886) * e5 + (-100*l ^ 4 - 12100) * e6 + (100*l ^ 2) * e7
  · change _ * x 5 = 0
    linear_combination (l ^ 2 + 6*l + 25) * e1 + (-25*l ^ 4 - 3025) * e2 + (-l ^ 5 - 6*l ^ 4 - 25*l ^ 3) * e3 + (l ^ 3 + 6*l ^ 2 + 25*l) * e4 + (l ^ 5 + 6*l ^ 4 + 121*l + 726) * e5 + (l ^ 6 + 6*l ^ 5 + 25*l ^ 4 + 121*l ^ 2 + 726*l + 3025) * e6 + (-l ^ 4 - 6*l ^ 3 - 25*l ^ 2) * e7
  · change _ * x 6 = 0
    linear_combination (-l ^ 4 - 6*l ^ 3 - 25*l ^ 2 - 100*l) * e1 + (12025*l) * e2 + (-121*l ^ 3 - 245*l ^ 2 - 139*l - 75) * e3 + (-l ^ 5 - 6*l ^ 4 - 25*l ^ 3 - 100*l ^ 2) * e4 + (-481*l ^ 2 - 2886*l) * e5 + (-481*l ^ 3 - 2886*l ^ 2 - 12025*l) * e6 + (l ^ 6 + 6*l ^ 5 + 25*l ^ 4 + 100*l ^ 3) * e7

lemma X7_axis (ω : ℝ) : X7 (ω * I) = ((-6 * ω ^ 6 + 100 * ω ^ 4 - 245 * ω ^ 2 + 75 : ℝ) : ℂ)
    + ((-ω ^ 7 + 25 * ω ^ 5 - 121 * ω ^ 3 + 139 * ω : ℝ) : ℂ) * I := by
  have h2 : (I : ℂ) ^ 2 = -1 := I_sq
  rw [X7]
  push_cast
  linear_combination (((ω : ℂ) ^ 7 * I + 6 * ω ^ 6) * (I ^ 4 - I ^ 2 + 1)
    + (25 * (ω : ℂ) ^ 5 * I + 100 * ω ^ 4) * (I ^ 2 - 1) + 121 * (ω : ℂ) ^ 3 * I + 245 * ω ^ 2) * h2

set_option maxHeartbeats 1000000 in
lemma A7_good : Good A7 3 6 (-1) (Real.sqrt 3) := by
  have hw : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw0 : 0 < Real.sqrt 3 := by positivity
  refine good_of (W := 100) (N := fun l => 121 * l ^ 3 + 245 * l ^ 2 + 139 * l + 75) (X := X7) hw0
    (by fun_prop) (by unfold X7; fun_prop) X7_ne A7_stab ?_ ?_ ?_
    (fun ω => ω ^ 5 * (-481 * ω ^ 4 + 6734 * ω ^ 2 - 12025)) ?_ ⟨1, by norm_num, ?_⟩ ?_
  · intro l u x hx
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := A7_rows hx
    rw [X7]
    linear_combination (l ^ 5 + 6*l ^ 4 + 25*l ^ 3 + 100*l ^ 2) * e1 + (-12025*l ^ 2) * e2 + (121*l ^ 4 + 245*l ^ 3 + 139*l ^ 2 + 75*l) * e3 + (l ^ 6 + 6*l ^ 5 + 25*l ^ 4 + 100*l ^ 3) * e4 + (481*l ^ 3 + 2886*l ^ 2) * e5 + (481*l ^ 4 + 2886*l ^ 3 + 12025*l ^ 2) * e6 + (121*l ^ 3 + 245*l ^ 2 + 139*l + 75) * e7
  · intro ω hω
    refine le_trans ?_ (abs_im_le_norm _)
    refine le_trans ?_ (neg_le_abs _)
    have e : (X7 (ω * I)).im = -ω ^ 7 + 25 * ω ^ 5 - 121 * ω ^ 3 + 139 * ω := by
      rw [X7_axis, add_im, ofReal_im, im_ofReal_mul, I_im]; ring
    rw [e]
    have h : ‖121 * (ω * I : ℂ) ^ 3 + 245 * (ω * I) ^ 2 + 139 * (ω * I) + 75‖
        ≤ 121 * ω ^ 3 + 245 * ω ^ 2 + 139 * ω + 75 := by
      have a : ‖(ω : ℂ)‖ = ω := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [norm_mul, norm_pow, norm_mul, a, norm_I, mul_one]; norm_num
      · rw [norm_mul, norm_pow, norm_mul, a, norm_I, mul_one]; norm_num
      · rw [norm_mul, norm_mul, a, norm_I, mul_one]; norm_num
      · norm_num
    refine h.trans ?_
    have h0 : 0 ≤ ω := by linarith
    have h2 : 100 * ω ≤ ω ^ 2 := by nlinarith
    have h3 : 100 * ω ^ 2 ≤ ω ^ 3 := by nlinarith [sq_nonneg ω]
    have h4 : 100 * ω ^ 3 ≤ ω ^ 4 := by nlinarith [pow_nonneg h0 3]
    have h5 : 100 * ω ^ 4 ≤ ω ^ 5 := by nlinarith [pow_nonneg h0 4]
    have h6 : 100 * ω ^ 5 ≤ ω ^ 6 := by nlinarith [pow_nonneg h0 5]
    have h7 : 100 * ω ^ 6 ≤ ω ^ 7 := by nlinarith [pow_nonneg h0 6]
    linarith
  · norm_num [X7]
  · intro ω
    rw [X7_axis]
    have e : 121 * (ω * I : ℂ) ^ 3 + 245 * (ω * I) ^ 2 + 139 * (ω * I) + 75
        = ((75 - 245 * ω ^ 2 : ℝ) : ℂ) + ((139 * ω - 121 * ω ^ 3 : ℝ) : ℂ) * I := by
      have h2 : (I : ℂ) ^ 2 = -1 := I_sq
      push_cast
      linear_combination (121 * (ω : ℂ) ^ 3 * I + 245 * ω ^ 2) * h2
    simp only [e, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
    ring
  · intro ω h1 h2
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have : ω ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (ω ^ 2)]
  · have e : Real.sqrt 3 ^ 4 = 9 := by
      rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hw]; norm_num
    refine mul_pos (by positivity) ?_
    rw [e, hw]; norm_num

lemma A7_minor : NegMinor A7 := by
  refine ⟨5, ![2, 3, 5, 6, 0], by decide, ?_⟩
  have e : (-A7).submatrix ![2, 3, 5, 6, 0] ![2, 3, 5, 6, 0] =
      !![0, 0, 0, -1, 0; 0, 0, 0, 0, -1; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; -121, 0, -481, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A7]
  rw [e, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

end Cavers
