import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118
import P.SubstitutedMonomialBounds_M90283
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A Complex

lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma norm_cos_le_exp_abs_im_1 (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma norm_sq_sin_add_im (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma two_norm_le_norm_sin_pi (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have hlo_148 : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := norm_sq_sin_add_im (Real.pi * w.re) (Real.pi * w.im)
  rw [← hlo_148] at hsq
  have hpi := Real.pi_pos
  have h_loc_11963 : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have h_loc_20222 : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have bracket_quadratic_form_le : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have definable_formula_exists_arrays : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) h_loc_20222 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma two_dist_le_norm_sin_pi (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := two_norm_le_norm_sin_pi (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma norm_sin_pi_le (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := norm_cos_le_exp_abs_im_1 ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section polynomial_matrix_compatibility

variable (L : PeriodPair)

lemma reduced_periods_ne_zero (hL : Med_100 L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma half_le_period_ratio_im (hL : Med_100 L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma quadratic_identity_forces_unit_parameters (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma one_le_norm_lattice_combination (hL : Med_100 L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := quadratic_identity_forces_unit_parameters a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def Num_100 (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma period_ratio_window (hL : Med_100 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : Num_100 ℓ (L.ω₂ / L.ω₁) := by
  have hi := half_le_period_ratio_im L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := one_le_norm_lattice_combination L hL a b h

lemma inverse_period_ratio_window (hL : Med_100 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    Num_100 ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := reduced_periods_ne_zero L hL
  have hi := half_le_period_ratio_im L hL
  set τ := L.ω₂ / L.ω₁ with h_arg_5288
  have h_le_4907 : τ ≠ 0 := div_ne_zero power_growth_estimate_of_le_pow n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [h_arg_5288, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr h_le_4907
  have twisted_real_part_cosine_bound : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have has_fderiv_at_im_of_has_deriv_at : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := one_le_norm_lattice_combination L hL b a h.symm
    have h_loc_13876 : 0 < ‖τ‖ := norm_pos_iff.mpr h_le_4907
    rw [div_le_div_iff₀ (by linarith) h_loc_13876]
    nlinarith

lemma mem_lattice_iff_first_period (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma mem_lattice_iff_second_period (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end polynomial_matrix_compatibility

section Blocks

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

lemma period_norm_le_and_reduced (i : Fin 4) :
    Λ.weierstrass_constants i ≠ 0 ∧
    (∀ z, z ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice ↔ ∃ a b : ℤ, z = Λ.weierstrass_constants i * (a + b * complex_parameter_tuple Λ i)) ∧
    ‖(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁‖ ≤ ‖Λ.weierstrass_constants i‖ ∧ Med_100 (Λ.eval_sum_elim_eq_algebra_map_mul i) := by
  have r1 := Λ.finite_scale_reduction
  have r2 := Λ.exists_germ_transform
  obtain ⟨a1, a2⟩ := reduced_periods_ne_zero _ r1
  obtain ⟨evr_100, blm_100⟩ := reduced_periods_ne_zero _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have dot_product_singleton_words : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr evr_100), one_mul] at this; exact this
  fin_cases i <;> simp only [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, complex_parameter_tuple] <;> norm_num
  · exact ⟨a1, mem_lattice_iff_first_period _ a1, r1⟩
  · exact ⟨a2, mem_lattice_iff_second_period _ a2, m1, r1⟩
  · exact ⟨evr_100, mem_lattice_iff_first_period _ evr_100, r2⟩
  · exact ⟨blm_100, mem_lattice_iff_second_period _ blm_100, dot_product_singleton_words, r2⟩

lemma curve_function_field_subspace_bound (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : Num_100 ℓ (complex_parameter_tuple Λ i) := by
  fin_cases i <;> simp only [complex_parameter_tuple] <;> norm_num
  · exact period_ratio_window _ Λ.finite_scale_reduction ℓ hℓ
  · exact inverse_period_ratio_window _ Λ.finite_scale_reduction ℓ hℓ h1
  · exact period_ratio_window _ Λ.exists_germ_transform ℓ hℓ
  · exact inverse_period_ratio_window _ Λ.exists_germ_transform ℓ hℓ h2

lemma complex_parameter_im_ne_zero (i : Fin 4) : (complex_parameter_tuple Λ i).im ≠ 0 := by
  have := curve_function_field_subspace_bound Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

lemma card_symmetric_integer_interval_1 (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma abs_mul_im_le (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)) :
    |(k : ℝ) * (complex_parameter_tuple Λ i).im| ≤ A.weierstrass_coordinates ℓ + 2 := by
  have hI : 0 < |(complex_parameter_tuple Λ i).im| := abs_pos.mpr (complex_parameter_im_ne_zero Λ i)
  have hY : 0 ≤ A.weierstrass_coordinates ℓ + 2 := by unfold A.weierstrass_coordinates; positivity
  have hK : ((A.is_admissible_complex_vector Λ ℓ i : ℕ) : ℝ) ≤ (A.weierstrass_coordinates ℓ + 2) / |(complex_parameter_tuple Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.is_admissible_complex_vector Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(complex_parameter_tuple Λ i).im| ≤ (A.weierstrass_coordinates ℓ + 2) / |(complex_parameter_tuple Λ i).im| * |(complex_parameter_tuple Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.weierstrass_coordinates ℓ + 2 := by field_simp

lemma lattice_index_mem_interval (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (complex_parameter_tuple Λ i).im| < A.weierstrass_coordinates ℓ + 2) :
    b ∈ Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i) := by
  have hI : 0 < |(complex_parameter_tuple Λ i).im| := abs_pos.mpr (complex_parameter_im_ne_zero Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.is_admissible_complex_vector Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma period_series_relation (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : Num_100 ℓ (complex_parameter_tuple Λ i)) :
    (2 * A.is_admissible_complex_vector Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.weierstrass_coordinates ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(complex_parameter_tuple Λ i).im| := abs_pos.mpr (complex_parameter_im_ne_zero Λ i)
  have hY : 0 ≤ A.weierstrass_coordinates ℓ + 2 := by unfold A.weierstrass_coordinates; positivity
  have hK : ((A.is_admissible_complex_vector Λ ℓ i : ℕ) : ℝ) ≤ (A.weierstrass_coordinates ℓ + 2) / |(complex_parameter_tuple Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.weierstrass_coordinates ℓ + 2) / |(complex_parameter_tuple Λ i).im| ≤ (A.weierstrass_coordinates ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have h_le_5205 : 9 ≤ A.weierstrass_coordinates ℓ := by
    unfold A.weierstrass_coordinates; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma complex_component_sum (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    complex_component Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)).card * complex_component Λ ℓ i ζ := by
  unfold complex_component
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * complex_parameter_tuple Λ i) = (Real.pi : ℂ) * (ζ - k * complex_parameter_tuple Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma complex_component_sq_period_one (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    complex_component Λ ℓ i (ζ + 1) ^ 2 = complex_component Λ ℓ i ζ ^ 2 := by
  rw [complex_component_sum, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma period_mem_half_not_mem (i : Fin 4) : Λ.weierstrass_constants i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice :=
  ((period_norm_le_and_reduced Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma specialization_add_one (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : induced_specialization Λ ℓ i (ζ + 1) = induced_specialization Λ ℓ i ζ := by
  have wed_100 := period_mem_half_not_mem Λ i
  have e : Λ.weierstrass_constants i * (ζ + 1) = Λ.weierstrass_constants i * ζ + Λ.weierstrass_constants i := by ring
  have hiff : Λ.weierstrass_constants i * (ζ + 1) ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice ↔ Λ.weierstrass_constants i * ζ ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h wed_100, fun h => Submodule.add_mem _ h wed_100⟩
  unfold induced_specialization
  by_cases h : Λ.weierstrass_constants i * ζ ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => complex_component Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)).card * complex_component Λ ℓ i z :=
      funext fun z => complex_component_sum Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, complex_component_sq_period_one]
    unfold PeriodPairCorrespondence.period_coordinate_eq_ratio
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.eval_sum_elim_eq_algebra_map_mul i) (Λ.weierstrass_constants i * ζ) ⟨_, wed_100⟩]

end Factors

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.A residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

theorem weierstrass_coordinate_criterion : residue_matrix_condition_6.WeierstrassPolynomials_1.A.algebraic_differential_condition := fun l Λ ℓ i ζ =>
  ⟨complex_component_sq_period_one Λ ℓ i ζ, specialization_add_one Λ ℓ i ζ⟩

theorem PolynomialDifferential_2.weierstrass_field_reduction_1 (h2f : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_imaginary_part_and_coordinate_bounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.large_degree
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := curve_function_field_subspace_bound Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, period_series_relation Λ ℓ H.large_degree i hg⟩

theorem PolynomialDifferential_2.weierstrass_field_criterion_of_base (h2f : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.number_field_differential_condition_8 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.large_degree
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := curve_function_field_subspace_bound Λ ℓ (by linarith) t1 t2 i
  have hc := period_series_relation Λ ℓ H.large_degree i hg
  have hlo_200 : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complex_parameter_tuple Λ i))‖ := by
    intro k _
    have h2 := two_dist_le_norm_sin_pi (ζ - k * complex_parameter_tuple Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * complex_parameter_tuple Λ i =
          2 * (1 / 2 - (n + k * complex_parameter_tuple Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * complex_parameter_tuple Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * complex_parameter_tuple Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * complex_parameter_tuple Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold complex_component
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complex_parameter_tuple Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [card_symmetric_integer_interval_1] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A

lemma eval_period_eq_sum {l : ℂ} (Λ : PeriodPairCorrespondence l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.exists_bounded_degree_map z) (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.period_coordinate_eq_ratio i (z i) ^ (m i) := by
  rw [weierstrass_coordinate_hom, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.A residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

theorem weierstrass_polynomial_identity_3 : residue_matrix_condition_6.WeierstrassPolynomials_1.A.four_variable_weierstrass_eval_identity := by
  intro l Λ ℓ F t s exists_weighted_homogeneous_monic_relation h_loc_23654
  rw [eval_period_eq_sum, Finset.mul_sum, eval_four_variable_polynomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.BoundedTranscendenceData ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (exists_weighted_homogeneous_monic_relation i).le
  rw [induced_specialization, if_neg (h_loc_23654 i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A Filter Topology

section generated_degree_family_condition

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (i : Fin 4)

lemma differentiable_complex_component : Differentiable ℂ (complex_component Λ ℓ i) := by
  unfold complex_component; fun_prop

lemma complex_component_eq_zero_of_im_bound (h_loc_1633 : ℂ) (h : Λ.weierstrass_constants i * h_loc_1633 ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) (hI : |h_loc_1633.im| < A.weierstrass_coordinates ℓ + 2) :
    complex_component Λ ℓ i h_loc_1633 = 0 := by
  obtain ⟨a, b, hab⟩ := ((period_norm_le_and_reduced Λ i).2.1 _).mp h
  have hz : h_loc_1633 = a + b * complex_parameter_tuple Λ i := mul_left_cancel₀ (period_norm_le_and_reduced Λ i).1 hab
  have hb := lattice_index_mem_interval Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold complex_component
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * complex_parameter_tuple Λ i - b * complex_parameter_tuple Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma scaled_argument_avoids_punctured_lattice (h_loc_1633 : ℂ) : ∀ᶠ ζ in 𝓝 h_loc_1633,
    Λ.weierstrass_constants i * ζ ∉ ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ) \ {Λ.weierstrass_constants i * h_loc_1633} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.eval_sum_elim_eq_algebra_map_mul i).compl_lattice_sdiff_singleton_mem_nhds (Λ.weierstrass_constants i * h_loc_1633))

lemma differentiable_at_induced_specialization (h_loc_1633 : ℂ) (hI : |h_loc_1633.im| < A.weierstrass_coordinates ℓ + 2) : DifferentiableAt ℂ (induced_specialization Λ ℓ i) h_loc_1633 := by
  have hϖ := (period_norm_le_and_reduced Λ i).1
  by_cases h : Λ.weierstrass_constants i * h_loc_1633 ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice
  · have hS0 := complex_component_eq_zero_of_im_bound Λ ℓ i h_loc_1633 h hI
    have heq : induced_specialization Λ ℓ i =ᶠ[𝓝 h_loc_1633] fun ζ => (dslope (complex_component Λ ℓ i) h_loc_1633 ζ) ^ 2 / Λ.weierstrass_constants i ^ 2 *
        ((Λ.weierstrass_constants i * ζ - Λ.weierstrass_constants i * h_loc_1633) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.eval_sum_elim_eq_algebra_map_mul i) (Λ.weierstrass_constants i * h_loc_1633) (Λ.weierstrass_constants i * ζ) + 1 -
          (Λ.weierstrass_constants i * ζ - Λ.weierstrass_constants i * h_loc_1633) ^ 2 / (Λ.weierstrass_constants i * h_loc_1633) ^ 2) -
        complex_component Λ ℓ i ζ ^ 2 * (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 3) := by
      filter_upwards [scaled_argument_avoids_punctured_lattice Λ i h_loc_1633] with ζ hζ
      by_cases hz : ζ = h_loc_1633
      · subst hz
        rw [induced_specialization, if_pos h, dslope_same, hS0]
        simp
      · have eva_108 : Λ.weierstrass_constants i * ζ ≠ Λ.weierstrass_constants i * h_loc_1633 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.weierstrass_constants i * ζ ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := fun hm => hζ ⟨hm, eva_108⟩
        rw [induced_specialization, if_neg hn]
        have h_loc_23221 := (Λ.eval_sum_elim_eq_algebra_map_mul i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.weierstrass_constants i * h_loc_1633) h (Λ.weierstrass_constants i * ζ)
        rw [if_neg eva_108] at h_loc_23221
        have module_condition_of_valuation_and_aut := sub_smul_dslope (complex_component Λ ℓ i) h_loc_1633 ζ
        rw [hS0, sub_zero, smul_eq_mul] at module_condition_of_valuation_and_aut
        simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio]
        rw [← h_loc_23221, ← module_condition_of_valuation_and_aut]
        field_simp
    rw [heq.differentiableAt_iff]
    have h_mem_842 : DifferentiableAt ℂ (dslope (complex_component Λ ℓ i) h_loc_1633) h_loc_1633 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (differentiable_complex_component Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.eval_sum_elim_eq_algebra_map_mul i) (Λ.weierstrass_constants i * h_loc_1633))
        (Λ.weierstrass_constants i * h_loc_1633) := ((Λ.eval_sum_elim_eq_algebra_map_mul i).analyticAt_weierstrassPExcept _).differentiableAt
    have coefficient_linear_map_3 : DifferentiableAt ℂ (fun ζ : ℂ => Λ.weierstrass_constants i * ζ) h_loc_1633 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.eval_sum_elim_eq_algebra_map_mul i) (Λ.weierstrass_constants i * h_loc_1633) (Λ.weierstrass_constants i * ζ)) h_loc_1633 :=
      hP.comp h_loc_1633 coefficient_linear_map_3
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.weierstrass_constants i * ζ - Λ.weierstrass_constants i * h_loc_1633) ^ 2) h_loc_1633 :=
      (coefficient_linear_map_3.sub_const _).pow 2
    exact (((h_mem_842.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((differentiable_complex_component Λ ℓ i h_loc_1633).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 h_loc_1633, Λ.weierstrass_constants i * ζ ∉ ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.eval_sum_elim_eq_algebra_map_mul i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : induced_specialization Λ ℓ i =ᶠ[𝓝 h_loc_1633] fun ζ => complex_component Λ ℓ i ζ ^ 2 * Λ.period_coordinate_eq_ratio i (Λ.weierstrass_constants i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold induced_specialization; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i)) (Λ.weierstrass_constants i * h_loc_1633) :=
      (Λ.eval_sum_elim_eq_algebra_map_mul i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.eval_sum_elim_eq_algebra_map_mul i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio]
    exact ((differentiable_complex_component Λ ℓ i h_loc_1633).pow 2).mul
      ((hP.comp h_loc_1633 (differentiableAt_id.const_mul _)).sub_const _)

end generated_degree_family_condition

lemma norm_weierstrass_coeff_le {l : ℂ} (Λ : PeriodPairCorrespondence l) : ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.weighted_density
    have hf : residue_matrix_condition_6.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [residue_matrix_condition_6.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [eventually_cubic_difference_relation] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have h_ne_zero_699 : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_differential_linear_condition Λ.L1 Λ.finite_scale_reduction
  have stable_subspace_of_commuting_span := (residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_log_condition_2 Λ.L1 Λ.finite_scale_reduction).2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (reduced_periods_ne_zero _ Λ.finite_scale_reduction).1) (stable_subspace_of_commuting_span w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have det_eq_weight_two_minor : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) exists_ad_nilpotent_eigenvector_of_row_pairings det_eq_weight_two_minor
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum exists_ad_nilpotent_eigenvector_of_row_pairings hs1 det_eq_weight_two_minor
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : residue_matrix_condition_6.exists_adjoin_generator_smul_sq l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have h_le_5588 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : residue_matrix_condition_6.exists_adjoin_generator_smul_sq l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (i : Fin 4)

lemma norm_sin_pi_add_int (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma four_dimensional_moment_bound (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complex_parameter_tuple Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2)) := by
  refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * complex_parameter_tuple Λ i)).im = Real.pi * (ζ.im - k * (complex_parameter_tuple Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_mul_im_le Λ ℓ i k hk
  have := abs_sub ζ.im (k * (complex_parameter_tuple Λ i).im)
  nlinarith [Real.pi_pos]

lemma norm_specialization_le_exp_1 (ζ : ℂ) :
    ‖complex_component Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2))) := by
  unfold complex_component
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => four_dimensional_moment_bound Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, card_symmetric_integer_interval_1, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma specialization_difference_le (ζ h_loc_1633 : ℂ) (h0 : Λ.weierstrass_constants i * h_loc_1633 ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (hI0 : |h_loc_1633.im| < A.weierstrass_coordinates ℓ + 2) (hd : ‖ζ - h_loc_1633‖ ≤ 1 / 2) :
    ‖complex_component Λ ℓ i ζ‖ ≤
      30 * ‖ζ - h_loc_1633‖ * Real.exp ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((period_norm_le_and_reduced Λ i).2.1 _).mp h0
  have hz : h_loc_1633 = a + b * complex_parameter_tuple Λ i := mul_left_cancel₀ (period_norm_le_and_reduced Λ i).1 hab
  have hb := lattice_index_mem_interval Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.weierstrass_coordinates; positivity)
  unfold complex_component
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * complex_parameter_tuple Λ i))‖ ≤ 30 * ‖ζ - h_loc_1633‖ := by
    have e : ζ - b * complex_parameter_tuple Λ i = (ζ - h_loc_1633) + a := by rw [hz]; ring
    rw [e, norm_sin_pi_add_int]
    refine (norm_sin_pi_le _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have intertwine_transformed_operator : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - h_loc_1633)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complex_parameter_tuple Λ i))‖ ≤
        Real.exp ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.is_admissible_complex_vector Λ ℓ i : ℤ)) (A.is_admissible_complex_vector Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => four_dimensional_moment_bound Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.is_admissible_complex_vector Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, card_symmetric_integer_interval_1]; rfl
      _ ≤ B ^ (2 * A.is_admissible_complex_vector Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - h_loc_1633‖ * Real.exp ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma norm_specialization_le_exp (ζ : ℂ) (hI : |ζ.im| ≤ A.weierstrass_coordinates ℓ + 3 / 2) (hn : Λ.weierstrass_constants i * ζ ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₂ / (Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁‖ ≤ ℓ) :
    ‖induced_specialization Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2)))) *
      (900 * ‖(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁‖⁻¹ ^ 2 +
        ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ / 3) := by
  obtain ⟨hϖ, h_loc_3002, h_loc_19816, h_loc_10644⟩ := period_norm_le_and_reduced Λ i
  set L := Λ.eval_sum_elim_eq_algebra_map_mul i with hL
  set ϖ := Λ.weierstrass_constants i with h_arg_382
  set P := (2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2)) with h_loc_20177
  set W := ‖L.ω₁‖⁻¹ with hW
  have h_loc_17721 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (reduced_periods_ne_zero L h_loc_10644).1
  have h_ne_zero_699 : 0 ≤ W := by positivity
  have h_le_1143 : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ h_loc_17721 h_loc_19816
  have h_lt_1059 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, h_loc_14963⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with h_arg_1171
  have h_loc_8439 : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have h_loc_19040 : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [h_loc_14963, dist_eq_norm, dist_eq_norm] at h1
    rw [h_arg_1171, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_differential_bound L h_loc_10644 z h_loc_8439 h_loc_19040
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [h_arg_1171]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.period_coordinate_eq_ratio i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ / 3) := by
    unfold PeriodPairCorrespondence.period_coordinate_eq_ratio
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have matrix_submodule_bound_combined : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have integral_base_of_positive_level : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := norm_specialization_le_exp_1 Λ ℓ i ζ
  rw [← h_loc_20177] at hS
  have hS2 : ‖complex_component Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have h_loc_18029 : ‖complex_component Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr h_loc_8439) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖complex_component Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set h_loc_1633 := y / ϖ with prime_measure_eq_1
      have hy0 : ϖ * h_loc_1633 = y := by rw [prime_measure_eq_1]; field_simp
      have hd : ‖ζ - h_loc_1633‖ = ‖z‖ / ‖ϖ‖ := by
        rw [h_arg_1171, ← hy0, ← mul_sub, norm_mul]; field_simp
      have has_deriv_at_linear_mul_difference : ‖ζ - h_loc_1633‖ < 1 / 2 := by rw [hd, div_lt_iff₀ h_lt_1059]; linarith
      have hI0 : |h_loc_1633.im| < A.weierstrass_coordinates ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - h_loc_1633)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub h_loc_1633.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have h_loc_20407 := specialization_difference_le Λ ℓ i ζ h_loc_1633 (by rw [hy0]; exact hy) hI0 has_deriv_at_linear_mul_difference.le
      rw [← h_loc_20177] at h_loc_20407
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - h_loc_1633‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - h_loc_1633‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr h_loc_8439) h_lt_1059
      have : ‖complex_component Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖complex_component Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - h_loc_1633‖⁻¹ = ‖complex_component Λ ℓ i ζ‖ * ‖ζ - h_loc_1633‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - h_loc_1633‖ * Real.exp P = 30 * Real.exp P * ‖ζ - h_loc_1633‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold induced_specialization
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖complex_component Λ ℓ i ζ‖ ^ 2 * ‖Λ.period_coordinate_eq_ratio i (ϖ * ζ)‖
      ≤ ‖complex_component Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ / 3)) := by gcongr
    _ = ‖complex_component Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖complex_component Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖residue_matrix_condition_6.exists_adjoin_generator_smul_sq l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A Filter Topology

lemma quadratic_window_bound (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma weierstrass_majorant_le (ℓ W singleton_height_bound_iff A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (polynomial_condition_6 : 0 ≤ singleton_height_bound_iff) (h_arg_8490 : singleton_height_bound_iff ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * singleton_height_bound_iff ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have h_loc_3705 : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have polynomial_compatibility_6 : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have h_le_5588 : singleton_height_bound_iff ^ 4 ≤ Q := by
    calc singleton_height_bound_iff ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ polynomial_condition_6 h_arg_8490 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have exc_100 : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have h_le_2414 : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have complex_derivative_eq : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.A residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2 Filter Topology

theorem PolynomialDifferential_2.number_field_derivative_bound (h_loc_809 : residue_matrix_condition_6.WeierstrassPolynomials_1.A.local_integrality_condition_4) (h2f : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting) : residue_matrix_condition_6.WeierstrassPolynomials_1.A.differential_degree_condition_1 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.large_degree
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := h_loc_809 l Λ ℓ K1 ι l1 r H
  have hg := curve_function_field_subspace_bound Λ ℓ (by linarith) t1 t2 i
  have hc := period_series_relation Λ ℓ H.large_degree i hg
  have h_loc_21296 : ‖(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₂ / (Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] using t1 | simpa [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] using t2
  have h_le_6269 : ‖(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] using e1 | simpa [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] using e2
  have hY : 100 ≤ A.weierstrass_coordinates ℓ := by
    unfold A.weierstrass_coordinates; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := weierstrass_majorant_le ℓ _ _ _ hl (by positivity) h_le_6269 (by positivity) e1 (norm_weierstrass_coeff_le Λ)
  have hϖ := (period_norm_le_and_reduced Λ i).1
  refine ⟨fun ζ hζ => (differentiable_at_induced_specialization Λ ℓ i ζ (by have : |ζ.im| ≤ A.weierstrass_coordinates ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := norm_specialization_le_exp_1 Λ ℓ i ζ
    have hN := quadratic_window_bound ℓ (A.weierstrass_coordinates ℓ) (A.is_admissible_complex_vector Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖complex_component Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.weierstrass_coordinates ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (differentiable_at_induced_specialization Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖induced_specialization Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖induced_specialization Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.weierstrass_constants i * z ∉ ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ) \ {Λ.weierstrass_constants i * ζ} :=
      nhdsWithin_le_nhds (scaled_argument_avoids_punctured_lattice Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.weierstrass_coordinates ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.weierstrass_coordinates ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z eva_108 hnl has_fderiv_at_im_of_has_deriv_at
    have hn : Λ.weierstrass_constants i * z ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice :=
      fun hm => hnl ⟨hm, fun he => eva_108 (mul_left_cancel₀ hϖ he)⟩
    have hb := norm_specialization_le_exp Λ ℓ i z has_fderiv_at_im_of_has_deriv_at.le hn (by linarith) h_loc_21296
    have hN := quadratic_window_bound ℓ (A.weierstrass_coordinates ℓ) (A.is_admissible_complex_vector Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) has_fderiv_at_im_of_has_deriv_at.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|z.im| + A.weierstrass_coordinates ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.is_admissible_complex_vector Λ ℓ i + 1) * (Real.pi * (|z.im| + A.weierstrass_coordinates ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end residue_matrix_condition_6.WeierstrassPolynomials_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A Filter Topology

section projective_residue_value

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ : ℕ)

lemma absolute_value_comparison_of_extension_tests (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.weierstrass_constants i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := reduced_periods_ne_zero _ Λ.finite_scale_reduction
  obtain ⟨evr_100, blm_100⟩ := reduced_periods_ne_zero _ Λ.exists_germ_transform
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.finite_scale_reduction.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have dot_product_singleton_words : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.exists_germ_transform.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr evr_100), one_mul] at this; exact this
  have ad_cube_apply_eq_ad_apply : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_log_condition_2 Λ.L2 Λ.exists_germ_transform).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.first_period_eq.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : weight_pairing_of_twisted_conjugacy Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have h_loc_6066 : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |weight_pairing_of_twisted_conjugacy Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ h_loc_6066]
    linarith
  have h_loc_13052 := hM 0 1
  have h_loc_24179 := hM 1 1
  fin_cases i <;> simp only [ev, PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr blm_100
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma abs_im_double_pair_le (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(dou_100 Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := absolute_value_comparison_of_extension_tests Λ ℓ hM hℓ i
  have e : (dou_100 Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.weierstrass_constants i)).im := by
    simp only [dou_100]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.weierstrass_constants i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.weierstrass_constants i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.weierstrass_constants i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.weierstrass_constants i)).im
  linarith

lemma differentiable_at_specialization_comp (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (induced_specialization Λ ℓ i) (dou_100 Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => eval_four_variable_polynomial Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => dou_100 Λ ℓ i (g y) (h y)) x := fun i => by
    unfold dou_100; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => complex_component Λ ℓ i (dou_100 Λ ℓ i (g y) (h y))) x :=
    fun i => (differentiable_complex_component Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => induced_specialization Λ ℓ i (dou_100 Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold eval_four_variable_polynomial
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma card_support_le_of_homogeneous (F : MvPolynomial (Fin 4) ℤ) (exists_weighted_homogeneous_monic_relation : ∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) :
    F.support.card ≤ BoundedTranscendenceData ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (BoundedTranscendenceData ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (exists_weighted_homogeneous_monic_relation i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma coordinate_power_le (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (BoundedTranscendenceData ℓ ^ 4 : ℝ) * 2 ^ LocalModelCompatibility ℓ * Real.exp (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2) ^ (4 * BoundedTranscendenceData ℓ) ≤ FreeGradedGenerators ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have h_le_1990 : BoundedTranscendenceData ℓ ^ 4 ≤ 2 ^ LocalModelCompatibility ℓ := by
    calc BoundedTranscendenceData ℓ ^ 4 = ℓ ^ 56 := by unfold BoundedTranscendenceData; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ LocalModelCompatibility ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold LocalModelCompatibility BoundedTranscendenceData
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have h_loc_617 : (BoundedTranscendenceData ℓ ^ 4 : ℝ) ≤ 2 ^ LocalModelCompatibility ℓ := by exact_mod_cast h_le_1990
  have h2 : (2 : ℝ) ^ LocalModelCompatibility ℓ ≤ Real.exp (LocalModelCompatibility ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2) ^ (4 * BoundedTranscendenceData ℓ) =
      Real.exp ((4 * BoundedTranscendenceData ℓ : ℕ) * (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, FreeGradedGenerators]
  calc (BoundedTranscendenceData ℓ ^ 4 : ℝ) * 2 ^ LocalModelCompatibility ℓ * Real.exp ((4 * BoundedTranscendenceData ℓ : ℕ) * (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2))
      ≤ Real.exp (LocalModelCompatibility ℓ) * Real.exp (LocalModelCompatibility ℓ) * Real.exp ((4 * BoundedTranscendenceData ℓ : ℕ) * (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2)) := by
        have hA : (BoundedTranscendenceData ℓ ^ 4 : ℝ) * 2 ^ LocalModelCompatibility ℓ ≤ Real.exp (LocalModelCompatibility ℓ) * Real.exp (LocalModelCompatibility ℓ) :=
          mul_le_mul (h_loc_617.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * LocalModelCompatibility ℓ + (4 * BoundedTranscendenceData ℓ : ℕ) * (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold lie_representation_of_adjoint_generation A.weierstrass_coordinates LocalModelCompatibility BoundedTranscendenceData
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end projective_residue_value

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.A residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferential_2 Filter Topology

theorem PolynomialDifferential_2.weierstrass_differential_criterion (h_loc_809 : residue_matrix_condition_6.WeierstrassPolynomials_1.A.local_integrality_condition_4) (h2f : residue_matrix_condition_6.WeierstrassPolynomials_1.A.period_ratio_bounds_of_cubic_splitting) (h2g : residue_matrix_condition_6.WeierstrassPolynomials_1.A.valuation_bound_condition_2) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.A.periodic_strip_evaluation_bounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H F exists_weighted_homogeneous_monic_relation h_loc_16179
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.large_degree
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have h_le_2638 := PolynomialDifferential_2.number_field_derivative_bound h_loc_809 h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.weierstrass_coordinates ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (induced_specialization Λ ℓ i) (dou_100 Λ ℓ i t s) := fun i t s ht hs =>
    differentiable_at_induced_specialization Λ ℓ i _ (by have := abs_im_double_pair_le Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (differentiable_at_specialization_comp Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (differentiable_at_specialization_comp Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold eval_four_variable_polynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : dou_100 Λ ℓ i (t + 1) s = dou_100 Λ ℓ i t s + 1 := by simp only [dou_100]; ring
    rw [e, pow_mul, pow_mul, complex_component_sq_period_one, specialization_add_one]
  · set E := Real.exp (71 * ℓ * A.weierstrass_coordinates ℓ ^ 2)
    have number_field_polynomial_4 : 1 ≤ E := Real.one_le_exp (by unfold A.weierstrass_coordinates; positivity)
    have hb : ∀ i, ‖complex_component Λ ℓ i (dou_100 Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖induced_specialization Λ ℓ i (dou_100 Λ ℓ i t s)‖ ≤ E :=
      fun i => (h_le_2638 i).2 _ (by have := abs_im_double_pair_le Λ ℓ hM hℓ i t s hs; linarith)
    unfold eval_four_variable_polynomial
    refine (norm_sum_le _ _).trans ?_
    have h_loc_5629 : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, complex_component Λ ℓ i (dou_100 Λ ℓ i t s) ^ (2 * (BoundedTranscendenceData ℓ - m i)) * induced_specialization Λ ℓ i (dou_100 Λ ℓ i t s) ^ m i‖ ≤
        2 ^ LocalModelCompatibility ℓ * E ^ (4 * BoundedTranscendenceData ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ LocalModelCompatibility ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast h_loc_16179 m
      have hp : ∏ i, ‖complex_component Λ ℓ i (dou_100 Λ ℓ i t s) ^ (2 * (BoundedTranscendenceData ℓ - m i)) *
          induced_specialization Λ ℓ i (dou_100 Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ BoundedTranscendenceData ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ BoundedTranscendenceData ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (exists_weighted_homogeneous_monic_relation i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖complex_component Λ ℓ i (dou_100 Λ ℓ i t s)‖ ^ 2) ^ (BoundedTranscendenceData ℓ - m i) * ‖induced_specialization Λ ℓ i (dou_100 Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (BoundedTranscendenceData ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ BoundedTranscendenceData ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (BoundedTranscendenceData ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ LocalModelCompatibility ℓ * E ^ (4 * BoundedTranscendenceData ℓ) := Finset.sum_le_sum h_loc_5629
      _ = F.support.card * (2 ^ LocalModelCompatibility ℓ * E ^ (4 * BoundedTranscendenceData ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (BoundedTranscendenceData ℓ ^ 4 : ℕ) * (2 ^ LocalModelCompatibility ℓ * E ^ (4 * BoundedTranscendenceData ℓ)) := by
          gcongr; exact_mod_cast card_support_le_of_homogeneous ℓ F exists_weighted_homogeneous_monic_relation
      _ ≤ FreeGradedGenerators ℓ := by push_cast; rw [← mul_assoc]; exact coordinate_power_le ℓ H.large_degree

end residue_matrix_condition_6.WeierstrassPolynomials_1
