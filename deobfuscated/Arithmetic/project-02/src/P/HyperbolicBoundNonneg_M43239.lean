import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace complex_exponential_estimate

open scoped ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal)

theorem scaled_error_le_of_pow_le (X U V t : ℝ) (ht : 0 < t) (h_arg_12096 : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem trace_nsmul {n : ℕ} (v a : Space_1 n) (r : ℝ) :
    exi_114 v (r • a) = (r : ℂ) * exi_114 v a := by
  unfold exi_114
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem hyperbolic_bound_nonneg {n : ℕ} (v : Space_1 n) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem pairing_norm_sq_le_mul {n : ℕ} (v a : Space_1 n) : ‖exi_114 v a‖ ^ 2 ≤ exists_bounded_radical_certificate v * exists_bounded_radical_certificate a := by
  have h1 : ‖exi_114 v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold exi_114
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖exi_114 v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ exists_bounded_radical_certificate v * exists_bounded_radical_certificate a := h2

theorem re_mul_conj_le_norm_mul_norm (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end complex_exponential_estimate

theorem complex_exponential_estimate : siegel_generator_of_lift := by
  intro h_arg_6434 n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open complex_exponential_estimate in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have h_loc_19097 : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h_loc_7251 : ‖exi_114 v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖exi_114 v a‖ := by
    rw [w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.trace_nsmul, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * Hyperbolic_1.mem_weight_subgroup_of_block_diagonal ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with h_loc_18443
  set Λ := Hyperbolic_1.mem_weight_subgroup_of_block_diagonal ψ y a
  set lt := Hyperbolic_1.mem_weight_subgroup_of_block_diagonal τ y a
  set r := complex_directional_term τ y a
  set P := exi_114 v a
  refine ⟨fun hA hQ hP => ?_, fun hlt h_le_1118 => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with h_loc_22225
    have twisted_real_part_cosine_bound := w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.re_mul_conj_le_norm_mul_norm b r
    have h_loc_4251 : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : local_derivation_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold local_derivation_defect
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      ring
    have hD : Q * E ≤ local_derivation_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [h_loc_22225]; ring
      rw [e1]
      nlinarith
    have h_loc_3372 : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left h_loc_19097 (mul_nonneg h_loc_3372 hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.scaled_error_le_of_pow_le
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [h_loc_7251]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (local_derivation_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : local_derivation_defect τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold local_derivation_defect
      simp
      rfl
    have ha := w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.hyperbolic_bound_nonneg a
    have wed_100 := w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.hyperbolic_bound_nonneg v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic_1.exists_bounded_radical_certificate a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * Hyperbolic_1.exists_bounded_radical_certificate a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * Hyperbolic_1.exists_bounded_radical_certificate a * E) * (ε * Hyperbolic_1.exists_bounded_radical_certificate v * Real.exp (-f)) := by
      have hcs := w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.pairing_norm_sq_le_mul v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (Hyperbolic_1.exists_bounded_radical_certificate v * Hyperbolic_1.exists_bounded_radical_certificate a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Hyperbolic_1.exists_bounded_radical_certificate a * Hyperbolic_1.exists_bounded_radical_certificate v * E) * E := by ring
        _ ≤ (Hyperbolic_1.exists_bounded_radical_certificate a * Hyperbolic_1.exists_bounded_radical_certificate v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left h_le_1118 (by positivity)
        _ = (ε * Hyperbolic_1.exists_bounded_radical_certificate a * E) * (ε * Hyperbolic_1.exists_bounded_radical_certificate v * Real.exp (-f)) := by ring
    have h2 := w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.complex_exponential_estimate.scaled_error_le_of_pow_le
      (E * ‖P‖) (ε * Hyperbolic_1.exists_bounded_radical_certificate a * E) (ε * Hyperbolic_1.exists_bounded_radical_certificate v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [h_loc_7251, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic_1.exists_bounded_radical_certificate a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (Hyperbolic_1.exists_bounded_radical_certificate a * E) +
        ε * (Hyperbolic_1.exists_bounded_radical_certificate v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic_1.exists_bounded_radical_certificate a * E) +
        ε * Hyperbolic_1.exists_bounded_radical_certificate a * E + ε * Hyperbolic_1.exists_bounded_radical_certificate v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
