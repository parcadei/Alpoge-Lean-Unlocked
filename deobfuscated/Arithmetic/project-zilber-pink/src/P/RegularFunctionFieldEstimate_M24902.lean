import P.ProjectionEqOfBracketEqZero_M82182
import P.EventuallyReduceMulSpanPow_M39763

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.X
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)
theorem polynomial_filtration_bound_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e c₁ c₂ c₃ h_loc_8047 : ℕ} {c₄ : ℝ} (_ : e ≤ valuation_filtration_piece) (_ : c₁ ≤ valuation_filtration_piece) (_ : c₂ ≤ valuation_filtration_piece) (_ : c₃ ≤ valuation_filtration_piece) (s : |c₄| ≤ valuation_filtration_piece) (_ : h_loc_8047 ≤ valuation_filtration_piece) :
    PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 30 valuation_filtration_piece) fun x => def_100 (evr_100 e ((x + 2) ^ c₁ + x)) (blm_100 c₂ c₃ h_loc_8047 ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 3 valuation_filtration_piece) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show PolynomialMethods.polynomial_differential_condition_11.Int_100 _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide), fun _ => rfl⟩
  simp only [e, evr_100, blm_100, def_100]
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact hy.mono (PolynomialMethods.NumberFieldPolynomials_5.level_bound_mono (by decide)) | exact PolynomialMethods.polynomial_differential_condition_11.thi_100 definable_vector_combination s | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)
end finite_scale_index.polynomial_differential_condition_15.H.X
namespace finite_scale_index.polynomial_differential_condition_15.H.X
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)
theorem regular_function_field_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization) (has_deriv_at_linear_exp_action : derivation_with_prescribed_basis_values) {n : ℕ} (h0 : n ≤ valuation_filtration_piece) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ valuation_filtration_piece ∧ PolynomialListBounds e c) (rk : ∃ c ≤ valuation_filtration_piece, FinitelyGeneratedRelAlgClosedBase c)
    (definable_coordinate_bounds : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_derivative_condition => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ valuation_filtration_piece, CentralFixedElement e c) (affine_lie_morphism_of_torsion_fixed : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : H.valuation_cover_condition_1 => h n) c) :
    ∃ c ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : nonsingular_matrix_subspace_bound => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨h_loc_8047, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, affine_lie_morphism_of_torsion_fixed⟩ := affine_lie_morphism_of_torsion_fixed
  obtain ⟨c₂, s₂, definable_coordinate_bounds⟩ := definable_coordinate_bounds
  replace rk := fun D => rk D
  replace affine_lie_morphism_of_torsion_fixed := fun D => affine_lie_morphism_of_torsion_fixed D
  replace definable_coordinate_bounds := fun D => definable_coordinate_bounds D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ PolynomialMethods.A 30 valuation_filtration_piece, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |def_100 (evr_100 e ((x + 2) ^ c₁ + x)) (blm_100 c₂ (c₃ e) h_loc_8047 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound s₁, polynomial_filtration_bound_1 definable_vector_combination (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam h_loc_24045 B L ν hn hn' hM hM' constantZero_1 h_loc_19327 h_loc_2383 E E' la la' => ?_⟩
  have en : differential_anticommutes_with_action D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 definable_vector_combination
  obtain ⟨h1, h2⟩ := hc (differential_anticommutes_with_action D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := affine_lie_morphism_of_torsion_fixed D r M w z Δ hn hM E β lam B constantZero_1 (bounded_basis_of_large_gap la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := affine_lie_morphism_of_torsion_fixed D' r' M' w' z' Δ hn' hM' E' β' h_loc_24045 B constantZero_1 (bounded_basis_of_large_gap la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex valuation_criterion_of_auxiliary_hypotheses la.1
  obtain ⟨h_loc_14641, k'⟩ := ex valuation_criterion_of_auxiliary_hypotheses la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have padic_field_derivation : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have projection_eq_of_bracket_eq_zero : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have distinguished_value_2 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_loc_9460 : base_point_free_map_condition Y (L * ν) := ⟨p0.trans h_le_4472, p1.trans_le (Real.exp_le_exp.2 h_le_4472)⟩
  have h_loc_14151 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans mixed_anticommutator_eq_scaled_delta) (l'.d0.2.2.trans mixed_anticommutator_eq_scaled_delta))
  have period_form_pairing := distinguished_value_2 (le_self_add.trans E.pos.2.2.2.2)
  have h_loc_8046 := distinguished_value_2 (le_self_add.trans E'.pos.2.2.2.2)
  have h_loc_15686 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left period_form_pairing a.cast_nonneg)
  have x1 : base_point_free_map_condition (evr_100 (differential_anticommutes_with_action D) Y) _ := ((h_loc_9460.le (Nat.le_mul_of_pos_left ν h_loc_19327)).mul ((base_point_free_map_condition.factorial_mem_prime_of_log_norm_bound h_loc_14151).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (distinguished_value_2 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_loc_15686 _)
  have deformed_anticommutator : base_point_free_map_condition (blm_100 c₂ (c₃ (differential_anticommutes_with_action D)) h_loc_8047 Y) _ := ((base_point_free_map_condition.reindex_bounded_family h_loc_14151).add (((((base_point_free_map_condition.reindex_bounded_family y2).add ((base_point_free_map_condition.reindex_bounded_family (distinguished_value_2 hM')).mul ((base_point_free_map_condition.reindex_bounded_family (distinguished_value_2 hM)).mul
    (h_loc_9460.le (Nat.le_mul_of_pos_right L h_loc_2383))))).add (.reindex_bounded_family period_form_pairing)).exists_rescaled_parameter_bounds.pow le_rfl).exists_rescaled_parameter_bounds.pow le_rfl)).exists_rescaled_parameter_bounds.pow (h_loc_15686 _)
  have map_zeta_ratio_inv_action := x1.1
  have determinant_product_equations_of_fintype := deformed_anticommutator.1
  have unit_equation_ratio_height_le := h_loc_9460.1
  have four_tuple_coordinates := abs_nonneg (c₄ (differential_anticommutes_with_action D))
  refine ⟨_, ?_, IntegralLinearIndependence.mono (IntegralLinearIndependence.mul (IntegralLinearIndependence.pow (IntegralLinearIndependence.mul x1.exists_homogenization l.d0.2.1) w') (IntegralLinearIndependence.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    bounded_arithmetic_theta_mono_congr_1 (polynomial_list_rank_bound has_deriv_at_linear_exp_action k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (definable_coordinate_bounds D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_loc_19327)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 deformed_anticommutator T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos h_loc_2383 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul h_loc_8046 (by linarith) (by linarith) unit_equation_ratio_height_le) (mul_le_mul period_form_pairing mixed_anticommutator_eq_scaled_delta projection_eq_of_bracket_eq_zero unit_equation_ratio_height_le)).trans
      ((le_add_of_nonneg_right (mul_nonneg four_tuple_coordinates unit_equation_ratio_height_le)).trans (le_add_of_nonneg_right (mul_nonneg unit_equation_ratio_height_le unit_equation_ratio_height_le)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul h_loc_8046 (by linarith) (by linarith) unit_equation_ratio_height_le) (mul_le_mul period_form_pairing mixed_anticommutator_eq_scaled_delta projection_eq_of_bracket_eq_zero unit_equation_ratio_height_le))
      (mul_le_mul (le_abs_self _) period_form_pairing w.cast_nonneg four_tuple_coordinates)) (mul_le_mul period_form_pairing mixed_anticommutator_eq_scaled_delta projection_eq_of_bracket_eq_zero unit_equation_ratio_height_le)
end finite_scale_index.polynomial_differential_condition_15.H.X
