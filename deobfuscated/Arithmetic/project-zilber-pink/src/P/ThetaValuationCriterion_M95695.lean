import P.ReductionBounds_M55320
import P.BoundedPresentationTransfer_M86550
import P.AevalPreservesCongruence_M86627

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family Le LieFactorIsomorphism TaggedMatrixPreservation integral_matrix_candidates AnalyticLocalSection differential_anticommutes_with_action)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
open W.PolynomialDifferentials_4 (polynomial_differentiation_property)
open indexed_polynomial_row (ThetaOrbitSeparation local_test_polynomial_differential_condition)
open finite_scale_index.polynomial_differential_condition_15.T
variable {D₀ D : IsHypersurfacePresentation} {S : DerivationEmbeddingInvariance} {n c : ℕ} {r : IsHypersurfacePresentation → ℕ → ℕ} {z : ∀ D M, complex_coordinate_condition D.n ℝ → Fin (r D M) → ℂ}
theorem initial_polynomial_degree_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (s0 : valuative_differential_condition D₀) (_ : c ≤ valuation_filtration_piece) (kl : (scaled_mul_mem_filtration D₀.L ℤ).det.natAbs ≤ PolynomialMethods.A 6 valuation_filtration_piece)
    (dou_100 : PolynomialMethods.number_field_polynomial_bound.complex_coordinate_family_condition_2 S D₀ ((PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 5) ^ c) valuation_filtration_piece (z D₀ 3)) (h : PolynomialMethods.number_field_polynomial_bound.even_theta_size_witness S D₀ (n + D₀.n) c r z) : ∃ c ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.core_data_2 S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := matrix_reduction_of_auxiliary_bounds D₀
  have exi_122 := identity_presentation_embedding (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) exi_122 (by omega)).1
  obtain ⟨ρ, d₀, k, _, family_projection_1, d0, -, com_109, t0, -⟩ := dou_100 _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ valuation_filtration_piece, (valuation_filtration_piece : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear dou_100
  generalize (scaled_mul_mem_filtration D₀.L ℤ).det.natAbs = a at exi_122 e0 kl
  have : w₀ ≤ PolynomialMethods.A 9 valuation_filtration_piece := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (add_two_pow_le_pow (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have exists_factorial_unit_bound : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := exists_uniform_valuation_bound_of_is_algebraic X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun D ι X s l eval_eq_zero_of_aeval_eq_zero_of_indep => ?_⟩
  obtain ⟨⟨w, e1, map_zeta_ratio_inv_action, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (theta_separation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (theta_separation_mono exi_122 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, tagged_preservation_mono e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (exists_factorial_unit_bound X)), map_zeta_ratio_inv_action, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (exists_factorial_unit_bound X)), fun N α h_arg_6921 dα is_compatible_lie_extension => ?_⟩
  · have analytic_at_of_local_condition : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨analytic_local_section_mono a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (exists_uniform_valuation_bound_of_is_algebraic X _ analytic_at_of_local_condition)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N is_compatible_lie_extension
  obtain ⟨j, hj, t1, t2⟩ := h3 α (theta_separation_mono h_arg_6921 le_rfl (by omega)) dα
  have analytic_at_of_local_condition := Real.log_natCast_nonneg N
  refine ⟨⟨h_arg_6921.2.2.1, h_arg_6921.2.2.2.1⟩, mul_pos p1 com_109, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (analytic_on_complex_ball.P.pull_differentiable_germ_iff c₀).2 (((((((analytic_on_complex_ball.P.pull_differentiable_germ_iff c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ family_projection_1) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => bounded_arithmetic_theta_mono_congr_1 (weighted_family_bound_of_pos (t1 i) t0 com_109 z0.1) (le_trans ?_ (exists_uniform_valuation_bound_of_is_algebraic X _ analytic_at_of_local_condition)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (tagged_coordinates_ne_zero e0 q)
    have := (theta_bound_apply (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem uniform_polynomial_degree_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (s0 : valuative_differential_condition D) (_ : c ≤ valuation_filtration_piece) (kl : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ PolynomialMethods.A 6 valuation_filtration_piece)
    (dou_100 : PolynomialMethods.number_field_polynomial_bound.complex_coordinate_family_condition_2 S D ((PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D + 5) ^ c) valuation_filtration_piece (z D 3)) (h : PolynomialMethods.number_field_polynomial_bound.even_theta_size_witness S D (n + D.n) c r z) : ∃ c ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.finite_matrix_bound_3 S D c := by
  obtain ⟨c₀, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have exi_122 := identity_presentation_embedding (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) exi_122 three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 exi_122 three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, family_projection_1, d0, derivation_eq_on_transcendence_basis, com_109, t0⟩ := dou_100 w e0
  obtain ⟨-, -, -, wei_121, analytic_at_of_local_condition⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ PolynomialMethods.A 9 valuation_filtration_piece := (le_self_add.trans analytic_at_of_local_condition).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have : w₁ ≤ PolynomialMethods.A 9 valuation_filtration_piece := (le_self_add.trans lw).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have : w₂ ≤ PolynomialMethods.A 9 valuation_filtration_piece := (le_add_self.trans lw).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have kw := mul_pos com_109 wei_121
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * valuation_filtration_piece + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, w, w * w₁ * k, k * w * w₂ * w, wei_121, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N is_compatible_lie_extension => ?_⟩
  obtain ⟨d, d1, integral_exponent_matrix, h3⟩ := h3 N is_compatible_lie_extension
  have l1 := Real.log_natCast_nonneg N
  have f := add_two_pow_le_pow (t := Real.log N + 2) (by linarith) ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * valuation_filtration_piece + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at integral_exponent_matrix h3
  have u : 1 ≤ (Real.log N + 2 + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f integral_exponent_matrix h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * valuation_filtration_piece + 1) * T := ⟨_, rfl⟩
  have tez_100 : (1 : ℝ) ≤ w := Nat.one_le_cast.2 wei_121
  have local_pair_relation : (valuation_filtration_piece : ℝ) ≤ w * valuation_filtration_piece := le_mul_of_one_le_left valuation_filtration_piece.cast_nonneg tez_100
  have vector_submodule_of_matrix : (w * valuation_filtration_piece : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have differential_field_condition_11 : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have constantZero_1 : 0 ≤ B := by linarith
  have block_matrix_data : (valuation_filtration_piece : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (local_pair_relation.trans vector_submodule_of_matrix).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left constantZero_1 (Nat.one_le_cast.2 (by omega))))
  have map_zeta_ratio_inv_action := W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.pow derivation_eq_on_transcendence_basis w) vector_submodule_of_matrix
  have determinant_product_equations_of_fintype := W.IntegralLinearIndependence.mono integral_exponent_matrix differential_field_condition_11
  have unit_equation_ratio_height_le := W.IntegralLinearIndependence.mul (W.IntegralLinearIndependence.pow map_zeta_ratio_inv_action (w₁ + w₂)) (W.IntegralLinearIndependence.pow determinant_product_equations_of_fintype (w + k * w))
  have four_tuple_coordinates := W.IntegralLinearIndependence.mono derivation_eq_on_transcendence_basis block_matrix_data
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.mul (W.IntegralLinearIndependence.pow unit_equation_ratio_height_le _) (W.IntegralLinearIndependence.pow four_tuple_coordinates _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : LieFactorIsomorphism D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (aeval_eq_zero_iff_of_prime_relation α y) i ^ w) fun y => ρ • z D 3 (aeval_eq_zero_iff_of_prime_relation α y) :=
    ⟨fun i => bounded_arithmetic_theta_mono_congr_1 (bounded_arithmetic_theta_comp (polynomial_differentiation_property _ _ Unit _ _ 0 _ _ _ _ 0 wei_121 (t0.2 i)).2.2.1 b.2.2.2.1) vector_submodule_of_matrix fun _ _ => (mul_pow _ _ _).symm,
      fun i => bounded_arithmetic_theta_mono_congr_1 (bounded_arithmetic_theta_comp (polynomial_differentiation_property _ _ Unit _ _ 0 _ _ _ _ 0 wei_121 (t0.1 i)).2.1 b.2.2.2.1) vector_submodule_of_matrix fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := lie_factor_isomorphism_smul t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (aeval_eq_zero_iff_of_prime_relation α y)) = fun y => ρ₁ • j y • z D 3 (aeval_eq_zero_iff_of_prime_relation α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ family_projection_1]] at t2
  exact ⟨_, (analytic_on_complex_ball.P.pull_differentiable_germ_iff c₀).2 ((((analytic_on_complex_ball.P.pull_differentiable_germ_iff c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), lie_factor_isomorphism_mono (lie_factor_power_bound (lie_factor_power_bound t2
    (lie_factor_isomorphism_smul (lie_factor_isomorphism_mono t differential_field_condition_11) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) map_zeta_ratio_inv_action determinant_product_equations_of_fintype wei_121 kw p1 p2) (lie_factor_isomorphism_mono t0 block_matrix_data) unit_equation_ratio_height_le four_tuple_coordinates
      (mul_pos wei_121 p1) (mul_pos kw p2) com_109 wei_121) f⟩
theorem polynomial_bound_of_log_bound_1 (h : PolynomialMethods.number_field_polynomial_bound.finite_matrix_bound_3 S D c) : PolynomialMethods.number_field_polynomial_bound.core_data_3 S D (c + (0 + 1) * c) := fun y q η α N eta_pos p hm exi_145 => by
  obtain ⟨e, w, w', e0, wei_121, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N exi_145.1
  have dα := denominator_dvd_of_integral_smul exi_145.1 (ideal_point_iff_norm_bounds.1 exi_145).2.2.1
  obtain ⟨j, -, t⟩ := h α (bounded_embedding_of_den_dvd (ideal_bound_of_field_conditions hm exi_145.2.1) exi_145.1 dα) dα
  have analytic_at_of_local_condition := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := bounded_complex_family_add_weighted t d0 wei_121 (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(def_100 _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    scaled_correction_lift e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.IntegralLinearIndependence.mono (hs i) (le_trans ?_ (add_two_pow_le_pow (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) eta_pos
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.PolynomialMethods.number_field_polynomial_bound.theta_valuation_criterion (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (S : DerivationEmbeddingInvariance) : PolynomialMethods.number_field_polynomial_bound.bounded_integral_lie_matrix_realization S := by
  rintro D n valuation_filtration_piece ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ definable_vector_combination sz ⟨c, l, r, z, h, dou_100⟩
  have k := uniform_polynomial_degree_bound definable_vector_combination matrix_reduction_of_auxiliary_bounds s0 l (PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination sz) dou_100 h
  exact ⟨initial_polynomial_degree_bound definable_vector_combination matrix_reduction_of_auxiliary_bounds s0 l (PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination sz) dou_100 h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, polynomial_bound_of_log_bound_1 a⟩⟩
end finite_scale_index.idempotent_component_hom.Q
