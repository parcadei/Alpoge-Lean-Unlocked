import P.AlgebraicAdjoinOfDimensionGap_M20056
import P.NormalizedInverseBranchMul_M70462
import P.ExistsPositiveTraceRatio_M89270
import P.SmoothMollifierCommutatorDerivBound_M42052
import P.PadicComplexValuationPartialDeriv_M34438
import P.PadicComplexValuationPartialDeriv_M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Std
open Matrix Complex Filter Topology finite_scale_index.polynomial_differentiation_condition_1
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData BoundedCentralizerWitness theta_relation_ideal_1 saturated_subfield_valuation_obstruction valuative_differential_condition bounded_presentation_embedding determinant_product_equations GermExpressionBound)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 differential_height_family_condition)
open L (exists_congruent_lift_of_small_coordinates)
open L (matrix_transform_mul_1 trace_ratio_one hom_intertwines_ad canonical_heights lift_mul_inv_and_inv_mul)
open W (matrix_sequence_congruence)
open analytic_on_complex_ball.P (automorphism_of_congruent_lift matrix_action_mem_of_maps_le norm_leading_coeff_mul_le rebase_carrier)
variable {D₀ D D' : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n} {x y : complex_coordinate_condition D.n ℝ} {l t α : transform_compatible D.n ℚ} {B Z : ℕ}
theorem finite_estimate_of_positive_parameter (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (gp : prime_power_residue_ring) (st : saturated_subfield_valuation_obstruction) (exists_valuation_comparison_family : polynomial_extension_criterion) (eval_eq_zero_of_aeval_eq_zero_of_indep : matrix_submodule_condition_8) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (sp : PolynomialMethods.weighted_residue_bound.com_125) {η : ℝ} (eta_pos : 0 < η) :
    bounded_coordinate_family (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 17)) (Sₜ := PolynomialMethods.FiniteVariableFamily.Moc_103 η) fun c D _ y t => ∃ c₁ ≤ c, right_index_finset c₁ η D y fun i => bifiltration_and_deriv_compatibility_of_over (t i) := fun D₀ y₀ t₀ C n => .up (.to_lang_silverman_variety (j := 2) ((exists_generators_and_derivations cn tr gp st exists_valuation_comparison_family eval_eq_zero_of_aeval_eq_zero_of_indep.padic_complex_valuation_partial_deriv eta_pos D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, PolynomialMethods.FiniteVariableFamily.RationalMatrixApproximation.exists_generators_and_derivations exists_bounded_integer_kernel_generators sp eval_eq_zero_of_aeval_eq_zero_of_indep.padic_complex_valuation_partial_deriv eta_pos C b s D ι X t a l u v⟩⟩)
theorem matrix_measure_of_height_bound (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : bounded_presentation_pair_estimates) : bounded_presentation_induction (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D => ∀ Z x y, WronskianValuationBounds D Z y → SubspaceDivisorData D 1 x y → WronskianValuationBounds D (2 ^ c * Z) x := fun n =>
  (nm n).projective_point_condition_mono fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (quadratic_form_nonneg_of_mem k.1 _)))
      Z.cast_nonneg
    rw [← ((exists_bounded_integer_kernel_generators D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show deriv_div_sub_of_eigenvectors D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem residue_bound_of_smoothness (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (nm : bounded_presentation_pair_estimates) (exists_valuation_comparison_family : polynomial_extension_criterion) (split_frame_polynomial_bound : differential_integrality_property) (exists_diagonalizing_matrix : quadratic_form_comparison_condition) (norm_lt_one_of_trace_bounds : multivariate_relation_hypothesis_1) (st : saturated_subfield_valuation_obstruction)
    (eval_eq_zero_of_aeval_eq_zero_of_indep : matrix_submodule_condition_8) (sp : PolynomialMethods.weighted_residue_bound.com_125) : bounded_section_approximation := fun η eta_pos D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, dyadic_quadratic_valuation_bound⟩ := finite_estimate_of_positive_parameter cn tr gp st exists_valuation_comparison_family eval_eq_zero_of_aeval_eq_zero_of_indep exists_bounded_integer_kernel_generators sp eta_pos D₀ y₀ t₀ C n
  obtain ⟨b, _, -, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D₀ y₀ t₀ C n
  obtain ⟨w, _, -, exists_diagonalizing_matrix⟩ := exists_diagonalizing_matrix D₀ y₀ t₀ C n
  obtain ⟨e, norm_lt_one_of_trace_bounds⟩ := norm_lt_one_of_trace_bounds n
  obtain ⟨a, -, exists_rational_intertwiner_of_weight_vanishing⟩ := matrix_measure_of_height_bound exists_bounded_integer_kernel_generators nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l evr_100 blm_100 Γ Y B v k Z f dot_product_ad_eq p T q => ?_⟩
  obtain ⟨c₁, c1, dyadic_quadratic_valuation_bound⟩ := dyadic_quadratic_valuation_bound D ι X t s l evr_100 blm_100
  obtain ⟨-, ⟨hy, -⟩, -, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D ι X t s l evr_100 blm_100
  replace exists_diagonalizing_matrix := exists_diagonalizing_matrix D ι X t s l evr_100 blm_100
  replace norm_lt_one_of_trace_bounds := norm_lt_one_of_trace_bounds D X l s evr_100.2.2.2.2.1
  replace exists_rational_intertwiner_of_weight_vanishing := exists_rational_intertwiner_of_weight_vanishing D l
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_uniform_integral_span_bound (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have closed_pair_orbit_bound := (Nat.pow_le_pow_left transpose_mul_form_eq_form_mul e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have com_109 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize aeval_eq_zero_iff_of_prime_relation ι y₀ = y at *
  have eta_100 := fun γ (m : γ ∈ Γ) => real_cast_mem_centralizer split_frame_polynomial_bound s (v.1 m)
  obtain ⟨-, g1, g2, -, lift_compatibility_of_intertwining⟩ := gp D
  have affine_lie_morphism_of_torsion_fixed : ∀ i l, AffineLieMorphism D B (t i) l → ∃ α ∈ BoundedCentralizerWitness D, bifiltration_and_deriv_compatibility_of_over l * α = α * bifiltration_and_deriv_compatibility_of_over (t i) ∧ α *ᵥ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := fun i l ⟨α, m, e⟩ =>
    have e' : bifiltration_and_deriv_compatibility_of_over l * bifiltration_and_deriv_compatibility_of_over α = bifiltration_and_deriv_compatibility_of_over α * bifiltration_and_deriv_compatibility_of_over (t i) := (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio e).trans (matrix_transform_mul_1 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ y = y from (eval_eq_zero_of_aeval_eq_zero_of_indep i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × transform_compatible D.n ℚ // AffineLieMorphism D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, pairing_condition_of_abs_det_le γ.1 * q.1.2 * pairing_condition_of_abs_det_le γ.1⁻¹), affine_lie_morphism_conj gp (v.1 γ.2) (eta_100 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show pairing_condition_of_abs_det_le 1 * _ * pairing_condition_of_abs_det_le 1⁻¹ = _ by
        rw [inv_one, show pairing_condition_of_abs_det_le 1 = 1 from L.matrix_lift_one, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show exists_congruent_lift_of_small_coordinates ℚ (γ.1 * δ.1) * _ * exists_congruent_lift_of_small_coordinates ℚ (γ.1 * δ.1)⁻¹ =
        exists_congruent_lift_of_small_coordinates ℚ γ.1 * (exists_congruent_lift_of_small_coordinates ℚ δ.1 * _ * exists_congruent_lift_of_small_coordinates ℚ δ.1⁻¹) * exists_congruent_lift_of_small_coordinates ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.lift_mul_eq_lift_add, mul_assoc])) }
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := dyadic_quadratic_valuation_bound k com_109.2.1 Γ {x | WronskianValuationBounds D (2 ^ a * Z) x} {q : Fin 2 × transform_compatible D.n ℚ // AffineLieMorphism D B (t q.1) q.2} (·.1.1)
    (fun q => bifiltration_and_deriv_compatibility_of_over q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := affine_lie_morphism_of_torsion_fixed _ _ q.2
      obtain ⟨z, -, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (lift_compatibility_of_intertwining _ a3.1).2.2.1 x m.1
      have r := (eval_eq_zero_of_aeval_eq_zero_of_indep _).2.2.2.2 B _ q.2
      have r := (structure_matrix_involution r.1 r.2.1).1
      have cm : Commute (bifiltration_and_deriv_compatibility_of_over q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [determinant_product_equations_of_fintype _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← map_zeta_ratio_inv_action], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, bracket_quadratic_form_le, a3⟩, le_one_sub_inv_mul⟩ := exists_diagonalizing_matrix _ h h1 (wronskian_valuation_bounds_mono_2 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, bracket_quadratic_form_le.trans p1, a3⟩, e⟩, rfl, _, a2, (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio e).trans
        (matrix_transform_mul_1 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (quadratic_form_nonneg_of_mem h2.1 _)).trans (le_one_sub_inv_mul v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q bracket_quadratic_form_le x m d => by
      have r := fun i => (eval_eq_zero_of_aeval_eq_zero_of_indep _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, deformed_anticommutator, cubic_parameter_bound⟩ := norm_lt_one_of_trace_bounds ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (wronskian_valuation_bounds_mono_2 (exists_rational_intertwiner_of_weight_vanishing _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨deformed_anticommutator.1, cubic_parameter_bound i⟩, ?_, deformed_anticommutator.1, deformed_anticommutator.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 com_109.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(bracket_quadratic_form_le 0).1, (bracket_quadratic_form_le 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (bracket_quadratic_form_le i).1.subst (motive := fun z => AffineLieMorphism D B (t z) _) (q i).2) ⟨⟨wronskian_valuation_bounds_mono_2 x1.1 closed_pair_orbit_bound, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans closed_pair_orbit_bound, z.2⟩⟩, cubic_parameter_bound, h, h1, fun i => (bracket_quadratic_form_le i).2⟩,
    fun γ m => ⟨eta_100 γ m, fun _ => wronskian_bounds_arithmetic_action (v.1 m), fun x n e => congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image canonical_heights dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ.1 * q.1.2 * pairing_condition_of_abs_det_le γ.1⁻¹) * _ = _
      rw [matrix_transform_mul_1, matrix_transform_mul_1, base_change_matrix_eq, base_change_matrix_eq, mul_assoc, (lift_mul_inv_and_inv_mul γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := affine_lie_morphism_of_torsion_fixed _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, filtered_section_of_local_factorization cn u1 mem_subfield_of_algebraic_sequence, fun x m => (mem_subfield_of_algebraic_sequence x m).1.trans (Nat.cast_le.2 com_109.2.2), fun i l m x n z => triple_sub_one_mul_eq_zero ⟨(i, l), m⟩ x n fun _ => exists_rational_intertwiner_of_weight_vanishing _ _ _ z⟩
end finite_scale_index.is_adjoint_weight_basis.Std
