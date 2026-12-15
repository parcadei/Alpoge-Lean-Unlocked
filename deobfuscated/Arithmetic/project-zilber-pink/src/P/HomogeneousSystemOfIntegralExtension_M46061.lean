import P.IntegralFactorOfCommutingTransform_M21500
import P.TransferDerivationBounds_M59510

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S Set
open SiegelGeometry (upper_half_plane_relation PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 WittCoordinateLift)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound rel_index_bound_and_finite_cover algebraic_descent_of_valuation_tests exists_nonzero_twisted_power_sum theta_coordinate_value_pow_four_transform local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting block_coordinate_linearity_and_recovery matrix_translation_half_bound exists_action_period_matrix_bound upper_half_plane_action_laws is_projective_tensor_power IteratedIdealBounds)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {τ τ₀ : WittCoordinateLift g} {x y y₀ v t : complex_coordinate_condition n ℝ} {s μ μ₀ : complex_coordinate_condition n ℂ}
  {T T₀ : WittCoordinateLift (g + r)} {γ γ' : upper_half_plane_relation g ℝ} {p p' : upper_half_plane_relation (g + r) ℝ} {a a' : transform_compatible n ℝ} {b : is_projective_tensor_power g r ℝ} {c : IteratedIdealBounds r ℝ}

theorem period_matrix_conjugation (l : coefficientNorm_1) (h : τ ∈ exi_130 g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ exi_130 g, complex_of_rooted_direction_system τ' = γ * complex_of_rooted_direction_system τ * γ' := by
  obtain ⟨deformed_anticommutator, -, tripotent_period_estimate, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have exists_unique_adic_variable_lift := congrArg transpose e
  rw [transpose_mul, transpose_one] at exists_unique_adic_variable_lift
  refine exists_period_of_complex_structure (by linear_combination (norm := noncomm_ring) γ * complex_of_rooted_direction_system τ * e' * complex_of_rooted_direction_system τ * γ' + γ * deformed_anticommutator * γ' - e) ?_
  convert tripotent_period_estimate.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, SiegelGeometry.finite_type_of_open_fiber_point]
  linear_combination (norm := noncomm_ring) exists_unique_adic_variable_lift * J (Fin g) ℝ * γ * complex_of_rooted_direction_system τ * γ' - γ'ᵀ * q * complex_of_rooted_direction_system τ * γ'
open scoped Matrix.Norms.Operator in
theorem exists_symplectic_transport {L : IntegralLieBracket n} (π : complex_coordinate_condition n ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : complex_coordinate_condition n ℝ}
    (s : PlaceSpecialization (π Y)) (y : complex_coordinate_condition n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := matrix_eq_zero_of_differential_equation ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    has_deriv_at_deformation (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem is_preconnected_cone : IsPreconnected (exi_130 g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def wei_100 : complex_coordinate_condition n ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ where
  toFun x := algebraic_descent_of_valuation_tests (exi_111 ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem complex_matrix_eq_map_real (x : complex_coordinate_condition n ℝ) : exi_111 ρ ℂ (block_mem_lie_algebra_iff x) = (exi_111 ρ ℝ x).map ofRealHom := (minor_rank_image_eq ofRealHom x).symm
theorem matrix_imaginary_part (x : complex_coordinate_condition n ℂ) : exi_111 ρ ℝ (imLm ∘ x) = (exi_111 ρ ℂ x).map im := by ext; simp [span_image_injective_comp, minpoly_eq_of_monic_irreducible, Matrix.sum_apply]
theorem period_map_absolute_value_bound.mul (h : period_map_absolute_value_bound ρ ℝ p a) (h' : period_map_absolute_value_bound ρ ℝ p' a') : period_map_absolute_value_bound ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem period_map_absolute_value_bound.exists_adjoin_coeffs_of_valuation_cover (h : period_map_absolute_value_bound ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def WeightedAutomorphyFactor (D : ApproximateRootTranslations n) (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) (T : WittCoordinateLift (g + r)) (μ : complex_coordinate_condition n ℂ) : Prop := ∃ y v s, period_representation_condition_1 ρ (local_component_lifting T) y ∧
  exi_111 ρ ℝ v = bounded_aeval_of_common_denominator 0 0 (elliptic_quotient_parameter T) 0 ∧ exi_111 ρ ℂ s = bounded_aeval_of_common_denominator 0 0 0 (is_semisimple_ad_of_commuting T) ∧ μ = twisted_mul_iterate D y v s
namespace Int_100
variable (P : Int_100 𝔲 D ρ) (M : block_coordinate_linearity_and_recovery) (l : coefficientNorm_1)
include P
theorem lift_unique_of_jacobian (h : period_map_absolute_value_bound ρ ℝ p a) (h' : period_map_absolute_value_bound ρ ℝ p a') : a = a' :=
  matrix_ext_of_eval_eq fun x => P.minor_rank_condition (h.exists_adjoin_coeffs_of_valuation_cover.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem rational_matrix_bound_base (h : period_map_absolute_value_bound ρ ℝ p a) : SurjectiveParabolicLieEndomorphism D.L a := fun x => matrix_ext_of_eval_eq fun y => P.minor_rank_condition (h.exists_adjoin_coeffs_of_valuation_cover.mul_left_injective (by
  simp only [← mulVec_mulVec, P.minor_transform_mul_reverse, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem representation_map_lie (x y : complex_coordinate_condition n ℝ) : wei_100 ρ (ad D.L ℝ x *ᵥ y) = wei_100 ρ x * wei_100 ρ y - wei_100 ρ y * wei_100 ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [wei_100, LinearMap.coe_mk, AddHom.coe_mk, P.lie_bracket_block_formula M e e', e, e', descent_of_bounded_evaluation M]
theorem matrix_condition_of_principal_part (h : PrincipalPartBasis D y) (q : τ ∈ exi_130 g) (e : wei_100 ρ y = (2 : ℝ)⁻¹ • complex_of_rooted_direction_system τ) : period_representation_condition_1 ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.symmetric_shear_conjugation M).1 h.1
  obtain ⟨z, w⟩ := P.exists_theta_mem_mul_with_smul_identity M (0 : ℝ) span_products_eq_prod_span 0 isSymm_one
  have := P.lie_bracket_block_formula M u w
  rw [h.2.2.2 z ((P.prod_ratio_le_of_pointwise_le M).2 ⟨_, w⟩), map_zero, ← denominator_at_zero M, parameters_eq_of_evaluation_eq M] at this
  exact ⟨q, u.trans ((parameters_eq_of_evaluation_eq M).2 ⟨or_iff_not_imp_left.2 fun tendsto_inv_pow_at_top_zero => by
    simpa [bilinear_operation_bound] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero tendsto_inv_pow_at_top_zero⟩) ⟨0, Nat.pos_of_ne_zero tendsto_inv_pow_at_top_zero⟩,
      (descent_of_bounded_evaluation M).symm.trans ((congrArg algebraic_descent_of_valuation_tests u).symm.trans e), rfl, rfl⟩)⟩
theorem imaginary_image_eq {S : WittCoordinateLift r} (e : exi_111 ρ ℂ s = bounded_aeval_of_common_denominator 0 0 0 S) : exi_111 ρ ℝ (imLm ∘ s) = bounded_aeval_of_common_denominator 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.prod_ratio_le_of_pointwise_le M).1 (comp_real_linear_mem imLm ((P.prod_ratio_le_of_pointwise_le M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← assembled_matrix_lower_block (c := 0) (a := (0 : upper_half_plane_relation g ℝ)) (v := 0) (S := S'), ← q, matrix_imaginary_part, e, map_apply, assembled_matrix_lower_block, map_apply]]
include l
theorem exists_period_representation (h : τ ∈ exi_130 g) : ∃ y, period_representation_condition_1 ρ τ y := (P.exists_theta_mem_mul_with_smul_identity M 0 (by
  rw [PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : period_representation_condition_1 ρ τ₀ y₀) (m : y ∈ val_166 D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ wei_100 ρ y = (2 : ℝ)⁻¹ • (γ * complex_of_rooted_direction_system τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := exists_exp_ad_repr (P.integral_factor_of_commuting_transform M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := exists_symplectic_transport (wei_100 ρ) (P.representation_map_lie M) (Y := Y) (((congrArg algebraic_descent_of_valuation_tests e).trans (descent_of_bounded_evaluation M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show wei_100 ρ y₀ = _ from (congrArg algebraic_descent_of_valuation_tests h₀.2).trans (descent_of_bounded_evaluation M), mul_smul_comm, smul_mul_assoc]⟩
theorem exists_computable_bound (h₀ : period_representation_condition_1 ρ τ₀ y₀) : y ∈ val_166 D y₀ ↔ ∃ τ, period_representation_condition_1 ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := period_matrix_conjugation l h₀.1 u v
    exact ⟨τ, P.matrix_condition_of_principal_part M (val_166.integral_factor_of_commuting_transform m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (exi_111 ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.minor_rank_condition)
  let E : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation (g + r) ℝ := ⟨⟨fun a => bounded_aeval_of_common_denominator 0 a 0 0, fun _ _ => by simp [block_matrix_add M]⟩, fun _ _ => by simp [smul_bounded_aeval M]⟩
  have f : ∀ {τ y}, period_representation_condition_1 ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • complex_of_rooted_direction_system τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (is_preconnected_cone.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • complex_of_rooted_direction_system τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.exists_period_representation M l q
  exact (congrArg (PrincipalPartBasis D) (f h)).mpr (P.integral_factor_of_commuting_transform M l h)
variable (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws)
include analytic_index_list_1
theorem addition_formula_derivatives (q : T ∈ theta_coordinate_value_pow_four_transform g r) (h : WeightedAutomorphyFactor D ρ T μ) : EtaleSolution ρ T μ := by
  obtain ⟨y, v, s, h, ev, eval_sum_smul_basis, rfl⟩ := h
  have period_pairing_sequence : exi_111 ρ ℂ (block_mem_lie_algebra_iff y) = bounded_aeval_of_common_denominator 0 ((2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) 0 0 := by
    rw [complex_matrix_eq_map_real, h.2, map_block_construction_1, parameters_eq_of_evaluation_eq M]; exact ⟨by simp, by ext; simp [exists_nonzero_twisted_power_sum], by simp, by simp⟩
  have map_partial_sum : exi_111 ρ ℂ (block_mem_lie_algebra_iff v) = bounded_aeval_of_common_denominator 0 0 (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) 0 := by rw [complex_matrix_eq_map_real, ev, map_block_construction_1, parameters_eq_of_evaluation_eq M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have evr_100 := P.lie_bracket_block_formula M period_pairing_sequence map_partial_sum
  refine ⟨q, ?_⟩
  rw [(analytic_index_list_1 g r T q).2.2.1, adjoint_action_expansion (P.integral_factor_of_commuting_transform M l h) ((P.pow_ratio_bounds_of_mul_eq M).2 ⟨_, ev⟩) ((P.prod_ratio_le_of_pointwise_le M).2 ⟨_, eval_sum_smul_basis⟩), m₀, sub_eq_add_neg (_ • block_mem_lie_algebra_iff y),
    show exists_nonzero_twisted_power_sum (bilinear_operation_bound _ _) = bilinear_operation_bound (exists_nonzero_twisted_power_sum _) (exists_nonzero_twisted_power_sum _) from bilinear_map_base_change ofRealHom _ _, real_matrix_map_mul]
  simp only [map_add, map_neg, map_smul, P.lie_bracket_block_formula M map_partial_sum evr_100, evr_100, period_pairing_sequence, map_partial_sum, eval_sum_smul_basis, P.signed_coordinate_entry_1 M, smul_bounded_aeval M, common_denominator_neg M, block_matrix_add M, parameters_eq_of_evaluation_eq M]
  simp only [bilinear_operation_bound, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include lie_word_functional_list
theorem co (h : EtaleSolution ρ T μ) : WeightedAutomorphyFactor D ρ T μ := by
  obtain ⟨y, a⟩ := P.exists_period_representation M l h.1.2
  obtain ⟨v, b⟩ := P.exists_theta_mem_mul_with_smul_identity M (0 : ℝ) span_products_eq_prod_span (elliptic_quotient_parameter T) isSymm_zero
  obtain ⟨s, c⟩ := P.exists_theta_mem_mul_with_smul_identity M (0 : ℂ) span_products_eq_prod_span 0 ((lie_word_functional_list g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.minor_rank_condition (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.addition_formula_derivatives M l analytic_index_list_1 h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem homogeneous_system_of_integral_extension (h₀ : EtaleSolution ρ T₀ μ₀) : μ₀ ∈ homogeneous_system_of_integral_extension D ∧ ∀ μ, μ ∈ prime_quotient_substitution_relations D μ₀ ↔ ∃ T, EtaleSolution ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, wed_100, hs, rfl⟩ := P.co M l lie_word_functional_list analytic_index_list_1 h₀
  have u := (P.pow_ratio_bounds_of_mul_eq M).2 ⟨_, wed_100⟩
  have w := (P.prod_ratio_le_of_pointwise_le M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.integral_factor_of_commuting_transform M l h, u, w, rfl⟩, fun μ => (analytic_action_orthogonality (P.integral_factor_of_commuting_transform M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.exists_computable_bound M l h).1 a
    obtain ⟨V, b⟩ := (P.pow_ratio_bounds_of_mul_eq M).1 b
    obtain ⟨S, c⟩ := (P.prod_ratio_le_of_pointwise_le M).1 c
    obtain ⟨q, e1, e2, spe_100, -⟩ := (lie_word_functional_list g r).2.1 τ a.1 V S (P.map_aeval_eq_zero_of_ker_le M c).2
    exact ⟨_, P.addition_formula_derivatives M l analytic_index_list_1 q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [spe_100], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l lie_word_functional_list analytic_index_list_1 q
    exact ⟨y, (P.exists_computable_bound M l h).2 ⟨_, a⟩, v, (P.pow_ratio_bounds_of_mul_eq M).2 ⟨_, b⟩, s, (P.prod_ratio_le_of_pointwise_le M).2 ⟨_, c⟩, rfl⟩
end Int_100
theorem homogeneous_system_of_integral_extension (A : EmbeddingWeightHypotheses) : etale_solution_specialization_lift := fun _ _ _ _ _ _ _ _ P h => P.homogeneous_system_of_integral_extension A.l.scalar_field_condition A.G.f.coefficient_norm_1 A.l.continuous_group_condition A.l.analytic_matrix_condition_20 h
end ArithmeticMatrix.matrix_analytic_at
