import P.TrdegOfIndependentCoordinatePolynomial_M30467
import P.TendstoOfFlatValuationTransfer_M26853
import P.ExistsExponentialCountingParameters_M82549

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index finite_scale_index.L Matrix Complex Filter Topology
open finite_scale_index.holds_after_finite_extension (exists_section_derivative_matrix fderiv_eq_jacobian_mul_vec)
open finite_scale_index.analytic_matrix_data.AnalyticContinuity_5 (projection_fixes_basis_image aeval_zero_of_universal_vanishing)
variable {D : IsHypersurfacePresentation} (K : analytic_matrix_data.ScaledLaurentMonomialData D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : transform_compatible D.n ℂ) (v : Fin K.N → ℂ)

def commuting_span_involution_bound : Fin K.N → ℂ := ∑ i, matrix_directional_derivative (exists_section_derivative_matrix t) v ((exists_section_derivative_matrix t v)⁻¹ᵀ i) i
def exists_unique_adic_variable_lift : complex_coordinate_condition D.n ℂ := f670928 K *ᵥ (2 : ℂ) • commuting_span_involution_bound K t v
def exists_uniform_exponent_for_matrix_coefficients : transform_compatible D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (exists_unique_adic_variable_lift K t v)
def complex_differential_matrix : transform_compatible D.n ℂ := D.e2 (-exists_unique_adic_variable_lift K t v) * D.e2 (-(K.B *ᵥ v))
def sum_mul_map_sub_sum : FiniteEvaluationScheme D (Fin K.N) := D.e2 (K.B *ᵥ v) * (f670928 K * (exists_section_derivative_matrix t v)ᵀ)
def local_section_compatible := configuration_permutation_subgroup K e (exists_uniform_exponent_for_matrix_coefficients K t v) (exists_section_derivative_matrix t v) (exists_section_derivative_matrix t v)⁻¹
def stacked_differential_coordinate_matrix := stacked_coordinate_matrix K e Ψ (exists_uniform_exponent_for_matrix_coefficients K t v) (complex_differential_matrix K t v) (exists_section_derivative_matrix t v) (exists_section_derivative_matrix t v)⁻¹
def characteristic_locus (r : Fin K.N) := stacked_differential_coordinate_matrix K t e Ψ v * matrix_directional_derivative (local_section_compatible K t e) v ((exists_section_derivative_matrix t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem e_neg_mul_of_eigenvector {x : complex_coordinate_condition D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [IsHypersurfacePresentation.e2, ad_neg_2, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem exists_orthogonal_remainder (u : Fin K.N → ℂ) : ad D.L ℂ (f670928 K *ᵥ u) ^ 3 = 0 := exists_endomorphism_of_transcendence_basis fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (holds_after_finite_extension.NaturalScalarFamilyCondition.analytic_tensor_entry (E := (D.complex_structure_intertwine D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension D.mem)
    (holds_after_finite_extension.NaturalScalarFamilyCondition.shift (frame_image_positive_eigenvector K u)) b)
theorem projected_ad_products_vanish (u : Fin K.N → ℂ) : ad D.L ℂ (f670928 K *ᵥ u) * f670928 K = 0 ∧ K.A * ad D.L ℂ (f670928 K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (f670928 K *ᵥ u) * f670928 K = 0 := by
    have := mul_assoc_of_mul_eq (analytic_on_complex_ball.P.norm_bound_operator_action analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (frame_image_positive_eigenvector K u)) (f670928 K)
    rwa [basepoint_fixes_matrix, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← transpose_frame_mul_killing, Matrix.mul_assoc, ← neg_neg (scaled_mul_mem_filtration D.L ℂ * _), ← transpose_ad_mul_eq_neg_mul_ad, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem analytic_factorization_identities : exists_uniform_exponent_for_matrix_coefficients K t v * f670928 K = D.e2 (K.B *ᵥ v) * f670928 K ∧ K.A * complex_differential_matrix K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := projected_ad_products_vanish K ((2 : ℂ) • commuting_span_involution_bound K t v)
  refine ⟨?_, ?_⟩
  · rw [exists_uniform_exponent_for_matrix_coefficients, Matrix.mul_assoc]; congr 1
    simp only [IsHypersurfacePresentation.e2, exists_unique_adic_variable_lift, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [complex_differential_matrix, ← Matrix.mul_assoc]; congr 1
    simp only [IsHypersurfacePresentation.e2, exists_unique_adic_variable_lift, sq, ad_neg_2, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, mul_assoc_of_mul_eq b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem directional_derivative_ad_mul_vec : matrix_family_regular_at (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ matrix_directional_derivative (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((matrix_to_derivation_polynomial D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem det_linear_evaluations_eq_det_mul_det {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (transfer_definable_iff_from_distinguished_model : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (exists_section_derivative_matrix t v).det ≠ 0) (n' : (exists_section_derivative_matrix t (f v)).det ≠ 0) {ι : Type} {z : transform_compatible D.n ℂ}
    {A : (Fin K.N → ℂ) → FiniteEvaluationScheme D ι} (a : matrix_family_regular_at A v) (a' : matrix_family_regular_at A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    matrix_directional_derivative A (f v) ((exists_section_derivative_matrix t (f v))⁻¹ᵀ r) = z * matrix_directional_derivative A v ((exists_section_derivative_matrix t v)⁻¹ᵀ r) := by
  have c : exists_section_derivative_matrix t (f v) *ᵥ fderiv ℂ f v ((exists_section_derivative_matrix t v)⁻¹ᵀ r) = exists_section_derivative_matrix t v *ᵥ (exists_section_derivative_matrix t v)⁻¹ᵀ r := funext fun b => by
    rw [← fderiv_eq_jacobian_mul_vec, ← fderiv_eq_jacobian_mul_vec, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) transfer_definable_iff_from_distinguished_model]
    rfl
  have c' := congrArg ((exists_section_derivative_matrix t (f v))⁻¹ *ᵥ ·) c
  simp only [← homogeneous_gradient_estimate, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← directional_derivative_comp_1 a' transfer_definable_iff_from_distinguished_model, directional_derivative_congr_2 h, ((matrix_family_regular_at.const z).mul a).2, directional_derivative_const, Matrix.zero_mul, zero_add]
variable (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13)
include weighted_projectors_mul_inverse
theorem snd_eq_projection_zeta : SurjectiveParabolicLieEndomorphism D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((weighted_projectors_mul_inverse D).1 _ (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K v))).2, e_neg_mul_of_eigenvector (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K v))⟩
theorem field_range_le_of_ratios_generate (m : AdjointInvariantProjector e Ψ) (n : (exists_section_derivative_matrix t v).det ≠ 0) : WittCoordinateLift e (exists_uniform_exponent_for_matrix_coefficients K t v) (complex_differential_matrix K t v) (exists_section_derivative_matrix t v) (exists_section_derivative_matrix t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.f670928 K).2.1, zero_mulVec])
  have b := m.e2 (x := exists_unique_adic_variable_lift K t v) (by rw [exists_unique_adic_variable_lift, mulVec_mulVec, (m.f670928 K).1, zero_mulVec])
  exact ⟨(snd_eq_projection_zeta K weighted_projectors_mul_inverse).1.mul ((weighted_projectors_mul_inverse D).1 _ (exists_orthogonal_remainder K _)).2, by
    rw [exists_uniform_exponent_for_matrix_coefficients, complex_differential_matrix, mul_assoc, mul_assoc_of_mul_eq (e_neg_mul_of_eigenvector (x := exists_unique_adic_variable_lift K t v) (exists_orthogonal_remainder K _)), one_mul, (snd_eq_projection_zeta K weighted_projectors_mul_inverse).2], nonsing_inv_mul _ n.isUnit,
    by rw [exists_uniform_exponent_for_matrix_coefficients, mul_assoc_of_mul_eq a.1, b.1], by rw [exists_uniform_exponent_for_matrix_coefficients, mul_assoc, b.2, a.2]⟩
theorem deriv_adjoint_exponential : matrix_family_regular_at (fun w => D.e2 (K.B *ᵥ w)) v ∧ matrix_directional_derivative (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← ad_mul_vec_eq_commutator, analytic_matrix_data.AnalyticContinuity_5.fraction_field_polynomial_transport (projection_fixes_basis_image K _) (projection_fixes_basis_image K _), ad_zero_2]
  have z := analytic_matrix_data.AnalyticContinuity_5.exi_200 c (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)) (by rw [← ad_add_3, ← mulVec_add, aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)])
    (by rw [← ad_sub_1, ← mulVec_sub, aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)])
  obtain ⟨a, a'⟩ := directional_derivative_ad_mul_vec K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : transform_compatible D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [IsHypersurfacePresentation.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := matrix_directional_derivative (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    matrix_directional_derivative (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem derivative_transformed_section (a : matrix_family_regular_at (exists_section_derivative_matrix t) v) : matrix_family_regular_at (sum_mul_map_sub_sum K t) v ∧ matrix_directional_derivative (sum_mul_map_sub_sum K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (f670928 K * (exists_section_derivative_matrix t v)ᵀ) + f670928 K * (matrix_directional_derivative (exists_section_derivative_matrix t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (matrix_family_regular_at.const (f670928 K)).mul (B := fun w => (exists_section_derivative_matrix t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (deriv_adjoint_exponential K weighted_projectors_mul_inverse (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (deriv_adjoint_exponential K weighted_projectors_mul_inverse).2, directional_derivative_const, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem mul_vec_eq_derivative_sum (a : matrix_family_regular_at (exists_section_derivative_matrix t) v) (n : (exists_section_derivative_matrix t v).det ≠ 0) :
    exists_uniform_exponent_for_matrix_coefficients K t v *ᵥ block_mem_lie_algebra_iff D.y₀ = (-2 * I) • ∑ i, (matrix_directional_derivative (sum_mul_map_sub_sum K t) v ((exists_section_derivative_matrix t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (matrix_directional_derivative (sum_mul_map_sub_sum K t) v ((exists_section_derivative_matrix t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • block_mem_lie_algebra_iff D.y₀ + f670928 K *ᵥ commuting_span_involution_bound K t v) := by
    rw [← diagonal_block_entry_formula K (nonsing_inv_mul _ n.isUnit), commuting_span_involution_bound, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(derivative_transformed_section K weighted_projectors_mul_inverse a).2]; rfl
  have c : ad D.L ℂ (exists_unique_adic_variable_lift K t v) *ᵥ block_mem_lie_algebra_iff D.y₀ = -I • exists_unique_adic_variable_lift K t v := by rw [ad_mul_vec_eq_neg_swap, neg_smul]; exact congrArg _ (frame_image_positive_eigenvector K _)
  rw [b, exists_uniform_exponent_for_matrix_coefficients, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [IsHypersurfacePresentation.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, ad_mul_vec_self_1, exists_unique_adic_variable_lift, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem section_matrix_factorization : (sum_mul_map_sub_sum K t v)ᵀ * scaled_mul_mem_filtration D.L ℂ = exists_section_derivative_matrix t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((snd_eq_projection_zeta K weighted_projectors_mul_inverse (v := v)).1.scaled_mul_mem_filtration (snd_eq_projection_zeta K weighted_projectors_mul_inverse).2)
  simp only [mul_assoc, (snd_eq_projection_zeta K weighted_projectors_mul_inverse).2, mul_one] at this
  simp only [sum_mul_map_sub_sum, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, mul_assoc_of_mul_eq (transpose_frame_mul_killing K)]
variable (ch : N.analytic_matrix_condition_17)
include ch
theorem adjoint_sub_eq_smul_imaginary_unit {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (x : complex_coordinate_condition D.n ℂ) : (D.exi_101 y *ᵥ x = x ↔ ∃ u, exists_uniform_exponent_for_matrix_coefficients K t (K.cd y) *ᵥ f670928 K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ complex_differential_matrix K t (K.cd y) *ᵥ x = 0) := by
  have i := (snd_eq_projection_zeta K weighted_projectors_mul_inverse (v := K.cd y)).2
  have m := analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy
  have c := (analytic_matrix_data.AnalyticContinuity_5.exists_quartic_duplication_matrix (RingHom.id ℂ) analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (exists_uniform_exponent_for_matrix_coefficients K t _), mulVec_mulVec _ K.A, analytic_factorization_identities K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * scaled_mul_mem_filtration D.L ℂ) *ᵥ ((analytic_on_complex_ball.P.E D y)⁻¹ * D.exi_101 y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, transpose_mul_killing_form_identity, mulVec_mulVec, mul_assoc, m.b, mul_assoc_of_mul_eq (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← basepoint_fixes_matrix, ← Matrix.mul_assoc, mulVec_mulVec, mul_assoc_of_mul_eq m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (analytic_on_complex_ball.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← mul_base_projection_eq, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.norm_bound_operator_action.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem analytic_chart_composition_1 (complex_of_rooted_direction_system : analytic_matrix_data.theta_relations_field_condition) {τ : Fin K.N → complex_coordinate_condition D.n ℝ → ℂ} {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (arithmeticAction_1 γ x) = τ b x)
    (wed_100 : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (arithmeticAction_1 γ (K.pt v)))) :
    sum_mul_map_sub_sum K (fun b w => τ b (K.pt w)) (K.cd (arithmeticAction_1 γ (K.pt v))) = analytic_on_complex_ball.local_parameter D γ * sum_mul_map_sub_sum K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le⟩ := analytic_on_complex_ball.P.local_parameter_action_1 g
  obtain ⟨hy, ev⟩ := K.bij.1 v wed_100
  have hy' := (unit_equation_ratio_height_le _ hy).1
  have u := mul_nonsing_inv _ map_zeta_ratio_inv_action.1
  have k : (sum_mul_map_sub_sum K (fun b w => τ b (K.pt w)) (K.cd (arithmeticAction_1 γ (K.pt v))))ᵀ * scaled_mul_mem_filtration D.L ℂ * analytic_on_complex_ball.local_parameter D γ =
      (sum_mul_map_sub_sum K (fun b w => τ b (K.pt w)) v)ᵀ * scaled_mul_mem_filtration D.L ℂ := by
    rw [section_matrix_factorization K weighted_projectors_mul_inverse, section_matrix_factorization K weighted_projectors_mul_inverse]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((complex_of_rooted_direction_system D K _ map_zeta_ratio_inv_action _ hy _ (unit_equation_ratio_height_le _ hy)).2.2.2 0 (τ b) ((analytic_matrix_data.AnalyticContinuity_5.analytic_at_iff_chart K hy').2 (a' b))).2 x
    have q : (fun w => analytic_matrix_data.exists_homogeneous_block_restriction D (analytic_on_complex_ball.local_parameter D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds wed_100] with w hw
      have hx := (K.bij.1 w hw).1
      rw [analytic_matrix_data.exists_homogeneous_block_restriction, (complex_of_rooted_direction_system D K _ map_zeta_ratio_inv_action _ hx _ (unit_equation_ratio_height_le _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [analytic_matrix_data.AnalyticContinuity_5.chart_derivative_formula_1 K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, analytic_matrix_data.exists_homogeneous_block_restriction,
      (complex_of_rooted_direction_system D K _ map_zeta_ratio_inv_action _ hy _ (unit_equation_ratio_height_le _ hy)).1, analytic_matrix_data.AnalyticContinuity_5.chart_derivative_formula_1 K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← fderiv_eq_jacobian_mul_vec]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration map_zeta_ratio_inv_action.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((analytic_on_complex_ball.local_parameter D γ)⁻¹ * (scaled_mul_mem_filtration D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, mul_assoc_of_mul_eq u, one_mul, shifted_commutator_sandwich_eq_zero, Matrix.mul_one] at this
  exact transpose_injective this

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
