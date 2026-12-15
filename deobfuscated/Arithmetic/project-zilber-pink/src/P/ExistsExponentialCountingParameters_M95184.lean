import P.RationalBoxApproximation_M64158

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.AdmissibleSubobjectAction
open Matrix Complex
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound arithmeticAction_1 den is_compatible_complex_structure_1 exi_130 complex_of_rooted_direction_system)
variable {g : ℕ}

theorem local_number_field_estimate {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem supported_monomial_degree_bound {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def exists_exponential_counting_parameters (u : upper_half_plane_relation g ℝ) (τ : WittCoordinateLift g) : WittCoordinateLift g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem exists_complementary_rank_minor (u : upper_half_plane_relation g ℝ) (τ : WittCoordinateLift g) : u.map ofReal * fromRows τ (1 : WittCoordinateLift g) = fromRows (exists_exponential_counting_parameters u τ) (witt_lift_upper_half_plane_transform u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem gram_form_eq_quadratic_of_sum (A B : WittCoordinateLift g) : fromCols A (1 : WittCoordinateLift g) * J (Fin g) ℂ * fromRows B (1 : WittCoordinateLift g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem ad_kernel_stable {τ : WittCoordinateLift g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem differentiable_det {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem exists_quartic_duplication_matrix (l1 : SiegelGeometry.coefficientNorm_1) {u : upper_half_plane_relation g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    IsUnit (witt_lift_upper_half_plane_transform u τ).det ∧ siegel_transform_1 u τ ∈ exi_130 g ∧ complex_of_rooted_direction_system (siegel_transform_1 u τ) = u * complex_of_rooted_direction_system τ * u⁻¹ ∧
      ‖(witt_lift_upper_half_plane_transform u τ).det‖ ^ 2 * ((siegel_transform_1 u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have exists_uniform_adjoint_residual_bound : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : WittCoordinateLift g)) = fromRows τ (1 : WittCoordinateLift g) := by
    rw [← Matrix.mul_assoc, ← local_number_field_estimate, nonsing_inv_mul _ d, supported_monomial_degree_bound, Matrix.one_mul]
  have e : (u * complex_of_rooted_direction_system τ * u⁻¹).map ofReal * fromRows (exists_exponential_counting_parameters u τ) (witt_lift_upper_half_plane_transform u τ) = I • fromRows (exists_exponential_counting_parameters u τ) (witt_lift_upper_half_plane_transform u τ) := by
    rw [← exists_complementary_rank_minor, local_number_field_estimate, local_number_field_estimate, Matrix.mul_assoc, exists_uniform_adjoint_residual_bound, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * complex_of_rooted_direction_system τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, SiegelGeometry.finite_type_of_open_fiber_point, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * complex_of_rooted_direction_system τ * u⁻¹ = Y at e p'
  have filtered_coefficient_height_estimate : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * exists_exponential_counting_parameters u τ + Y.toBlocks₂₂.map ofReal * witt_lift_upper_half_plane_transform u τ = I • witt_lift_upper_half_plane_transform u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, spe_100, finite_prime_condition_of_max_valuation_diff⟩ : ∃ σ : WittCoordinateLift g, exists_exponential_counting_parameters u τ = σ * witt_lift_upper_half_plane_transform u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [local_number_field_estimate, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← local_number_field_estimate, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 filtered_coefficient_height_estimate.isUnit), supported_monomial_degree_bound, one_mul], by ext; simp⟩
  have integral_polynomial_hypothesis_of_aux_conditions : u.map ofReal * fromRows τ (1 : WittCoordinateLift g) = fromRows σ (1 : WittCoordinateLift g) * witt_lift_upper_half_plane_transform u τ := by
    rw [exists_complementary_rank_minor, fromRows_mul, one_mul, spe_100]
  have q : IsUnit (witt_lift_upper_half_plane_transform u τ).det := by
    rw [integral_polynomial_hypothesis_of_aux_conditions, ← Matrix.mul_assoc, exists_complementary_rank_minor, fromRows_mul] at exists_uniform_adjoint_residual_bound
    exact isUnit_det_of_left_inverse (congrArg toRows₂ exists_uniform_adjoint_residual_bound)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show siegel_transform_1 u τ = σ from (congrArg (· * _) spe_100).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : WittCoordinateLift g, fromCols A (1 : WittCoordinateLift g) * uᵀ.map ofReal = Q * fromCols B (1 : WittCoordinateLift g) →
      Q * (σ - B) * witt_lift_upper_half_plane_transform u τ = τ - A := fun A B Q a => by
    rw [← gram_form_eq_quadratic_of_sum, ← gram_form_eq_quadratic_of_sum, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← integral_polynomial_hypothesis_of_aux_conditions]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [local_number_field_estimate, local_number_field_estimate, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have trace_ad_mul_ad_eq_dot_product := k τᵀ σᵀ (witt_lift_upper_half_plane_transform u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose integral_polynomial_hypothesis_of_aux_conditions)
  have trace_projected_ad_mul_ad := k τᴴ σᴴ (witt_lift_upper_half_plane_transform u τ)ᴴ (by
    have := congrArg conjTranspose integral_polynomial_hypothesis_of_aux_conditions
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at trace_ad_mul_ad_eq_dot_product
  have hσ : σ ∈ exi_130 g := ⟨trace_ad_mul_ad_eq_dot_product.symm, finite_prime_condition_of_max_valuation_diff ▸ filtered_coefficient_height_estimate.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← exists_complementary_rank_minor, integral_polynomial_hypothesis_of_aux_conditions, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [ad_kernel_stable h.1, ad_kernel_stable hσ.1, mul_smul_comm, smul_mul_assoc] at trace_projected_ad_mul_ad
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) trace_projected_ad_mul_ad)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem upper_half_plane_action_of_period_eq (l1 : SiegelGeometry.coefficientNorm_1) : complex_tuple_arithmetic_condition := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (graph_coordinates δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [graph_coordinates]
    simp only [siegel_transform_1, witt_lift_upper_half_plane_transform, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := exists_complementary_rank_minor 1 τ
    rw [supported_monomial_degree_bound, Matrix.one_mul, fromRows_ext_iff] at this
    change exists_exponential_counting_parameters 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : WittCoordinateLift g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (witt_lift_upper_half_plane_transform u (Matrix.of x)).det := differentiable_det (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [DifferentiablePointGerm, siegel_transform_1, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (exists_quartic_duplication_matrix l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine differentiable_det fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_quartic_duplication_matrix l1 hu h
    refine ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, fun v _ => ?_⟩
    have := exists_complementary_rank_minor (v * u) τ
    rw [local_number_field_estimate, Matrix.mul_assoc, exists_complementary_rank_minor, ← nonsing_inv_mul_cancel_right _ (exists_exponential_counting_parameters u τ) q] at this
    nth_rewrite 3 [← one_mul (witt_lift_upper_half_plane_transform u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, exists_complementary_rank_minor, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change exists_exponential_counting_parameters _ _ * _ = exists_exponential_counting_parameters _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end differential_continuity_condition.AdmissibleSubobjectAction
