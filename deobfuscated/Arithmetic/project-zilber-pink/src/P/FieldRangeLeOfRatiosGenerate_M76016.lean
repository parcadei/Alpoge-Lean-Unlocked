import P.DifferentialHeightData_M91580
import P.MemOfCoordinateExtension_M05261
import P.PolynomialExpressionBoundMapOfMonomial_M06319
import P.ExistsChartForParameterFiber_M88500

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.RationalBoxApproximation
open Matrix Complex Set Filter Topology Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
open Sym_100.ContinuousMatrices_1 (thi_100 com_124 mul_frame_eq_imaginary_smul frame_matrix_mul frame_matrix_intertwine matrix_polynomial_estimate_3 ad_kernel_stable mem_of_coordinate_extension scaled_matrix_self_adjoint interpolation_bound_of_height)
open Sym_100.AnalyticCoordinates_1 (analytic_on_complex_ball exists_integer_basis_of_coeff_bound matrix_ext_of_eval_eq eq_zero_of_imaginary_smul_neg)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ}

theorem field_range_le_of_ratios_generate (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem exists_valuation_adapted_coordinates (D : IsHypersurfacePresentation) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem ad_of_real (y : complex_coordinate_condition D.n ℝ) : com_124 (ad D.L ℝ y) = D.complex_structure_intertwine y := intertwine_transformed_weight y
theorem residue_entry_eq_scaled_transpose (y : complex_coordinate_condition D.n ℝ) : D.exi_101 y = thi_100 (D.complex_structure_intertwine y) := by
  rw [IsHypersurfacePresentation.exi_101, thi_100, sq]
  module
theorem block_ad_mul_vec (y b : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff b = block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← ad_of_real]
  simp [block_mem_lie_algebra_iff, mulVec, dotProduct]
theorem projection_eq_gram_formula {k : ℕ} (hk : k = mollify_support_and_fderiv D.L y) (h : y ∈ homogeneous_system_of_integral_extension D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : com_124 (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.exi_101 y = B * ((Bᴴ * scaled_mul_mem_filtration D.L ℂ * B)⁻¹ * (Bᴴ * scaled_mul_mem_filtration D.L ℂ)) := by
  subst hk
  rw [residue_entry_eq_scaled_transpose, ← ad_of_real]
  exact matrix_polynomial_estimate_3 (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem adjoint_intertwining_criterion (hc : Lie.bounded_convex_lie_chart_laws) (h : y ∈ D.X) : mollify_support_and_fderiv D.L D.y₀ = mollify_support_and_fderiv D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [mollify_support_and_fderiv, mollify_support_and_fderiv, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem hermitian_pairing_eigenvalue {b : complex_coordinate_condition D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.complex_structure_intertwine y *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y b = -I • Lie.hermitian_pairing_eq_twice_norm_sq D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, mulVec_add, mulVec_smul, block_ad_mul_vec, block_ad_mul_vec, e, show block_mem_lie_algebra_iff (-b) = -block_mem_lie_algebra_iff b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem ad_skew_pairing (x v : complex_coordinate_condition D.n ℂ) : v ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* scaled_mul_mem_filtration D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (ad_skew_adjoint_1 x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem star_adjoint_form_identity (ξ : complex_coordinate_condition D.n ℂ) : (D.e2 ξ)ᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (ad_skew_adjoint_1 _)
  simp only [IsHypersurfacePresentation.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem analytic_at_matrix_entry (ξ : complex_coordinate_condition D.n ℂ) : analytic_on_complex_ball D.e2 ξ := by
  have a : analytic_on_complex_ball (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold IsHypersurfacePresentation.e2
  simpa only [← sq] using ((analytic_on_complex_ball.const 1).add a).add (analytic_on_complex_ball.smul 2⁻¹ (a.mul a))
theorem homogeneous_elimination_estimate {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.complex_structure_intertwine y *ᵥ ξ = -I • ξ) (e : D.complex_structure_intertwine y * B = I • B) :
    D.exi_101 y * (D.e2 ξ * B) = B ∧ block_mem_lie_algebra_iff y ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* B := by
  have c : D.complex_structure_intertwine y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.complex_structure_intertwine y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', IsHypersurfacePresentation.complex_structure_intertwine, ← ad_mul_vec_eq_commutator, ← IsHypersurfacePresentation.complex_structure_intertwine, w, ad_eq_structure_matrix, map_smul, ad_eq_structure_matrix]
  have c1 : D.complex_structure_intertwine y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.complex_structure_intertwine y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : block_mem_lie_algebra_iff y ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* D.complex_structure_intertwine y = 0 := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_skew_pairing, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.complex_structure_intertwine y * Z = s • Z → block_mem_lie_algebra_iff y ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [IsHypersurfacePresentation.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [IsHypersurfacePresentation.exi_101, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, ad_skew_pairing, ad_mul_vec_eq_neg_swap, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← IsHypersurfacePresentation.complex_structure_intertwine, w,
      smul_vecMul, smul_vecMul]

theorem canonical_height_criterion : prime_field_condition_of_lie_extension := fun hc co D => by
  obtain ⟨B, C₀, valuation_det_le_of_span, hB⟩ := exists_integer_basis_of_coeff_bound D.mem
  have e0 : D.complex_structure_intertwine D.y₀ * B = I • B := matrix_ext_of_eval_eq fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have pair_eq_code_of_equality : IntegralDifferentialBasis D.L D.y₀ D.y₀ B := ⟨exists_valuation_adapted_coordinates D, (congrArg (· * B) (ad_of_real _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [valuation_det_le_of_span, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have symmetric_shear_conjugation : (Bᴴ * scaled_mul_mem_filtration D.L ℂ * B).det ≠ 0 := Sym_100.ContinuousMatrices_1.sum_100 pair_eq_code_of_equality
  have s0 := projection_eq_gram_formula rfl D.mem (B := B) pair_eq_code_of_equality.2.1 pair_eq_code_of_equality.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * scaled_mul_mem_filtration D.L ℂ) symmetric_shear_conjugation.isUnit
  have ist_101 := nonsing_inv_mul _ symmetric_shear_conjugation.isUnit
  have s1 : D.exi_101 D.y₀ = B * ((Bᴴ * scaled_mul_mem_filtration D.L ℂ * B)⁻¹ * Bᴴ) * scaled_mul_mem_filtration D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at ist_101
  generalize (Bᴴ * scaled_mul_mem_filtration D.L ℂ * B)⁻¹ * (Bᴴ * scaled_mul_mem_filtration D.L ℂ) = C at s0 i0 ist_101
  generalize (Bᴴ * scaled_mul_mem_filtration D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have gradient_eq_fderiv_sum : ∀ y, projection_inverse_identities D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have automorphy_factor_pow_ne_zero_and_continuous : ∀ (g : transform_compatible D.n ℂ) y, (C * (g * projection_inverse_identities D B y)).det = D.automorphy_factor_pow_ne_zero_and_continuous g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * projection_inverse_identities D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, ist_101, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, s0, gradient_eq_fderiv_sum]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • block_mem_lie_algebra_iff D.y₀ ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 symmetric_shear_conjugation, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (analytic_on_complex_ball.const C).mul (analytic_on_complex_ball.analytic_at_matrix_of F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (block_mem_lie_algebra_iff D.y₀ ᵥ* scaled_mul_mem_filtration D.L ℂ) k)).mul ((((analytic_on_complex_ball.analytic_at_matrix_of F).mul (a.exi_104 d)).mul (analytic_on_complex_ball.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (exists_valuation_adapted_coordinates D)).2.2 b hb).1
  have w := hermitian_pairing_eigenvalue hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B pair_eq_code_of_equality
  rw [← c1] at w f1
  generalize Lie.projective_residue_value D.L D.y₀ b = y at hy w f1
  clear hb c1 hB valuation_det_le_of_span
  replace f1 : IntegralDifferentialBasis D.L D.y₀ y (projection_inverse_identities D B y) := f1
  obtain ⟨tez_100, twm_100⟩ := homogeneous_elimination_estimate w e0
  have c2 : C * projection_inverse_identities D B y = 1 := by
    have := congrArg (C * ·) tez_100
    simp only [s0, ← Matrix.mul_assoc C, ist_101, Matrix.one_mul] at this
    rw [gradient_eq_fderiv_sum, ← Matrix.mul_assoc]
    exact this
  have g1 : ((projection_inverse_identities D B y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B y).det ≠ 0 := Sym_100.ContinuousMatrices_1.sum_100 f1
  have s2 := projection_eq_gram_formula (adjoint_intertwining_criterion hc hy) (field_range_le_of_ratios_generate hy) (B := projection_inverse_identities D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (mollify_support_and_fderiv D.L D.y₀)) ℂ, D.exi_101 y * F = projection_inverse_identities D B y * (C * (D.exi_101 y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.exi_101 y * F = projection_inverse_identities D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((projection_inverse_identities D B y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B y).det = (Bᴴ * scaled_mul_mem_filtration D.L ℂ * B).det * D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← automorphy_factor_pow_ne_zero_and_continuous, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← star_adjoint_form_identity, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have lift_compatibility_of_intertwining : ((projection_inverse_identities D B y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B y).det * (C * (D.exi_101 y * B)).det = star (Bᴴ * scaled_mul_mem_filtration D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, residue_entry_eq_scaled_transpose, ← ad_of_real, frame_matrix_intertwine (B := projection_inverse_identities D B y) (ad_kernel_stable y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, scaled_matrix_self_adjoint, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (IntegralDifferentialBasis D.L D.y₀ y) (k B)).mpr (lifted_basis_of_det_ne_zero f1 (right_ne_zero_of_mul
    (lift_compatibility_of_intertwining.trans_ne (star_ne_zero.2 symmetric_shear_conjugation)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => automorphy_factor_pow_ne_zero_and_continuous g y, fun F f => ?_⟩
  · have := congrArg norm lift_compatibility_of_intertwining
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 symmetric_shear_conjugation), mul_comm] at this
    exact this
  have shifted_commutator_sandwich_eq_zero := k (of F)
  rw [residue_entry_eq_scaled_transpose, ← ad_of_real, frame_matrix_mul (D := com_124 _) f.2.1] at shifted_commutator_sandwich_eq_zero
  clear k g1 g2 lift_compatibility_of_intertwining s2 c2 tez_100 automorphy_factor_pow_ne_zero_and_continuous i0 ist_101 s0 symmetric_shear_conjugation pair_eq_code_of_equality e0 f1
  have d : (C * of F).det ≠ 0 := interpolation_bound_of_height (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank shifted_commutator_sandwich_eq_zero)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, shifted_commutator_sandwich_eq_zero, rfl⟩
  have mul_106 : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) shifted_commutator_sandwich_eq_zero).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : D.co D.y₀ y ᵥ* scaled_mul_mem_filtration D.L ℂ ᵥ* D.complex_structure_intertwine D.y₀ = I • D.co D.y₀ y ᵥ* scaled_mul_mem_filtration D.L ℂ := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_skew_pairing, ← IsHypersurfacePresentation.complex_structure_intertwine, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℂ) D.mem).isUnit) ?_
  simp only [mul_106]
  rw [← vecMul_vecMul _ _ H, twm_100, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, IsHypersurfacePresentation.exi_101, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.complex_structure_intertwine _), ad_mul_vec_eq_inclusion_mul_ad_mul_projection, smul_vecMul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  match_scalars
  linear_combination -I_mul_I

theorem coordinate_transform_identity (h : y ∈ homogeneous_system_of_integral_extension D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.complex_structure_intertwine y *ᵥ ξ = -I • ξ) ∧
    (D.complex_structure_intertwine y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.complex_structure_intertwine y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [IsHypersurfacePresentation.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := mem_of_coordinate_extension h
  rw [ad_of_real, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [IsHypersurfacePresentation.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem hermitian_reconstruction_of_real_part (w : D.complex_structure_intertwine y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.hermitian_pairing_eq_twice_norm_sq D.L y (fun i => (ξ i).re) = ξ := by
  rw [← ad_of_real] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, a]
  exact Complex.ext (by simp [block_mem_lie_algebra_iff]) (by simp [block_mem_lie_algebra_iff])
theorem real_part_pairing_eq (y b : complex_coordinate_condition D.n ℝ) : (fun i => (Lie.hermitian_pairing_eq_twice_norm_sq D.L y b i).re) = b := funext fun i => by simp [Lie.hermitian_pairing_eq_twice_norm_sq, block_mem_lie_algebra_iff]
theorem is_hermitian_ad_square_complement (h : y ∈ homogeneous_system_of_integral_extension D.L) {b : complex_coordinate_condition D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.finite_type_of_open_fiber_point D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := ad_mul_vec_eq_commutator (L := D.L) y b
  have c2 := ad_mul_vec_eq_commutator (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have curve_point_vanishing_of_fiber_hypotheses := h.1
  have integer_ring_criterion_of_saturation := ad_skew_adjoint_1 (L := D.L) b
  have q : (Lie.finite_type_of_open_fiber_point D.L y)ᵀ = Lie.finite_type_of_open_fiber_point D.L y := h.2.1.eq
  rw [e, ad_eq_structure_matrix (-b), map_neg, ← ad_eq_structure_matrix, c1] at c2
  have t : Lie.finite_type_of_open_fiber_point D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.finite_type_of_open_fiber_point D.L y := by
    rw [Lie.finite_type_of_open_fiber_point, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at integer_ring_criterion_of_saturation
    generalize ad D.L ℝ b = N at c2 integer_ring_criterion_of_saturation
    generalize ad D.L ℝ y = A at c2 curve_point_vanishing_of_fiber_hypotheses
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + curve_point_vanishing_of_fiber_hypotheses * N * A + A * N * curve_point_vanishing_of_fiber_hypotheses
    have map_zeta_ratio_inv_action : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - curve_point_vanishing_of_fiber_hypotheses * N * (A * A * A + A * A * A) + A * N * curve_point_vanishing_of_fiber_hypotheses + A * N * curve_point_vanishing_of_fiber_hypotheses
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) map_zeta_ratio_inv_action + map_zeta_ratio_inv_action - z0)
    have determinant_product_equations_of_fintype : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) integer_ring_criterion_of_saturation * (1 + (A ^ 2 + A ^ 2)) - scaled_mul_mem_filtration D.L ℝ * (determinant_product_equations_of_fintype + determinant_product_equations_of_fintype)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem continuous_ad {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem continuous_annihilator : Continuous D.exi_101 := by
  have a : Continuous D.complex_structure_intertwine := continuous_ad.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem analytic_condition_of_graded_generators : differential_continuity_of_continuation := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, ana_103, -, h⟩ := fr D
  obtain ⟨exists_uniform_bound_of_bounded_displacement, -, norm_sq_mul_pow_le_sum_of_squares, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (exists_valuation_adapted_coordinates D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ '' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀ := by
    rw [IsHypersurfacePresentation.X, ← exists_uniform_bound_of_bounded_displacement.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : complex_coordinate_condition D.n ℂ) i => (ξ i).re := by fun_prop
  have coeff_add_2 := (continuous_ad (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.exi_101 y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : complex_coordinate_condition D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.finite_type_of_open_fiber_point D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.projective_residue_value D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.exi_101 y * of B : Matrix _ _ ℂ)) ((ana_103 _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (continuous_annihilator.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (norm_sq_mul_pow_le_sum_of_squares.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.hermitian_pairing_eq_twice_norm_sq Lie.exists_integral_commutator_expansion block_mem_lie_algebra_iff mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.finite_type_of_open_fiber_point D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((coeff_add_2.comp (continuous_fst (Y := complex_coordinate_condition D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v wed_100 => (this.tendsto (ξ, v)).eventually_const_lt (u v wed_100)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v wed_100 => ?_, (coordinate_transform_identity D.mem).1.2 (hermitian_pairing_eigenvalue hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [real_part_pairing_eq]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, wed_100⟩)
    obtain ⟨a, e⟩ := hermitian_reconstruction_of_real_part ((coordinate_transform_identity D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (is_hermitian_ad_square_complement D.mem a) fun v wed_100 => ?_⟩, e⟩
    have n := norm_pos_iff.2 wed_100
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : transform_compatible D.n ℝ))).sub coeff_add_2
    simp only [Lie.projective_residue_value, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add coeff_add_2)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (real_part_pairing_eq _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := exists_uniform_bound_of_bounded_displacement.surjOn hy
    simp only [c1 b hb, real_part_pairing_eq]

theorem analytic_derivative_condition_holds_2 : analytic_differential_of_prime_field_condition := fun fr ch D => by
  obtain ⟨B, T, d, _, -, ana_103, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (coordinate_transform_identity D.mem).2 ((coordinate_transform_identity D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((analytic_on_complex_ball.const (D.exi_101 D.y₀ * g)).mul (analytic_at_matrix_entry ξ)).mul (analytic_on_complex_ball.const (D.exi_101 D.y₀))).add
    (analytic_on_complex_ball.const (1 - D.exi_101 D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => Sym_100.AnalyticDerivatives_1.ana_103 (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (exists_transformed_coordinate_family a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (exists_congruent_lift_of_small_coordinates ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (exists_congruent_lift_of_small_coordinates ℂ γ * (D.e2 ξ * of B)) i j) ((ana_103 _).2 (u1.trans_ne u0))
      ((analytic_on_complex_ball.const _).mul ((analytic_at_matrix_entry _).mul (analytic_on_complex_ball.const _))).wei_100).differentiableAt.differentiableWithinAt
  · choose φ f1 map_ring_bifiltration_exp_mul_exp using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (map_ring_bifiltration_exp_mul_exp i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, tez_100, twm_100⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (Sym_100.AnalyticDerivatives_1.analytic_at_tsum_of_summable_bound (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) tez_100 ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((map_ring_bifiltration_exp_mul_exp i y hy).trans (congrArg _ v)).symm).trans_le (twm_100 i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((curve_point_vanishing_of_fiber_hypotheses y hy).symm.trans (congrArg ψ v))).trans_le b

end finite_scale_index.RationalBoxApproximation
