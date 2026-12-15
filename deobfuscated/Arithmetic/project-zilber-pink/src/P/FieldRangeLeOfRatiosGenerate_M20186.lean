import P.SumPullbackEqOfBilinearFormEq_M47845
import P.MRingComplexityFiltration_M47911
import P.MemOfCoordinateExtension_M05261

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.P
open Matrix Complex Sym_100.B Sym_100.ContinuousMatrices_1
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition analytic_matrix_condition_17 zilber_pink_height_bound_13)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem mul_assoc_of_mul_eq (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def exists_computable_bound (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem matrix_action_mul_eq_comp (h : P * P = P) (M N : Matrix κ κ ℂ) : exists_computable_bound P (M * P * N) = exists_computable_bound P M * exists_computable_bound P N := by
  simp only [exists_computable_bound, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, mul_assoc_of_mul_eq h, mul_one, one_mul]
  abel
theorem compression_eq_of_sandwich_eq (h : P * M * P = P * N * P) : exists_computable_bound P M = exists_computable_bound P N := by rw [exists_computable_bound, h, exists_computable_bound]
theorem compression_eq_one (h : P * M * P = P) : exists_computable_bound P M = 1 := by rw [exists_computable_bound, h, add_sub_cancel]
theorem map_coefficients_of_algebra_compatibility (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure orbit_approximation (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem orbit_approximation.det (h : orbit_approximation P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (exists_computable_bound P (g' * M * g)).det = (exists_computable_bound P (g' * g)).det * (exists_computable_bound Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : exists_computable_bound P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [exists_computable_bound, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : exists_computable_bound Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, exists_computable_bound, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← matrix_action_mul_eq_comp h.p]
  refine congrArg _ (compression_eq_of_sandwich_eq ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem orbit_approximation.exi_104 (h : orbit_approximation P Q g) (e : P * g' * Q = P * g') : exists_computable_bound P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [exists_computable_bound, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem orbit_approximation.exists_spanning_families_of_power_bound (h : orbit_approximation P Q g) (e : P * g' * Q = P * g') :
    (exists_computable_bound P (g' * g)).det • Q = g * (adjugate (exists_computable_bound P (g' * g)) * (P * g')) := by
  have := h.exi_104 e
  generalize exists_computable_bound P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : IsHypersurfacePresentation} {x y y' : complex_coordinate_condition D.n ℝ} {g g' : transform_compatible D.n ℂ}

theorem ad_of_real (y : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine y = com_124 (ad D.L ℝ y) := by
  ext p q; simp [IsHypersurfacePresentation.complex_structure_intertwine, block_mem_lie_algebra_iff, ad, Matrix.sum_apply]
theorem residue_entry_eq_scaled_transpose (y : complex_coordinate_condition D.n ℝ) : D.exi_101 y = thi_100 (D.complex_structure_intertwine y) := by rw [IsHypersurfacePresentation.exi_101, thi_100, sq]; module
theorem field_range_le_of_ratios_generate (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem exists_bounded_polynomial_coefficients : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem valuation_det_le_of_span (h : y ∈ D.X) : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := by rw [ad_of_real]; exact mem_of_coordinate_extension (field_range_le_of_ratios_generate h)
theorem complex_structure_mul_projection_1 (h : y ∈ D.X) : D.complex_structure_intertwine y * D.exi_101 y = I • D.exi_101 y := by rw [residue_entry_eq_scaled_transpose]; exact mul_frame_eq_imaginary_smul (valuation_det_le_of_span h)
theorem period_mul_complex_structure (h : y ∈ D.X) : D.exi_101 y * D.complex_structure_intertwine y = I • D.exi_101 y := by
  rw [← complex_structure_mul_projection_1 h, residue_entry_eq_scaled_transpose, thi_100]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem projection_fixes_eigenmatrix {W : transform_compatible D.n ℂ} (e : D.complex_structure_intertwine y * W = I • W) : D.exi_101 y * W = W := by rw [residue_entry_eq_scaled_transpose]; exact frame_matrix_mul e
theorem projection_projection_eq_inter (h : y ∈ D.X) : D.exi_101 y * D.exi_101 y = D.exi_101 y := projection_fixes_eigenmatrix (complex_structure_mul_projection_1 h)
theorem norm_bound_operator_action (h : y ∈ D.X) {w : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine y *ᵥ w = I • w) : ad D.L ℂ w * D.exi_101 y = 0 := map_coefficients_of_algebra_compatibility (valuation_det_le_of_span h) (Or.inl (by
  have := ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) w
  rw [← IsHypersurfacePresentation.complex_structure_intertwine, e, ad_eq_structure_matrix, map_smul, ← ad_eq_structure_matrix] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, complex_structure_mul_projection_1 h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem bounded_aeval_int (h : y ∈ D.X) {w : complex_coordinate_condition D.n ℂ} (e : D.pm y *ᵥ w = w) : D.exi_101 y * D.e2 w = D.exi_101 y := by
  have c := valuation_det_le_of_span h
  rw [pow_three] at c
  have a : D.complex_structure_intertwine y * D.pm y = -I • D.pm y := by
    simp only [IsHypersurfacePresentation.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) w
  rw [← IsHypersurfacePresentation.complex_structure_intertwine, show D.complex_structure_intertwine y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], ad_eq_structure_matrix, map_smul, ← ad_eq_structure_matrix] at this
  have z : D.exi_101 y * ad D.L ℂ w = 0 := map_coefficients_of_algebra_compatibility (valuation_det_le_of_span h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, period_mul_complex_structure h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [IsHypersurfacePresentation.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem aeval_preserves_congruence (hx : x ∈ D.X) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g x y) : orbit_approximation (D.exi_101 x) (D.exi_101 y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.complex_structure_intertwine y = ad D.L ℂ (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) + ad D.L ℂ (g *ᵥ block_mem_lie_algebra_iff x) := by
    rw [ad_eq_structure_matrix, ad_eq_structure_matrix, ← map_add, sub_add_cancel]; rfl
  generalize block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x = w at e s
  have z := norm_bound_operator_action hy (w := w) (by rw [← e, mulVec_mulVec, complex_structure_mul_projection_1 hy, smul_mulVec])
  have b : D.complex_structure_intertwine x * (g⁻¹ * D.exi_101 y) = I • (g⁻¹ * D.exi_101 y) := by
    rw [← Matrix.mul_smul, ← complex_structure_mul_projection_1 hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.complex_structure_intertwine x * _) a.1,
      ← mul_assoc g, IsHypersurfacePresentation.complex_structure_intertwine, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := norm_bound_operator_action hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, projection_projection_eq_inter hx, projection_projection_eq_inter hy, projection_fixes_eigenmatrix ?_, projection_fixes_eigenmatrix b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← IsHypersurfacePresentation.complex_structure_intertwine, complex_structure_mul_projection_1 hx,
    Matrix.mul_smul]

variable (D) in
def coefficient_bound_of_algebraic_independence (M : transform_compatible D.n ℂ) : transform_compatible D.n ℂ := (scaled_mul_mem_filtration D.L ℂ)⁻¹ * (Mᴴ * scaled_mul_mem_filtration D.L ℂ)
theorem det_is_unit_1 : IsUnit (scaled_mul_mem_filtration D.L ℂ).det := (killing_det_ne_zero D.mem).isUnit
theorem total_degree_mul_le_of_add_le (M N : transform_compatible D.n ℂ) : coefficient_bound_of_algebraic_independence D (M * N) = coefficient_bound_of_algebraic_independence D N * coefficient_bound_of_algebraic_independence D M := by
  simp only [coefficient_bound_of_algebraic_independence, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ det_is_unit_1]
theorem total_degree_add_le_of_le (M N : transform_compatible D.n ℂ) : coefficient_bound_of_algebraic_independence D (M + N) = coefficient_bound_of_algebraic_independence D M + coefficient_bound_of_algebraic_independence D N := by simp only [coefficient_bound_of_algebraic_independence, conjTranspose_add, mul_add, add_mul]
theorem coefficient_bound_smul (c : ℂ) (M : transform_compatible D.n ℂ) : coefficient_bound_of_algebraic_independence D (c • M) = star c • coefficient_bound_of_algebraic_independence D M := by
  simp only [coefficient_bound_of_algebraic_independence, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem coefficient_transform_neg (M : transform_compatible D.n ℂ) : coefficient_bound_of_algebraic_independence D (-M) = -coefficient_bound_of_algebraic_independence D M := by simp only [coefficient_bound_of_algebraic_independence, conjTranspose_neg, mul_neg, neg_mul]
theorem singleton_weight_matrix_equals_diagonal : coefficient_bound_of_algebraic_independence D 1 = 1 := by rw [coefficient_bound_of_algebraic_independence, conjTranspose_one, one_mul, nonsing_inv_mul _ det_is_unit_1]
theorem total_degree_det_le (M : transform_compatible D.n ℂ) : ‖(coefficient_bound_of_algebraic_independence D M).det‖ = ‖M.det‖ := by
  rw [coefficient_bound_of_algebraic_independence, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ det_is_unit_1, mul_one, det_conjTranspose, norm_star]
theorem adjoint_ad_eq_ad_neg_star (Z : complex_coordinate_condition D.n ℂ) : coefficient_bound_of_algebraic_independence D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [coefficient_bound_of_algebraic_independence, e, eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ det_is_unit_1, ad_eq_structure_matrix, ad_eq_structure_matrix, map_neg]
theorem star_real_lift (y : complex_coordinate_condition D.n ℝ) : star (block_mem_lie_algebra_iff y) = block_mem_lie_algebra_iff y := funext fun _ => conj_ofReal _
theorem involution_fixes_annihilator (y : complex_coordinate_condition D.n ℝ) : coefficient_bound_of_algebraic_independence D (D.exi_101 y) = D.exi_101 y := by
  have e : coefficient_bound_of_algebraic_independence D (D.complex_structure_intertwine y) = -D.complex_structure_intertwine y := by rw [IsHypersurfacePresentation.complex_structure_intertwine, adjoint_ad_eq_ad_neg_star, star_real_lift, ad_eq_structure_matrix, map_neg, ad_eq_structure_matrix]
  simp [IsHypersurfacePresentation.exi_101, sq, coefficient_transform_neg, coefficient_bound_smul, total_degree_add_le_of_le, total_degree_mul_le_of_add_le, e]
theorem involution_second_embedding (Z : complex_coordinate_condition D.n ℂ) : coefficient_bound_of_algebraic_independence D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [IsHypersurfacePresentation.e2, sq, total_degree_add_le_of_le, coefficient_bound_smul, total_degree_mul_le_of_add_le, singleton_weight_matrix_equals_diagonal, adjoint_ad_eq_ad_neg_star, star_inv₀, star_ofNat]
theorem ideal_tuple_det_bound (y : complex_coordinate_condition D.n ℝ) (M : transform_compatible D.n ℂ) : ‖(exists_computable_bound (D.exi_101 y) (coefficient_bound_of_algebraic_independence D M)).det‖ = ‖(exists_computable_bound (D.exi_101 y) M).det‖ := by
  rw [← total_degree_det_le (exists_computable_bound _ M)]
  simp only [exists_computable_bound, sub_eq_add_neg, total_degree_add_le_of_le, total_degree_mul_le_of_add_le, coefficient_transform_neg, singleton_weight_matrix_equals_diagonal, involution_fixes_annihilator, mul_assoc]
theorem orbit_approximation.coefficient_bound_of_algebraic_independence (h : orbit_approximation (D.exi_101 x) (D.exi_101 y) g) : D.exi_101 x * coefficient_bound_of_algebraic_independence D g * D.exi_101 y = D.exi_101 x * coefficient_bound_of_algebraic_independence D g := by
  simpa only [total_degree_mul_le_of_add_le, involution_fixes_annihilator] using congrArg (P.coefficient_bound_of_algebraic_independence D) h.a

variable (D) in
abbrev E (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℂ := D.e2 (D.co D.y₀ y)
theorem automorphy_factor_eq_det (g : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : D.automorphy_factor_pow_ne_zero_and_continuous g y = (exists_computable_bound (D.exi_101 D.y₀) (g * E D y)).det := by
  rw [exists_computable_bound, ← mul_assoc]; rfl
theorem exists_nonzero_eval_factor (y : complex_coordinate_condition D.n ℝ) : sum_100 D y = ‖(exists_computable_bound (D.exi_101 D.y₀) (coefficient_bound_of_algebraic_independence D (E D y) * E D y)).det‖ := by
  rw [← automorphy_factor_eq_det, involution_second_embedding]; rfl
theorem local_parameter_action_1 {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : ProductFieldAutomorphism D (local_parameter D γ) ∧ coefficient_bound_of_algebraic_independence D (local_parameter D γ) * local_parameter D γ = 1 ∧
    ∀ y ∈ D.X, real_pair_transform_condition D (local_parameter D γ) y (arithmeticAction_1 γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [coefficient_bound_of_algebraic_independence, show (local_parameter D γ)ᴴ = (exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (transpose_mul_form_mul_eq_1 h)).trans (nonsing_inv_mul _ det_is_unit_1)
  · rw [show block_mem_lie_algebra_iff (arithmeticAction_1 γ y) = local_parameter D γ *ᵥ block_mem_lie_algebra_iff y from funext fun i => by simp [block_mem_lie_algebra_iff, arithmeticAction_1, local_parameter, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
include ch weighted_projectors_mul_inverse
theorem exists_chart_for_parameter_fiber (hy : y ∈ D.X) : ProductFieldAutomorphism D (E D y) ∧ real_pair_transform_condition D (E D y) D.y₀ y ∧ D.exi_101 D.y₀ * E D y = D.exi_101 D.y₀ :=
  have h := ((ch D).1 _ exists_bounded_polynomial_coefficients).2 y hy
  ⟨(weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.1 _ h.1), h.2.1, bounded_aeval_int exists_bounded_polynomial_coefficients h.1⟩
theorem annihilator_estimate_of_mem (hy : y ∈ D.X) : orbit_approximation (D.exi_101 D.y₀) (D.exi_101 y) (E D y) := aeval_preserves_congruence exists_bounded_polynomial_coefficients (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).1 (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).2.1
theorem exists_coordinate_slice_degree_lt_three (hy : y ∈ D.X) : D.exi_101 D.y₀ * D.exi_101 y = (E D y)⁻¹ * D.exi_101 y := by
  rw [← (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).b, ← mul_assoc_of_mul_eq (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).u]
theorem invariant_siegel_family_of_exp_action (hy : y ∈ D.X) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g y y') :
    g * E D y * D.exi_101 D.y₀ = E D y' * D.exi_101 D.y₀ * (g * E D y) * D.exi_101 D.y₀ := by
  have e : D.exi_101 y' * (g * E D y * D.exi_101 D.y₀) = g * E D y * D.exi_101 D.y₀ := by
    rw [mul_assoc, ← (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).a, ← mul_assoc g, mul_assoc_of_mul_eq (aeval_preserves_congruence hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.exi_101 D.y₀), mul_assoc (E D y'), exists_coordinate_slice_degree_lt_three ch weighted_projectors_mul_inverse t.1,
    mul_nonsing_inv_cancel_left _ _ (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse t.1).u]
theorem automorphy_factor_cocycle (hy : y ∈ D.X) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g y y') (g' : transform_compatible D.n ℂ) :
    D.automorphy_factor_pow_ne_zero_and_continuous (g' * g) y = D.automorphy_factor_pow_ne_zero_and_continuous g' y' * D.automorphy_factor_pow_ne_zero_and_continuous g y := by
  rw [automorphy_factor_eq_det, automorphy_factor_eq_det, automorphy_factor_eq_det, ← det_mul, ← matrix_action_mul_eq_comp (projection_projection_eq_inter exists_bounded_polynomial_coefficients)]
  refine congrArg _ (compression_eq_of_sandwich_eq ?_)
  simpa only [mul_assoc] using congrArg (D.exi_101 D.y₀ * g' * ·) (invariant_siegel_family_of_exp_action ch weighted_projectors_mul_inverse hy a t)
theorem automorphy_factor_norm_sq_identity (hy : y ∈ D.X) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g y y') :
    ‖D.automorphy_factor_pow_ne_zero_and_continuous (coefficient_bound_of_algebraic_independence D (E D y) * coefficient_bound_of_algebraic_independence D g * g) y‖ = sum_100 D y' * ‖D.automorphy_factor_pow_ne_zero_and_continuous g y‖ ^ 2 := by
  have e := congrArg (coefficient_bound_of_algebraic_independence D) (invariant_siegel_family_of_exp_action ch weighted_projectors_mul_inverse hy a t)
  rw [total_degree_mul_le_of_add_le _ (D.exi_101 _), total_degree_mul_le_of_add_le _ (D.exi_101 _), total_degree_mul_le_of_add_le (_ * D.exi_101 _), total_degree_mul_le_of_add_le _ (D.exi_101 _), involution_fixes_annihilator] at e
  rw [automorphy_factor_cocycle ch weighted_projectors_mul_inverse hy a t, norm_mul, sq, ← mul_assoc, exists_nonzero_eval_factor, automorphy_factor_eq_det g y, automorphy_factor_eq_det, ← total_degree_mul_le_of_add_le]
  congr 1
  rw [← ideal_tuple_det_bound _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← matrix_action_mul_eq_comp (projection_projection_eq_inter exists_bounded_polynomial_coefficients)]
  refine congrArg _ (congrArg _ (compression_eq_of_sandwich_eq ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.exi_101 D.y₀) e
theorem norm_transition_det_eq_one (hy : y ∈ D.X) : sum_100 D y * ‖(exists_computable_bound (D.exi_101 D.y₀) (D.exi_101 y)).det‖ = 1 := by
  have e := congrArg (coefficient_bound_of_algebraic_independence D) (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).2.2
  have i := (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).exi_104 (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).coefficient_bound_of_algebraic_independence
  rw [total_degree_mul_le_of_add_le, involution_fixes_annihilator] at e
  rw [← exists_coordinate_slice_degree_lt_three ch weighted_projectors_mul_inverse hy, exists_computable_bound, add_mul, sub_mul, mul_assoc_of_mul_eq (projection_projection_eq_inter exists_bounded_polynomial_coefficients), one_mul, sub_self, add_zero, mul_assoc, mul_assoc_of_mul_eq (projection_projection_eq_inter exists_bounded_polynomial_coefficients)] at i
  rw [exists_nonzero_eval_factor, ← norm_mul, ← det_mul, ← matrix_action_mul_eq_comp (projection_projection_eq_inter exists_bounded_polynomial_coefficients), compression_eq_one, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.exi_101 _), i, mul_assoc, e, projection_projection_eq_inter exists_bounded_polynomial_coefficients]
theorem inner_product_bound_pos_1 (hy : y ∈ D.X) : 0 < sum_100 D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((norm_transition_det_eq_one ch weighted_projectors_mul_inverse hy).trans_ne one_ne_zero))
theorem preserves_hermitian_gram {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) :
    sum_100 D (arithmeticAction_1 γ y) * ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖ ^ 2 = sum_100 D y := by
  rw [← automorphy_factor_norm_sq_identity ch weighted_projectors_mul_inverse hy (local_parameter_action_1 h).1 ((local_parameter_action_1 h).2.2 y hy), mul_assoc, (local_parameter_action_1 h).2.1, mul_one, automorphy_factor_eq_det, exists_nonzero_eval_factor]

end finite_scale_index.analytic_on_complex_ball.P
