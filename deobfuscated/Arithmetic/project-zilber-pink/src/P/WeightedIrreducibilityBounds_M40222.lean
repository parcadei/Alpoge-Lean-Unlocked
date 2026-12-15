import P.IntegralFieldRealization_M20682

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul to_real_of_int up)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients gram_det_reassociate coefficient_bound_of_algebraic_independence E exists_computable_bound)
open RationalBoxApproximation (projection_inverse_identities)
open W (GermExpressionBound)
open finite_scale_index.polynomial_differentiation_condition_1.T (map_pow_and_aeval_of_map_mul_right)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y v : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ}
  {σ : WittCoordinateLift g} {T : ℝ} {B₀ : DifferentialGeneratingSystem D.L D.y₀}
abbrev not_mem_of_residue_relations {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := SiegelGeometry.number_field_prime_condition_16.com_124

theorem mul_stacked_period (δ : SiegelGeometry.GermExpressionBound g) (h : σ ∈ exi_130 g) : not_mem_of_residue_relations δ.1 * stacked_period_matrix σ = stacked_period_matrix (SiegelGeometry.arithmeticAction_1 δ.1 σ) * SiegelGeometry.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (not_mem_of_residue_relations δ.1), stacked_period_matrix, stacked_period_matrix, fromBlocks_mul_fromRows, fromRows_mul, SiegelGeometry.arithmeticAction_1,
    nonsing_inv_mul_cancel_right _ _ (((nondegenerate_matrix_conditions_hold g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem stacked_period_inverse_formula (h : σ ∈ exi_130 g) : algebra_transform_2 (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ)) = stacked_period_matrix σ * ((derivation_to_triples (disjoint_average_norm_dist_bounds σ) * stacked_period_matrix σ)⁻¹ * derivation_to_triples (disjoint_average_norm_dist_bounds σ)) := by
  obtain ⟨j, -, a, b⟩ := isolate_weight_component h
  have e : algebra_transform_2 (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ)) = (2 : ℂ)⁻¹ • (1 - I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ)) := by rw [algebra_transform_2, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := kernel_eq_period_graph (τ := σ) (Y := algebra_transform_2 (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : derivation_to_triples (disjoint_average_norm_dist_bounds σ) * algebra_transform_2 (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ)) = derivation_to_triples (disjoint_average_norm_dist_bounds σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (derivation_mul_period_eq_zero (disjoint_average_norm_dist_bounds σ) σ ▸ det_sub_conj_ne_zero h).isUnit]
section
variable (hB : IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀)
include hB
theorem exists_automorphy_matrix {M : transform_compatible D.n ℂ} (hx : x ∈ D.X) (a : N.ProductFieldAutomorphism D M) (t : N.real_pair_transform_condition D M x y) :
    ∃ u : Matrix (Fin (W.differential_anticommutes_with_action D)) (Fin (W.differential_anticommutes_with_action D)) ℂ, M * projection_inverse_identities D B₀ x = projection_inverse_identities D B₀ y * u ∧ u.det = D.automorphy_factor_pow_ne_zero_and_continuous M x := by
  have s := Sym_100.ContinuousMatrices_1.matrix_polynomial_estimate_3 hB
  have p := Sym_100.ContinuousMatrices_1.frame_matrix_mul (D := Sym_100.ContinuousMatrices_1.com_124 _) hB.2.1
  rw [← analytic_on_complex_ball.P.ad_of_real, ← analytic_on_complex_ball.P.residue_entry_eq_scaled_transpose] at s p
  have e := congrArg (· * of B₀) (analytic_on_complex_ball.P.invariant_siegel_family_of_exp_action hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * scaled_mul_mem_filtration D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * scaled_mul_mem_filtration D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [projection_inverse_identities, Matrix.mul_assoc]
  · rw [det_mul, ← gram_det_reassociate hB, ← analytic_on_complex_ball.P.automorphy_factor_eq_det, mul_left_comm, det_nonsing_inv_mul_det _ (Sym_100.ContinuousMatrices_1.sum_100 hB).isUnit, mul_one]
theorem projection_gram_det_ne_zero_and (hy : y ∈ D.X) : ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ y).det ≠ 0 ∧
    D.exi_101 y = projection_inverse_identities D B₀ y * (((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ y)⁻¹ * ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := exists_scaled_comparison_maps exists_bounded_polynomial_coefficients hy
  have f := ((lie_norm_bound _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨Sym_100.ContinuousMatrices_1.sum_100 f, RationalBoxApproximation.projection_eq_gram_formula (RationalBoxApproximation.adjoint_intertwining_criterion lie_norm_bound hy) (mem_homogeneous_system_1 hy) f.2.1 f.2.2⟩
theorem projection_pairing_det_identity (x y : complex_coordinate_condition D.n ℝ) :
    D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x * ((of B₀)ᴴ * scaled_mul_mem_filtration D.L ℂ * of B₀).det = ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ x).det := by
  rw [A.kernel_generators_eq_transform, analytic_on_complex_ball.P.automorphy_factor_eq_det, gram_det_reassociate hB, projection_inverse_identities, projection_inverse_identities, conjTranspose_mul, Matrix.mul_assoc _ _ (scaled_mul_mem_filtration D.L ℂ), ← coefficient_matrix_eq_conj_transpose_mul]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def GeneratedDegreeBound (p b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), 𝒥 x ≠ 0 ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
  𝒥 x * star (𝒥 y) * ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ x).det ^ p = C * (derivation_to_triples (disjoint_average_norm_dist_bounds (τ y)) * stacked_period_matrix (τ x)).det ^ b
section
variable (h : IterateGrowthBounds D l r τ B q) (hB : IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀) {𝒥 : complex_coordinate_condition D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem exists_generated_degree_bound_1 (k : zilber_pink_height_conjecture) {C : ℝ} (a : D.DifferentiablePointGerm 𝒥) (C0 : 0 < C) (e : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, GeneratedDegreeBound l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * scaled_mul_mem_filtration D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', Sym_100.ContinuousMatrices_1.sum_100 hB],
    fun x hx => ⟨derivation_criterion_of_generators h C0 e hx, fun y hy => ?_⟩⟩
  rw [← projection_pairing_det_identity hB, derivation_mul_period_eq_zero, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * scaled_mul_mem_filtration D.L ℂ * of B₀).det ^ p * cont_diff_and_polynomial_of_linear_generators h k a C0 e hx hy
theorem GeneratedDegreeBound.ext {C : ℂ} (P : GeneratedDegreeBound l τ B₀ p b 𝒥 C) (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (f : exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * (D.e2 ξ * projection_inverse_identities D B₀ x)).det ^ p =
      C * (derivation_to_triples (disjoint_average_norm_dist_bounds (τ y)) * ((1 + is_analytic_over_of_involution_preserving r ξ) * stacked_period_matrix (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * (D.e2 ξ * projection_inverse_identities D B₀ x)).det ^ p)
    (G := fun ξ => C * (derivation_to_triples (disjoint_average_norm_dist_bounds (τ y)) * ((1 + is_analytic_over_of_involution_preserving r ξ) * stacked_period_matrix (τ x))).det ^ b)
    (((differentiable_det fun i j => ?_).pow p).const_mul _) (((differentiable_det fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [IsHypersurfacePresentation.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [is_analytic_over_of_involution_preserving, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((hypersurface_analytic_matrix_condition D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := exists_automorphy_matrix hB hx.1 ((zilber_pink_height_bound_holds_2 D).1 _ (((zilber_pink_height_bound_holds_2 D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, tez_100, twm_100⟩ := eventually_analytic_orbit_relation h hz hx
  obtain ⟨symmetric_shear_conjugation, g1⟩ := projection_gram_det_ne_zero_and hB hx.1
  have mem_subfield_of_algebraic_sequence : ((projection_inverse_identities D B₀ x)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ z).det * u.det = ((projection_inverse_identities D B₀ x)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← det_compression_mul_det symmetric_shear_conjugation g1, analytic_on_complex_ball.P.bounded_aeval_int hx.1 c1, analytic_on_complex_ball.P.projection_projection_eq_inter hx.1, add_sub_cancel, det_one, one_mul]
  replace twm_100 := congrArg det twm_100
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← derivation_mul_period_eq_zero, ← derivation_mul_period_eq_zero] at twm_100
  rw [← twm_100, mul_pow, ← mul_assoc, ← a1, ← mem_subfield_of_algebraic_sequence, mul_pow] at a2
  simp only [u1, tez_100, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (mem_subfield_of_algebraic_sequence ▸ symmetric_shear_conjugation)))) ?_
  linear_combination star (𝒥 y) * ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((projection_inverse_identities D B₀ x)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem int_matrix_mem_subring (S : Subring ℂ) (A : Matrix ι ι ℤ) : complex_function_condition_2 S (not_mem_of_residue_relations A) := fun _ _ => intCast_mem S _
def WeightedIrreducibilityBounds (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ rational_matrix_bound T 1 ((d : ℂ) • (not_mem_of_residue_relations P' * H * not_mem_of_residue_relations P))
end
theorem uniform_integral_matrix_bound (sp : analytic_polynomial_condition_4) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (real_matrix_of_int '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (real_matrix_of_int u)ᵀ * Q = -(Q * real_matrix_of_int u)) →
    WeightedIrreducibilityBounds (T ^ c) P P' (I • exists_nonzero_twisted_power_sum A) := by
  obtain ⟨c₀, sp⟩ := eventually_norm_sub_fderiv_le_second_variable sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : real_matrix_of_int P * real_matrix_of_int P' = 1 := by rw [← real_matrix_of_int_mul_3, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, real_matrix_of_int ((P' * u * P).submatrix ε ε) = (real_matrix_of_int P' * real_matrix_of_int u * real_matrix_of_int P).submatrix ε ε := fun u => by
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3]; rfl
  have polynomial_family_relation_of_det_bound : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((real_matrix_of_int P)ᴴ * Q * real_matrix_of_int P).submatrix ε ε) ((real_matrix_of_int P' * A * real_matrix_of_int P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine polynomial_family_relation_of_det_bound ?_
      linear_combination (norm := noncomm_ring) real_matrix_of_int P' * (hA + A * e' * A * real_matrix_of_int P * real_matrix_of_int P' * A + A * A * e' * A) * real_matrix_of_int P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (real_matrix_of_int P) ∘ₗ
      LinearMap.mulLeft ℝ (real_matrix_of_int P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine polynomial_family_relation_of_det_bound ?_
        linear_combination (norm := noncomm_ring) (real_matrix_of_int P)ᵀ * ((hU u m).2.2 + (real_matrix_of_int u)ᵀ * e2 * Q + Q * e' * real_matrix_of_int u) * real_matrix_of_int P)
  have mul_106 : ∀ i j, (not_mem_of_residue_relations P' * I • exists_nonzero_twisted_power_sum A * not_mem_of_residue_relations P) i j = I * (real_matrix_of_int P' * A * real_matrix_of_int P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (pow_le_restrict_scalars t (by omega))), fun i j => ?_⟩
  · convert ((int_matrix_mem_subring _ P).mul (show complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring _ from fun i j => (mul_106 i j).symm ▸ mem_of_all_conjugates_imaginary (d2 _ _).2)).mul (int_matrix_mem_subring _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (not_mem_of_residue_relations P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, mul_106, pow_one]
    exact W.IntegralLinearIndependence.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((map_pow_and_aeval_of_map_mul_right _ _ t).trans (pow_le_restrict_scalars t (by omega))))
theorem scalar_tower_polynomial_comparison (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w) ^ 2 ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w) {P : matrix_transformation_group D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (P.1ᵀ i)) ≤ T ^ k) {w : complex_coordinate_condition D.n ℤ} (hw : quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (scaled_mul_mem_filtration D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => killing_det_ne_zero (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (scaled_mul_mem_filtration D.L ℤ * P.1)) ((P.1ᵀ * (scaled_mul_mem_filtration D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (scaled_mul_mem_filtration D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [abs_le_pow_of_sq_le t ((real_pairing_eq_int_cast (P.1ᵀ a) w ▸ cs _ _ :).trans (mul_le_pow_add_of_le_pow t (hP a) hw (quadratic_forms_bound hy _))),
        abs_le_pow_of_sq_le t ((real_pairing_eq_int_cast (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (mul_le_pow_add_of_le_pow t (hP a) (hP b) (quadratic_forms_bound hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (mul_le_pow_add_of_le_pow t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem ProjectiveLatticeEmbedding.mono {P : matrix_transformation_group D.n} {δ : SiegelGeometry.GermExpressionBound g} (h : ProjectiveLatticeEmbedding D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : ProjectiveLatticeEmbedding D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.blo_104 i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem exists_nonzero_specialization_factor (pow_100 : SiegelGeometry.valuation_reduction_principle) (nu : finite_fiber_closure) (derivative_transformed_section : adjoint_differential_measure_condition) (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (sp : analytic_polynomial_condition_4) : uniform_analytic_principle fun c q D _ l r τ B => ∃ m V R, IntegralMatrixRealization l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), GermExpressionBound D Z y → ∃ P δ, ProjectiveLatticeEmbedding D τ y T P δ ∧
      WeightedIrreducibilityBounds T P.1 P⁻¹.1 (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) ∧ WeightedIrreducibilityBounds T δ⁻¹.1 δ.1 (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y))) := fun n g q => by
  obtain ⟨c, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec pow_100 derivative_transformed_section n g q
  obtain ⟨c', tr⟩ := tor nu mem_span_bounded_kernel_vectors n
  obtain ⟨c₁, sp⟩ := uniform_integral_matrix_bound sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h => ?_⟩
  obtain ⟨m, V, R, z, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have exists_square_decomposition_of_quartic := (pow_mul _ _ _).ge.trans ((pow_le_restrict_scalars t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have local_congruence_of_intertwining : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, WeightedIrreducibilityBounds ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      WeightedIrreducibilityBounds T' P P' H := fun ⟨a, d, evr_100, blm_100, def_100⟩ => ⟨a, d, evr_100, blm_100.trans exists_square_decomposition_of_quartic, fun i j => W.IntegralLinearIndependence.mono (def_100 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, integral_base_of_positive_level.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 matrix_submodule_bound_combined integer_matrix_certificate_spec.hP
  obtain ⟨U', u1, mem_subfield_of_algebraic_sequence⟩ := exists_integral_orbit_realization h z hy u t t2 integral_base_of_positive_level
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, integer_matrix_certificate_spec.mono (by linarith) l1, ?_, local_congruence_of_intertwining (sp _ _ _ U' _ _ _ (by simp) t' (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) deriv_eq_sub_base_value
    (by rw [pow_three, derivation_coordinate_eq_sum, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (mem_subfield_of_algebraic_sequence A a).2.2.2, ?_⟩)⟩
  · rw [corrected_block_apply, ad_complexification]
    refine local_congruence_of_intertwining (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (fiber_matrix_pos_def (mem_homogeneous_system_1 hy.1)) (mem_homogeneous_system_1 hy.1).1
      (Submodule.mem_comap (f := matrix_to_derivation_polynomial D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (map_ad_int_eq_real a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, le_one_sub_inv_mul⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (scalar_tower_polynomial_comparison hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (integer_matrix_certificate_spec.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (pow_le_restrict_scalars t (by nlinarith))
      rw [cast_mul_vec, show (ad D.L ℤ a).map _ = _ from (map_ad_int_eq_real a).symm]
      exact (cs _ _).1.trans (mul_le_pow_add_of_le_pow t a3 ((integer_matrix_certificate_spec.hP j).trans_eq (pow_one T).symm) (quadratic_forms_bound hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact real_matrix_of_int_injective (by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, ← map_ad_int_eq_real, ← map_ad_int_eq_real, ← sub_eq_zero, ← ad_mul_vec_eq_commutator, le_one_sub_inv_mul a' m', ad_zero_2])
    · have := ad_mul_vec_eq_commutator (L := D.L) y (projective_line_zero_count a)
      rw [a2, ad_zero_2] at this
      rw [← map_ad_int_eq_real, finite_scale_index.L.finite_type_of_open_fiber_point, affine_map_intertwines]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (scaled_mul_mem_filtration D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        transpose_ad_mul_eq_neg_mul_ad (L := D.L) (projective_line_zero_count a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := integer_matrix_certificate_spec.hA _ (mem_subfield_of_algebraic_sequence A a).1 i j
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3, real_matrix_descent_eq_int_cast (exists_combined_theta_data h hy) (mem_subfield_of_algebraic_sequence A a).1 (mem_subfield_of_algebraic_sequence A a).2.1] at this
    exact abs_le_pow_of_sq_le t (this.trans ((mul_le_mul_of_nonneg_left (mem_subfield_of_algebraic_sequence A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (pow_le_restrict_scalars t (by omega)))))
  · have : _ = _ := (mem_subfield_of_algebraic_sequence A a).1
    rw [SiegelGeometry.finite_type_of_open_fiber_point]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * complex_of_rooted_direction_system (τ y) - J (Fin g) ℝ * (mem_subfield_of_algebraic_sequence A a).2.1
theorem uniform_bounds_of_certificates (exists_rational_intertwiner_of_weight_vanishing : wronskian_bounded_approximation) (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) : uniform_analytic_principle fun c _ D _ l _ _ B => ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∃ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∃ Z ≤ (B + 2) ^ c, GermExpressionBound D Z x :=
  fun n g q => by
  obtain ⟨c, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing n
  obtain ⟨c', norm_lt_one_of_trace_bounds⟩ := norm_lt_one_of_trace_bounds n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h y hy => ?_⟩
  obtain ⟨y, hy, int_109, -⟩ := exists_rational_intertwiner_of_weight_vanishing D B n1 s1 shifted_commutator_sandwich_eq_zero B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := norm_lt_one_of_trace_bounds D B n1 s1 shifted_commutator_sandwich_eq_zero ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨int_109.1, fun a n => (int_109.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (quadratic_forms_bound int_109.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end finite_scale_index.polynomial_differentiation_condition_1.R
