import P.ExistsUniformValuationBoundOfIsAlgebra_M03116
import P.LinearFactorPowDvdOfWeightGap_M27517
import P.MapCoefficientsOfAlgebraCompatibility_M60563
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.matrix_index_condition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.exponential_coordinate_list
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 derivation_to_triples stacked_period_matrix)
open SiegelGeometry.holds_for_admissible_forms (scalar_tower_polynomial_comparison sym)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform is_projective_tensor_power IteratedIdealBounds spe_100)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem homogeneous_relation_matrix (h : is_analytic_over R F) : InvolutionPreservingRepresentation R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem InvolutionPreservingRepresentation.is_analytic_over_of_involution_preserving [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : InvolutionPreservingRepresentation R F) : is_analytic_over R F :=
  is_analytic_over.wei_100 (E := b → ℂ) fun i => .wei_100 fun j => .reindex_bounded_family (h i j)
end
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ s ξ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {F : DifferentialGeneratingSystem D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def transformed_chart_value : complex_coordinate_condition n R →ₗ[R] upper_half_plane_relation (g + r) R := Fintype.linearCombination R fun i => minpoly_eq_of_monic_irreducible R (e.ρ (Pi.single i 1))
variable {R}
theorem transformed_chart_value_eq_representation (x : complex_coordinate_condition n ℚ) : transformed_chart_value e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [transformed_chart_value, Fintype.linearCombination_apply, rat_matrix_base_change_self]
theorem map_transformed_chart_value (f : R →+ R') (x : complex_coordinate_condition n R) : (transformed_chart_value e R x).map f = transformed_chart_value e R' (f ∘ x) := by
  ext; simp [transformed_chart_value, Fintype.linearCombination_apply, Matrix.sum_apply, minpoly_eq_of_monic_irreducible, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem minpoly_compatible_with_embedding (x : complex_coordinate_condition n ℚ) : transformed_chart_value e R (derivation_valuation_bound_mono R x) = minpoly_eq_of_monic_irreducible R (e.ρ x) := transformed_chart_value_eq_representation e x ▸ (map_transformed_chart_value e (Rat.castHom R).toAddMonoidHom x).symm
theorem chart_value_bracket_eq_commutator (x y : complex_coordinate_condition n R) : transformed_chart_value e R (ad D.L R x *ᵥ y) = transformed_chart_value e R x * transformed_chart_value e R y - transformed_chart_value e R y * transformed_chart_value e R x := ad_sum_eq_commutator _ (fun i j => by
  rw [← map_rational_matrix_mul_1, ← map_rational_matrix_mul_1, ← show ∀ P Q : upper_half_plane_relation (g + r) ℚ, minpoly_eq_of_monic_irreducible R (P - Q) = minpoly_eq_of_monic_irreducible R P - minpoly_eq_of_monic_irreducible R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.exists_integral_commutator_expansion _).2.2, ← minpoly_compatible_with_embedding]
  exact congrArg (transformed_chart_value e R) (funext fun k => by simp [derivation_valuation_bound_mono, ad, Pi.single_apply])) x y
theorem map_adjoint_mul_vec (x y : complex_coordinate_condition n R) : minpoly_eq_of_monic_irreducible R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (minpoly_eq_of_monic_irreducible R e.α *ᵥ x) *ᵥ minpoly_eq_of_monic_irreducible R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show minpoly_eq_of_monic_irreducible R e.α * ad D.L R x = ad B.D.L R (minpoly_eq_of_monic_irreducible R e.α *ᵥ x) * minpoly_eq_of_monic_irreducible R e.α from
    eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, S.linear_map_ad_mul_vec, map_sum_mul_of_mem_subfield, (e.exists_integral_commutator_expansion _).2.1]]
theorem inj {x : complex_coordinate_condition n R} (h : transformed_chart_value e R x = 0) (h' : minpoly_eq_of_monic_irreducible R e.α *ᵥ x = 0) : x = 0 := eq_zero_of_dual_vanishes fun φ => e.inj.2.1 _
  ((transformed_chart_value_eq_representation e _).symm.trans ((map_transformed_chart_value e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← map_sum_mul_of_mem_subfield, h']; exact funext fun _ => φ.map_zero)
theorem transformed_chart_commutator (x : complex_coordinate_condition n R) : transformed_chart_value e R (W D R *ᵥ x) = transformed_chart_value e R x * bounded_aeval_of_common_denominator 1 0 0 0 - bounded_aeval_of_common_denominator 1 0 0 0 * transformed_chart_value e R x := by
  rw [W, chart_value_bracket_eq_commutator, minpoly_compatible_with_embedding, e.inj.2.2.1, show minpoly_eq_of_monic_irreducible R (-is_admissible_matrix.quotient_curve_label g r) = -bounded_aeval_of_common_denominator 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((e721402 (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : complex_coordinate_condition n R} (h : s ∈ G D R 2) (x : complex_coordinate_condition n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← exists_approx_of_decomposition_invariant (D := D) x, mulVec_add, mulVec_add, adjoint_mul_vec_zero h (supported_monomial_degree_bound x), ad_mul_vec_eq_zero_of_grade_two h (dot_product_singleton_words x), add_zero, add_zero]
  exact ad_mem_add_grade h (local_matrix_mul_vec_mem x)
end
theorem par_101 (h : s ∈ G D ℂ 2) : SurjectiveParabolicLieEndomorphism D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, ad_mul_vec_eq_zero_of_grade_two m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [ad_neg_2, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, ad_add_3, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), ad_mul_vec_eq_commutator]
  noncomm_ring
theorem parabolic_automorphism_and_mul_inv {a : transform_compatible n ℝ} (h : real_matrix_condition D μ₀ a) : SurjectiveParabolicLieEndomorphism D.L (exists_nonzero_twisted_power_sum a) ∧ exists_nonzero_twisted_power_sum a * exists_nonzero_twisted_power_sum a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← matrix_map_mul_1, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, exists_nonzero_twisted_power_sum a * ad D.L ℂ (block_mem_lie_algebra_iff u) = ad D.L ℂ (exists_nonzero_twisted_power_sum a *ᵥ block_mem_lie_algebra_iff u) * exists_nonzero_twisted_power_sum a := fun u => by
    rw [exists_nonzero_twisted_power_sum, ← complexify_mul_vec_1, ad_complexification, ad_complexification]; exact (matrix_map_mul_1 _ _).symm.trans ((congrArg exists_nonzero_twisted_power_sum (h.2.1 u)).trans (matrix_map_mul_1 _ _))
  rw [show x = block_mem_lie_algebra_iff (re ∘ x) + I • block_mem_lie_algebra_iff (im ∘ x) from funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I], mulVec_add, mulVec_smul, ad_add_3, ad_add_3,
    ad_smul_of_comm_ring, ad_smul_of_comm_ring, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem exists_fraction_of_adjoin_eq {a a' : transform_compatible n ℂ} (h : SurjectiveParabolicLieEndomorphism D.L a ∧ a * a' = 1) (f : IntegralDifferentialBasis D μ₀ μ F) (m : a' *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀) :
    IntegralDifferentialBasis D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem field_range_le_of_ratios_generate (m : μ ∈ prime_quotient_substitution_relations D μ₀) : (e.σ μ).1 ∈ theta_coordinate_value_pow_four_transform g r ∧ (e.σ μ).2 ∈ B.D.X ∧ block_mem_lie_algebra_iff (e.σ μ).2 = I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ μ ∧
    is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = (2 * I) • transformed_chart_value e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : coefficientNorm_1) (M : block_coordinate_linearity_and_recovery) (analytic_index_list_1 : upper_half_plane_action_laws) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include weighted_projectors_mul_inverse h₀ in
theorem local_bound_matrix_image (f : IntegralDifferentialBasis D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ f.1).2.1
  have i : exists_nonzero_twisted_power_sum a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * exists_nonzero_twisted_power_sum a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (par_101 hs).2, one_mul, (parabolic_automorphism_and_mul_inv ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (parabolic_automorphism_and_mul_inv ha).1.mul (par_101 hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : mollify_support_and_fderiv D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M analytic_index_list_1
theorem imaginary_coordinates_transform {a} (ha : real_matrix_condition D μ₀ a) (m : μ ∈ prime_quotient_substitution_relations D μ₀) : (is_semisimple_ad_of_commuting (e.σ (exists_nonzero_twisted_power_sum a *ᵥ μ)).1).map im = (is_semisimple_ad_of_commuting (e.σ μ).1).map im := by
  have k : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, transformed_chart_value e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = bounded_aeval_of_common_denominator 0 0 0 ((4 : ℝ) • (is_semisimple_ad_of_commuting (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← adjoint_coordinate_identity l M analytic_index_list_1 (field_range_le_of_ratios_generate e m).1, (field_range_le_of_ratios_generate e m).2.2.2, ← map_smul, chart_value_bracket_eq_commutator]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (map_transformed_chart_value e imAddGroupHom _).symm (map_transformed_chart_value e reAddGroupHom _).symm
  have z : minpoly_eq_of_monic_irreducible ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [block_mem_lie_algebra_iff, minpoly_eq_of_monic_irreducible, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (field_range_le_of_ratios_generate e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • exists_nonzero_twisted_power_sum a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [exists_nonzero_twisted_power_sum, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg exists_subst_hom_preserving_constant k'
    rw [lower_block_projection, lower_block_projection] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, transformed_chart_commutator, k μ m, coefficient_bound_of_algebraic_independence.2 (by rw [lower_block_projection])]
    simp
  · erw [mulVec_sub, mulVec_smul, map_adjoint_mul_vec, map_adjoint_mul_vec e (im ∘ _), z]
    simp [ad_zero_2]
include weighted_projectors_mul_inverse h₀
theorem shift (m : μ ∈ prime_quotient_substitution_relations D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ local_component_lifting x.1 = local_component_lifting (e.σ μ).1 ∧ elliptic_quotient_parameter x.1 = elliptic_quotient_parameter (e.σ μ).1 ∧ is_semisimple_ad_of_commuting x.1 = is_semisimple_ad_of_commuting (e.σ μ).1 + exists_subst_hom_preserving_constant (transformed_chart_value e ℂ s) := by
  have d := ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, semisimple_part_add_commuting l M analytic_index_list_1 (field_range_le_of_ratios_generate e m).1 (field_range_le_of_ratios_generate e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (field_range_le_of_ratios_generate e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (field_range_le_of_ratios_generate e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← coefficient_bound_of_algebraic_independence.1 ((transformed_chart_commutator e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (field_range_le_of_ratios_generate e (d s h)).2.2.2, (field_range_le_of_ratios_generate e m).2.2.2, add_mulVec, one_mulVec,
      map_add, chart_value_bracket_eq_commutator, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem exists_quartic_duplication_matrix (f : IntegralDifferentialBasis D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ₀).1; let X := (2 * I) • transformed_chart_value e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ block_mem_lie_algebra_iff y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := local_bound_matrix_image weighted_projectors_mul_inverse h₀ f h
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := field_range_le_of_ratios_generate e f.1
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := field_range_le_of_ratios_generate e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := mul_106 (X := X) (derivation_action_eq_neg_i_smul analytic_index_list_1 evr_100).1 (by
    rw [par_102, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← chart_value_bracket_eq_commutator, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], ad_mul_vec_eq_inclusion_mul_ad_mul_projection (derivation_action_eq_neg_i_smul analytic_index_list_1 a1).1 (derivation_action_eq_neg_i_smul analytic_index_list_1 evr_100).1 (valuation_predicate_add l M analytic_index_list_1 a1 evr_100) c2 ?_, ?_⟩
  · rw [← shifted_commutator_sandwich_eq_zero (derivation_action_eq_neg_i_smul analytic_index_list_1 a1).1 (transformed_chart_value e ℂ z), par_102, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, chart_value_bracket_eq_commutator]
    congr 2
    rw [le_one_sub_inv_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.complex_structure_intertwine y₁ *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ξ = -I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ξ := by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, def_100, ad_smul_of_comm_ring, smul_mulVec, ← map_adjoint_mul_vec, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ξ = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ξ := by
      rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, map_adjoint_mul_vec, ← mulVec_smul, smul_add, ← smul_mulVec, ← ad_smul_of_comm_ring, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(finite_family_element.annihilator_eigenvalue_imaginary a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, def_100,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem exists_rational_eval_polynomial (ch : N.analytic_matrix_condition_17) (is_term_eval_section : N.zilber_pink_height_bound_13) : let R := exists_intermediate_field_with_indep_generators {z : complex_coordinate_condition n ℂ × DifferentialGeneratingSystem D μ₀ | IntegralDifferentialBasis D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    InvolutionPreservingRepresentation R (fun z => (e.σ z.1).1) ∧ is_analytic_over R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨evr_100, blm_100, -⟩ := field_range_le_of_ratios_generate e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := mollify_support_and_fderiv D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ blm_100).2 y m).2.2.1
  have u : ∀ z : complex_coordinate_condition n ℂ × DifferentialGeneratingSystem D μ₀, IntegralDifferentialBasis D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_quartic_duplication_matrix e l M analytic_index_list_1 weighted_projectors_mul_inverse h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at projection_eq_of_bracket_eq_zero
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((valuation_predicate_add l M analytic_index_list_1 (field_range_le_of_ratios_generate e f.1).1 evr_100).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (is_admissible_matrix.transfer_invariant_valuation_predicate _) (is_admissible_matrix.transfer_invariant_valuation_predicate _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (field_range_le_of_ratios_generate e f.1).2.1) projection_eq_of_bracket_eq_zero)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have eval_extra_variable_mul : is_analytic_over R fun z => (of z.2)ᵀ := InvolutionPreservingRepresentation.is_analytic_over_of_involution_preserving fun i j => coordinate_mem_frame (j, i)
  obtain ⟨η, v⟩ : ∃ η : complex_coordinate_condition n ℂ × DifferentialGeneratingSystem D μ₀ → complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ, ∀ z, IntegralDifferentialBasis D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have eval_mul_projector_eq_self : is_analytic_over R η := .solve ((homogeneous_relation_matrix eval_extra_variable_mul).mul (homogeneous_relation_matrix (.const A))).is_analytic_over_of_involution_preserving (eval_extra_variable_mul.smooth_bilinear_compact_bound (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : IntegralDifferentialBasis D μ₀ z.1 z.2) => exists_quartic_duplication_matrix e l M analytic_index_list_1 weighted_projectors_mul_inverse h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ₀).1 + I • 1 + (2 * I) • transformed_chart_value e ℂ (A *ᵥ η z)) * stacked_period_matrix (e.σ μ₀).1
  have h_loc_23216 : InvolutionPreservingRepresentation R V := (homogeneous_relation_matrix ((is_analytic_over.const _).add (eval_mul_projector_eq_self.polynomial_expression_bound_map_of_monomials ((2 * I) • transformed_chart_value e ℂ ∘ₗ A.mulVecLin)))).mul (homogeneous_relation_matrix (.const _))
  refine ⟨fun i j => is_analytic_over.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (InvolutionPreservingRepresentation.is_analytic_over_of_involution_preserving fun p q => h_loc_23216 (.inr q) p) (.wei_100 fun p => .reindex_bounded_family (h_loc_23216 (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    analytic_orbit_coordinates_comp ch is_term_eval_section blm_100 (mem_connectedComponentIn B.D.mem) (fun z f => (field_range_le_of_ratios_generate e f.1).2.1)
      (.solve (.const 1) (eval_mul_projector_eq_self.polynomial_expression_bound_map_of_monomials ((minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row analytic_index_list_1 (field_range_le_of_ratios_generate e f.1).1 evr_100 (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, IsHypersurfacePresentation.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (field_range_le_of_ratios_generate e f.1).2.1).isUnit, one_mulVec]
    rfl
end ArithmeticMatrix.matrix_index_condition
