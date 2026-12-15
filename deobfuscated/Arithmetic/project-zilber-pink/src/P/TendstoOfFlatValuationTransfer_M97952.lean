import P.SymmetricShearConjugation_M30206

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S
open SiegelGeometry (power_series_order_ideal PlaceSpecialization upper_half_plane_relation complex_of_rooted_direction_system exists_derivation_over_algebraic_extension GermExpressionBound)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound eval_sum_elim_eq_algebra_map_mul rel_index_bound_and_finite_cover spe_100 is_projective_tensor_power IteratedIdealBounds local_component_lifting exists_nonzero_twisted_power_sum laurent_series_compatible map_matrix_projector_formulas)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)

theorem cast_group_matrix_eq {R : Type} [Field R] [CharZero R] (γ : matrix_transformation_group n) : minpoly_eq_of_monic_irreducible R (inv_height_bound_iff_mul_mem γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_mul_inv_and_inv_mul (γ : matrix_transformation_group n) : inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 ∧ inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 := lift_mul_inv_and_inv_mul γ
theorem germ_map_mul_1 {G : ℕ} (β β' : GermExpressionBound G) : exists_derivation_over_algebraic_extension (β * β').1 = exists_derivation_over_algebraic_extension β.1 * exists_derivation_over_algebraic_extension β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem germ_map_one {G : ℕ} : exists_derivation_over_algebraic_extension (1 : GermExpressionBound G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem germ_inverse_identities {G : ℕ} (β : GermExpressionBound G) : exists_derivation_over_algebraic_extension β.1 * exists_derivation_over_algebraic_extension β⁻¹.1 = 1 ∧ exists_derivation_over_algebraic_extension β⁻¹.1 * exists_derivation_over_algebraic_extension β.1 = 1 := by
  rw [← germ_map_mul_1, ← germ_map_mul_1, mul_inv_cancel, inv_mul_cancel, germ_map_one, and_self]
theorem parabolic_lie_automorphism_iff_real {L : IntegralLieBracket n} {G : transform_compatible n ℚ} : SurjectiveParabolicLieEndomorphism L G ↔ SurjectiveParabolicLieEndomorphism L (minpoly_eq_of_monic_irreducible ℝ G) :=
  ⟨fun h x => eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, S.linear_map_ad_mul_vec, map_sum_mul_of_mem_subfield, h], fun h x => base_change_injective_1 (R := ℝ) (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, show minpoly_eq_of_monic_irreducible ℝ (ad L ℚ x) = _ from map_matrix_ad (Rat.castHom ℝ) x, show minpoly_eq_of_monic_irreducible ℝ (ad L ℚ _) = _ from map_matrix_ad (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = derivation_valuation_bound_mono ℝ x from rfl, rational_cast_mul_vec]; rfl)⟩
theorem parabolic_automorphism_of_scale {E : IsHypersurfacePresentation} {δ : matrix_transformation_group E.n} (h : finite_scale_index.real_matrix_condition E.L E.y₀ δ) : SurjectiveParabolicLieEndomorphism E.L (inv_height_bound_iff_mul_mem δ) := mul_ad_eq_ad_mul h
theorem linear_map_mem_weight_two {R : Type} [Field R] [CharZero R] {s : complex_coordinate_condition n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (exists_evaluation_multiplier h).2.2, ← base_change_binary_polynomial, map_sum_mul_of_mem_subfield]; exact dot_product_singleton_words _
theorem eq_of_rational_dual_eq {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dual_vanishes fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem comparison_matrices_inverse {x : B.P r} : (μ ∈ prime_quotient_substitution_relations D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ block_mem_lie_algebra_iff x.2 = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ (I • μ) ∧ is_admissible_matrix.transfer_invariant_valuation_predicate x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem derivation_tower_empty_tail (m : μ ∈ prime_quotient_substitution_relations D μ₀) : e.σ μ ∈ B.X r ∧ block_mem_lie_algebra_iff (e.σ μ).2 = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ (I • μ) ∧ is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (comparison_matrices_inverse e).1 ⟨m, rfl⟩
theorem specialization_injective_on_relations (m : μ ∈ prime_quotient_substitution_relations D μ₀) (m' : μ' ∈ prime_quotient_substitution_relations D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := derivation_tower_empty_tail e m
  obtain ⟨-, p', q'⟩ := derivation_tower_empty_tail e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine eq_of_rational_dual_eq fun φ => inj e ?_ ?_
  · rw [← map_extended_matrix, ← map_extended_matrix, smul_right_injective _ (by simp) q]
  · rw [← map_sum_mul_of_mem_subfield, ← map_sum_mul_of_mem_subfield, smul_right_injective _ I_ne_zero p]
theorem bounded_subspace_eq_map_rational_span : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) = (is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))).map (ex ℂ e.ρ) := by
  rw [is_admissible_matrix.rational_span, Submodule.map_span, Set.image_image, is_admissible_matrix.exists_uniform_bound_of_small_sq_integral, show (is_admissible_matrix.bounded_doubled_coordinates g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.auxiliary_polynomial_substitution_1.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => eq_of_rat_linear_forms fun φ => ?_)
  rw [map_extended_matrix, ← one_smul ℂ (is_admissible_matrix.toC _), show is_admissible_matrix.toC (e.ρ x) = minpoly_eq_of_monic_irreducible ℂ _ from rfl, map_smul_rat_matrix, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem exists_germ_power_bound {s} (h : s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact map_mem_generated_group (Rat.castHom ℂ) (D.low m)) h
theorem exists_adjoin_generator_smul_sq {s} (h : s ∈ G D ℂ 2) : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ s = 0 := eq_zero_of_dual_vanishes fun φ => by rw [map_sum_mul_of_mem_subfield, mul_vec_eq_zero_of_higher_grade e (linear_map_mem_weight_two h φ)]
def ad_intertwine_mul_vec (μ : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℝ := fun i => (2 * I * μ i).re
theorem matrix_mul_vec_eq_twice_component (m : μ ∈ prime_quotient_substitution_relations D μ₀) : minpoly_eq_of_monic_irreducible ℝ e.α *ᵥ ad_intertwine_mul_vec μ = (2 : ℝ) • (e.σ μ).2 := eq_of_rational_dual_eq fun φ => by
  have := map_sum_mul_of_mem_subfield (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [map_sum_mul_of_mem_subfield]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (derivation_tower_empty_tail e m).2.1]
  exact funext fun i => by simp [block_mem_lie_algebra_iff]

def Bou_100 (β : upper_half_plane_relation (g + r) ℚ) (δ : transform_compatible B.D.n ℚ) (γ : transform_compatible n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem exists_compatible_ring_extension : Bou_100 e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : upper_half_plane_relation (g + r) ℚ} {δ δ' : transform_compatible B.D.n ℚ} {γ γ' : transform_compatible n ℚ}
theorem Bou_100.tendsto_of_flat_valuation_transfer (h : Bou_100 e 1 1 γ) : γ = 1 := matrix_ext_of_eval_eq fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : Bou_100 e β δ γ)
include h
theorem Bou_100.exists_bounded_projective_scaling (x : complex_coordinate_condition n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem Bou_100.mul (h' : Bou_100 e β' δ' γ') : Bou_100 e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem Bou_100.exi_104 (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : Bou_100 e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem Bou_100.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.exists_bounded_projective_scaling, q])
theorem Bou_100.rational_matrix_bound_base (i : β * β' = 1) (j : SurjectiveParabolicLieEndomorphism B.D.L δ) : SurjectiveParabolicLieEndomorphism D.L γ := fun x => matrix_ext_of_eval_eq fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [complex_embedding_intertwines_ad, complex_embedding_intertwines_ad, h.exists_bounded_projective_scaling, h.exists_bounded_projective_scaling, j.exists_integral_commutator_expansion])
  simp only [(e.exists_integral_commutator_expansion _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : EmbeddingWeightHypotheses)
include a
theorem exists_alg_equiv_of_fixed_values {γ₀ : upper_half_plane_relation g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : is_projective_tensor_power g r ℚ) (c t) {A} (v S) (h : PlaceSpecialization A) :
    rel_index_bound_and_finite_cover γ₀ b c * bounded_aeval_of_common_denominator t A v S = bounded_aeval_of_common_denominator t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + bilinear_operation_bound b (γ₀ * v) - (2 : ℚ)⁻¹ • bilinear_operation_bound b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * rel_index_bound_and_finite_cover γ₀ b c :=
  (((a.l.group_field_condition g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : GermExpressionBound (g + r)} {δ : matrix_transformation_group B.D.n} (p : laurent_series_compatible β) (q : finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ)
include p
theorem transfer_product_identity {T} (m : T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) : SiegelGeometry.arithmeticAction_1 β.1 T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ∧ is_admissible_matrix.transfer_invariant_valuation_predicate (SiegelGeometry.arithmeticAction_1 β.1 T) * minpoly_eq_of_monic_irreducible ℂ (exists_derivation_over_algebraic_extension β.1) = minpoly_eq_of_monic_irreducible ℂ (exists_derivation_over_algebraic_extension β.1) * is_admissible_matrix.transfer_invariant_valuation_predicate T := by
  obtain ⟨u, v, -⟩ := (a.l.analytic_matrix_condition_20 g r T m).2.2.2 _ ((a.l.group_field_condition g r).2.2.1 β p).1
  rw [(a.G.f.matrix_nondegenerate _).1, v, mul_assoc, show (is_admissible_matrix.toC _)⁻¹ * minpoly_eq_of_monic_irreducible ℂ (exists_derivation_over_algebraic_extension β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := minpoly_eq_of_monic_irreducible ℂ (exists_derivation_over_algebraic_extension β⁻¹.1)) ((map_rational_matrix_mul_1 _ _).symm.trans (by rw [(germ_inverse_identities β).1, matrix_invariant_one]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem Bou_100.eventually_analytic_orbit_relation {γ} (h : Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) γ) (m : μ ∈ prime_quotient_substitution_relations D μ₀) :
    minpoly_eq_of_monic_irreducible ℂ γ *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ ∧ (SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1, arithmeticAction_1 δ (e.σ μ).2) = e.σ (minpoly_eq_of_monic_irreducible ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := derivation_tower_empty_tail e m
  obtain ⟨y, z⟩ := transfer_product_identity a p x.1
  refine (comparison_matrices_inverse e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← map_rational_matrix_mul_1, h.1, map_rational_matrix_mul_1, ← mulVec_mulVec, ← u, arithmeticAction_1, complexify_mul_vec_1, ← cast_group_matrix_eq, ← map_rational_transform ofRealHom]; rfl
  · rw [← mul_one (is_admissible_matrix.transfer_invariant_valuation_predicate _), ← mul_one (ex _ _ _), ← matrix_invariant_one, ← (germ_inverse_identities β).1, map_rational_matrix_mul_1, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, map_extended_matrix, map_extended_matrix, map_sum_mul_of_mem_subfield, h.2])
theorem Bou_100.algebraic_adjoin_of_dimension_gap {γ : matrix_transformation_group n} (h : Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)) (p' : laurent_series_compatible β⁻¹) (q' : finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ⁻¹) :
    real_matrix_condition D μ₀ (γ.1.map Int.cast) := by
  rw [← cast_group_matrix_eq]
  refine ⟨(isUnit_det_of_right_inverse (B := minpoly_eq_of_monic_irreducible ℝ (inv_height_bound_iff_mul_mem γ⁻¹)) (by rw [← map_rational_matrix_mul_1, (matrix_mul_inv_and_inv_mul γ).1, matrix_invariant_one])).ne_zero,
    parabolic_lie_automorphism_iff_real.1 (h.rational_matrix_bound_base (germ_inverse_identities β).1 (parabolic_automorphism_of_scale q)), fun s m => eq_of_rational_dual_eq fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.group_field_condition g r).1 ℚ).1 _).1 ((a.l.group_field_condition g r).2.2.1 β p).1
    have m := linear_map_mem_weight_two m φ
    rw [map_sum_mul_of_mem_subfield]
    refine h.ext (germ_inverse_identities β).1 ?_ (by rw [mul_vec_eq_zero_of_higher_grade e m, mulVec_zero])
    rw [prod_ratio_le_of_pointwise_le e a m, v, exists_alg_equiv_of_fixed_values a u _ _ _ _ _ (by simp [PlaceSpecialization])]; simp [bilinear_operation_bound]
  · rw [show (minpoly_eq_of_monic_irreducible ℝ (inv_height_bound_iff_mul_mem γ)).map ofReal = _ from map_rational_transform ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.eventually_analytic_orbit_relation a p q m).1) fun μ m =>
      ⟨_, ((h.exi_104 (germ_inverse_identities β).2 (matrix_mul_inv_and_inv_mul δ).2 (matrix_mul_inv_and_inv_mul γ).1).eventually_analytic_orbit_relation a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← map_rational_matrix_mul_1, (matrix_mul_inv_and_inv_mul γ).1, matrix_invariant_one, one_mulVec]
end
variable (m : μ ∈ prime_quotient_substitution_relations D μ₀)
include m
theorem translated_coordinate_relation (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    bounded_aeval_of_common_denominator (φ I) ((exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1))).map φ) (complex_coordinate_components e (φ ∘ ((2 * I) • μ))) (zero_free_polydisc_iff_ring_bifiltration e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := derivation_tower_empty_tail e m
  obtain ⟨t, h⟩ := (translated_form_symmetric e a (φ ∘ ((2 * I) • μ))).1
  have k := map_extended_matrix e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.analytic_matrix_condition_20 g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.scalar_field_condition g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (spe_100 g r (.inr (.inr ⟨0, o⟩)))) (spe_100 g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, zero_off_diagonal_block_formula, zero_off_diagonal_block_formula, eq_comm] at this
  · exact (congrArg is_admissible_matrix.algebraic_descent_of_valuation_tests k).symm.trans (congrArg (Matrix.map · φ) ((a.l.scalar_field_condition g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem map_theta_polynomial (φ : ℝ →ₗ[ℚ] ℚ) : (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)).map φ = theta_polynomial_criterion e (φ ∘ ad_intertwine_mul_vec μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (commuting_nilpotent_derivation_reduction e a (translated_coordinate_relation e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem exists_rational_functional_and_solution : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = bounded_aeval_of_common_denominator 1 0 (complex_coordinate_components e x) (zero_free_polydisc_iff_ring_bifiltration e x) ∧ local_matrix_subgroup D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := translated_coordinate_relation e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (exists_nonzero_twisted_power_sum _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show local_matrix_subgroup D ℚ *ᵥ x = x + (-1 : ℚ) • scaled_corrections_mem_valuation_subring D ℚ *ᵥ x + (-1 : ℚ) • BinaryPolynomial_1 D ℚ *ᵥ x by linear_combination (norm := module) exists_approx_of_decomposition_invariant (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, pow_ratio_bounds_of_mul_eq e a (supported_monomial_degree_bound x), prod_ratio_le_of_pointwise_le e a (dot_product_singleton_words x), (coordinate_components_invariant_1 e a x).2.1, (coordinate_components_invariant_1 e a x).2.2]
    simp only [((a.l.scalar_field_condition g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [is_admissible_matrix.quotient_curve_label]
  · rw [mul_vec_projection, mulVec_neg, localize_at_element, hx, ← map_sum_mul_of_mem_subfield, mul_smul, mulVec_smul, ← (derivation_tower_empty_tail e m).2.1]
    exact funext fun i => by simp [block_mem_lie_algebra_iff]
include e in
theorem adjoint_shift_eq_add (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, ad_mul_vec_eq_neg_swap, refinement_smul_identity (iterated_derivation_property h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from eq_zero_of_dual_vanishes fun φ => inj e (by
      rw [prod_ratio_le_of_pointwise_le e a (linear_map_mem_weight_two h φ), prod_ratio_le_of_pointwise_le e a (G D ℚ 2).zero_mem, Subsingleton.elim (zero_free_polydisc_iff_ring_bifiltration e _) (zero_free_polydisc_iff_ring_bifiltration e 0)]) (by rw [mul_vec_eq_zero_of_higher_grade e (linear_map_mem_weight_two h φ), mulVec_zero])]
    simp
  · have : exists_ring_maps_with_nilpotent_images D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.scalar_field_condition g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((gram_form_eq_quadratic_of_sum e a h₀ _).symm.trans (translated_coordinate_relation e a m φ))).1.resolve_left o, exists_ring_maps_with_nilpotent_images, map_dot_product_rational]
      exact add_neg_cancel _
    rw [exists_ring_maps_with_nilpotent_images, smul_dotProduct, ← exists_ring_maps_with_nilpotent_images, smul_eq_mul] at this
    rw [show 2 * exists_ring_maps_with_nilpotent_images D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end ArithmeticMatrix.ProjectiveVarieties_1
