import P.TrdegOfIndependentCoordinatePolynomial_M30023
import P.FieldRangeLeOfRatiosGenerate_M57869
import P.EvalAppendRenameRight_M22530
import P.ExistsUniformValuationBoundOfIsAlgebra_M62124

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.PolynomialSubstitution_15 PeriodDomainRepresentation
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization derivation_to_triples stacked_period_matrix complex_of_rooted_direction_system)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound is_projective_tensor_power IteratedIdealBounds block_coordinate_linearity_and_recovery spe_100 exists_nonzero_twisted_power_sum local_component_lifting)
open ArithmeticMatrix.ProjectiveVarieties_1 (is_algebraic_of_mem_adjoin_1 compatible_presentation_maps)
open ArithmeticMatrix.matrix_index_condition (transformed_chart_value chart_value_bracket_eq_commutator)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ x y : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {A : transform_compatible n ℝ}

theorem ite_101 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem norm_le_of_intertwining (l : SiegelGeometry.coefficientNorm_1) {τ τ' : WittCoordinateLift g} (t : τ ∈ SiegelGeometry.exi_130 g) (t' : τ' ∈ SiegelGeometry.exi_130 g) {γ : upper_half_plane_relation g ℝ} (d : γ.det ^ 2 = 1)
    (h : exists_nonzero_twisted_power_sum γ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ') = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * exists_nonzero_twisted_power_sum γ) :
    ‖(derivation_to_triples τ * exists_nonzero_twisted_power_sum γ * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ SiegelGeometry.exi_130 g, exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : derivation_to_triples τ * exists_nonzero_twisted_power_sum γ * stacked_period_matrix τ' = 0 := by
    have := derivation_matrix_mul_eq_neg_transpose t.1 (finite_span_of_bounded_images ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← period_derivation_eq_transpose_mul_symplectic t.1] at this
    have k : derivation_to_triples τ * (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * exists_nonzero_twisted_power_sum γ) * stacked_period_matrix τ' = I • (derivation_to_triples τ * exists_nonzero_twisted_power_sum γ * stacked_period_matrix τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left ite_101
  generalize hm : derivation_to_triples τ * exists_nonzero_twisted_power_sum γ * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) = m
  have e1 : derivation_to_triples τ * exists_nonzero_twisted_power_sum γ = m * derivation_to_triples τ' := by
    rw [← fromCols_toCols (derivation_to_triples τ * exists_nonzero_twisted_power_sum γ)] at z hm ⊢
    rw [stacked_period_matrix, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [derivation_to_triples.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : WittCoordinateLift g, (derivation_to_triples τ).map (starRingEnd ℂ) = derivation_to_triples (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [derivation_to_triples, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (exists_nonzero_twisted_power_sum γ).map (starRingEnd ℂ) = exists_nonzero_twisted_power_sum γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : WittCoordinateLift g, (fromRows (derivation_to_triples τ) (derivation_to_triples (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [derivation_to_triples, derivation_to_triples, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • exists_nonzero_twisted_power_sum (τ.map im) from
      Matrix.ext fun i j => by simp [exists_nonzero_twisted_power_sum, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have spe_100 : fromRows (derivation_to_triples τ) (derivation_to_triples (τ.map (starRingEnd ℂ))) * exists_nonzero_twisted_power_sum γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (derivation_to_triples τ') (derivation_to_triples (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have finite_prime_condition_of_max_valuation_diff := congrArg (fun X => ‖det X‖) spe_100
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (exists_nonzero_twisted_power_sum γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at finite_prime_condition_of_max_valuation_diff
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g ite_101)) (by linarith)

theorem mul_vec_star {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : exists_nonzero_twisted_power_sum X *ᵥ star x = star (exists_nonzero_twisted_power_sum X *ᵥ x) := by ext; simp [exists_nonzero_twisted_power_sum, mulVec, dotProduct]
theorem star_sum_matrix_action (m : μ ∈ prime_quotient_substitution_relations D μ₀) : local_matrix_subgroup D ℂ *ᵥ (μ + star μ) = -derivation_valuation_bound_mono ℂ D.w := by
  obtain ⟨y, v, s, h, wed_100, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (iterate_mul_ad_formula h wed_100 hs).1
  rw [← show μ = twisted_mul_iterate D y v s from o, ← map_local_matrix_subgroup ofRealHom] at this
  erw [mulVec_add, ← map_local_matrix_subgroup ofRealHom, mul_vec_star, this]
  ext; simp [block_mem_lie_algebra_iff, ArithmeticMatrix.derivation_valuation_bound_mono]; ring
theorem mul_vec_mem_kernel (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (h : real_matrix_condition D μ₀ A) (o : local_matrix_subgroup D ℂ *ᵥ y = 0) : local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum A *ᵥ y = 0 := by
  have p := star_sum_matrix_action (mem_connectedComponentIn h₀)
  have p' := star_sum_matrix_action (transform_mem_substitution_relations h (mem_connectedComponentIn h₀))
  rw [← mul_vec_star, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, local_matrix_subgroup D ℂ *ᵥ x = -derivation_valuation_bound_mono ℂ D.w → local_matrix_subgroup D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(exists_uniform_witnesses x z).1, p, ad_neg_2, neg_mulVec, show ad D.L ℂ (derivation_valuation_bound_mono ℂ D.w) *ᵥ _ = _ from local_matrix_mul_vec_mem z]; simp
  have d := exists_approx_of_decomposition_invariant (D := D) (ad D.L ℂ x *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ y)
  rw [k _ _ p, (exists_uniform_witnesses x _).2.1, p, (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).1, (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).2.1, ad_neg_2, neg_mulVec,
    show ad D.L ℂ (derivation_valuation_bound_mono ℂ D.w) *ᵥ _ = _ from supported_monomial_degree_bound y, mulVec_zero] at d
  have s := add_mem (dot_product_singleton_words (D := D) (ad D.L ℂ x *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ y)) (dot_product_singleton_words y)
  rw [show y = BinaryPolynomial_1 D ℂ *ᵥ ad D.L ℂ x *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ y + BinaryPolynomial_1 D ℂ *ᵥ y - ad D.L ℂ x *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - exists_approx_of_decomposition_invariant (D := D) y, mulVec_sub, S.exists_cartan_fixed_pointwise h.2.2.1 s, (lie_automorphism_iff_lift.1 h.2.1).exists_integral_commutator_expansion, mulVec_sub, k _ _ p',
      (exists_evaluation_multiplier s).1, sub_zero]
theorem complex_kernel_iff_ad_zero : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = 0 ↔ local_matrix_subgroup D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => eq_of_rat_linear_forms fun φ => by
    rw [← local_matrix_base_change, map_mul_rational, S.linear_map_ad_mul_vec, (ProjectiveVarieties_1.rational_kernel_iff_ad_zero e).1 (by rw [← map_sum_mul_of_mem_subfield, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => eq_zero_of_dual_vanishes fun φ => by rw [map_sum_mul_of_mem_subfield, ProjectiveVarieties_1.rational_kernel_iff_ad_zero, ← S.linear_map_ad_mul_vec, ← map_mul_rational, local_matrix_base_change, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem complex_embedding_intertwines_ad (x : complex_coordinate_condition n ℂ) : minpoly_eq_of_monic_irreducible ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x) * minpoly_eq_of_monic_irreducible ℂ e.α :=
  matrix_ext_of_eval_eq fun y => by simpa only [mulVec_mulVec] using matrix_index_condition.map_adjoint_mul_vec e x y
theorem exists_real_invertible_intertwiner (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (h : real_matrix_condition D μ₀ A) : ∃ δ δ' : transform_compatible B.D.n ℂ, minpoly_eq_of_monic_irreducible ℂ e.α * exists_nonzero_twisted_power_sum A = δ * minpoly_eq_of_monic_irreducible ℂ e.α ∧ δ * δ' = 1 ∧ SurjectiveParabolicLieEndomorphism B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := ProjectiveVarieties_1.valuation_bound_of_derivation_stability e
  replace hs : minpoly_eq_of_monic_irreducible ℂ e.α * minpoly_eq_of_monic_irreducible ℂ s = 1 := by rw [← map_rational_matrix_mul_1, hs, matrix_invariant_one]
  obtain ⟨hm, i⟩ : SurjectiveParabolicLieEndomorphism D.L (exists_nonzero_twisted_power_sum A) ∧ exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum A⁻¹ = 1 := matrix_index_condition.parabolic_automorphism_and_mul_inv h
  have al : minpoly_eq_of_monic_irreducible ℂ e.α * exists_nonzero_twisted_power_sum A = minpoly_eq_of_monic_irreducible ℂ e.α * exists_nonzero_twisted_power_sum A * minpoly_eq_of_monic_irreducible ℂ s * minpoly_eq_of_monic_irreducible ℂ e.α := matrix_ext_of_eval_eq fun v => by
    have := (complex_kernel_iff_ad_zero e).1 (show minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ (v - minpoly_eq_of_monic_irreducible ℂ s *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, complex_kernel_iff_ad_zero, hm.adjoint_matrix_eq i]
    exact matrix_ext_of_eval_eq fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact mul_vec_mem_kernel h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, minpoly_eq_of_monic_irreducible ℂ e.α * (exists_nonzero_twisted_power_sum A⁻¹ * minpoly_eq_of_monic_irreducible ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (exists_nonzero_twisted_power_sum A), i, Matrix.one_mul, hs]
  · have := complex_embedding_intertwines_ad e (minpoly_eq_of_monic_irreducible ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (exists_nonzero_twisted_power_sum A), hm, ← Matrix.mul_assoc, complex_embedding_intertwines_ad]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, minpoly_eq_of_monic_irreducible, exists_nonzero_twisted_power_sum]

def valuation_nat_eq_one_of_comap_eq (x : complex_coordinate_condition n ℂ) : is_projective_tensor_power g r ℂ := of fun i j => (minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ x) i
theorem chart_coordinate_recovery {c a v S} (h : transformed_chart_value e ℂ x = bounded_aeval_of_common_denominator c a v S) : valuation_nat_eq_one_of_comap_eq e x = v := eq_of_rat_linear_forms fun φ => Matrix.ext fun i j => by
  have := congrFun (map_sum_mul_of_mem_subfield φ (is_algebraic_of_mem_adjoin_1 e j) x) i
  rw [ProjectiveVarieties_1.closed_translate_of_normal] at this
  exact this.trans ((congrFun₂ ((matrix_index_condition.map_transformed_chart_value e φ.toAddMonoidHom x).trans (matrix_index_condition.transformed_chart_value_eq_representation e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (PolynomialSubstitution_15.specialize_rename_apply ..))))
variable (a : EmbeddingWeightHypotheses) (exists_weighted_intertwiner : ∀ {x}, local_matrix_subgroup D ℂ *ᵥ x = 0 → ∃ S, transformed_chart_value e ℂ x = bounded_aeval_of_common_denominator 0 0 (valuation_nat_eq_one_of_comap_eq e x) S)
include a exists_weighted_intertwiner
theorem adjoint_coordinate_identity_1 (m : μ ∈ prime_quotient_substitution_relations D μ₀) (o : local_matrix_subgroup D ℂ *ᵥ x = 0) (j) :
    exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)) *ᵥ minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ x = minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := exists_weighted_intertwiner o
  have := (chart_value_bracket_eq_commutator e ((2 * I) • μ) x).symm
  rw [map_smul, ← (matrix_index_condition.field_range_le_of_ratios_generate e m).2.2.2, (a.l.analytic_matrix_condition_20 g r _ (matrix_index_condition.field_range_le_of_ratios_generate e m).1).2.2.1, h, ((a.l.scalar_field_condition g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show PlaceSpecialization (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1))) from finite_span_of_bounded_images ofRealHom ((a.G.f.coefficient_norm_1 g).1 _ (matrix_index_condition.field_range_le_of_ratios_generate e m).1.2).2.1) span_products_eq_prod_span, ad_smul_of_comm_ring, smul_mulVec] at this
  funext i
  have := congrFun₂ (chart_coordinate_recovery e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, valuation_nat_eq_one_of_comap_eq, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem kernel_bracket_entry (o : local_matrix_subgroup D ℂ *ᵥ x = 0) (o' : local_matrix_subgroup D ℂ *ᵥ y = 0) (j) : (minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ y =
    2⁻¹ * transformed_chart_value e ℂ (ad D.L ℂ x *ᵥ y) (spe_100 g r (.inr (.inl j))) (spe_100 g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := exists_weighted_intertwiner o
  obtain ⟨S', h'⟩ := exists_weighted_intertwiner o'
  rw [chart_value_bracket_eq_commutator, h, h', ((a.l.scalar_field_condition g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 span_products_eq_prod_span span_products_eq_prod_span, show bounded_aeval_of_common_denominator _ _ _ _ _ _ = bilinear_operation_bound (valuation_nat_eq_one_of_comap_eq e x) (valuation_nat_eq_one_of_comap_eq e y) j j by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul],
    bilinear_operation_bound, Matrix.sub_apply, ← transpose_apply ((valuation_nat_eq_one_of_comap_eq e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem recursive_weight_bound (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (h : real_matrix_condition D μ₀ A) : ∃ γ : upper_half_plane_relation g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, local_matrix_subgroup D ℂ *ᵥ x = 0 → valuation_nat_eq_one_of_comap_eq e (exists_nonzero_twisted_power_sum A *ᵥ x) = exists_nonzero_twisted_power_sum γ * valuation_nat_eq_one_of_comap_eq e x) ∧
    ∀ μ ∈ prime_quotient_substitution_relations D μ₀, exists_nonzero_twisted_power_sum γ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (e.σ (exists_nonzero_twisted_power_sum A *ᵥ μ)).1)) * exists_nonzero_twisted_power_sum γ := by
  obtain ⟨F, hF⟩ := ProjectiveVarieties_1.ordered_iso_mul_inv e a
  obtain ⟨γ, eγ⟩ : ∃ γ : upper_half_plane_relation g ℝ, exists_nonzero_twisted_power_sum γ = ∑ j, minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) * exists_nonzero_twisted_power_sum A * minpoly_eq_of_monic_irreducible ℂ (F j) :=
    ⟨∑ j, minpoly_eq_of_monic_irreducible ℝ (is_algebraic_of_mem_adjoin_1 e j) * A * minpoly_eq_of_monic_irreducible ℝ (F j), by ext; simp [exists_nonzero_twisted_power_sum, minpoly_eq_of_monic_irreducible, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) * minpoly_eq_of_monic_irreducible ℂ (F j) = 1 := by
    simp only [← map_rational_matrix_mul_1]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, minpoly_eq_of_monic_irreducible ℂ (F i) * minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) = if i = j then scaled_corrections_mem_valuation_subring D ℂ else 0 := fun i j => by
    rw [← map_rational_matrix_mul_1, hF.2.2]
    split_ifs
    exacts [correction_base_change, Matrix.map_zero _ Rat.cast_zero]
  have map_ring_bifiltration_exp_mul_exp : ∀ j v, minpoly_eq_of_monic_irreducible ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = scaled_corrections_mem_valuation_subring D ℚ * F j from matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, (matrix_actions_of_mem_middle (hF.2.1 j v)).2.1], map_rational_matrix_mul_1, correction_base_change, ← mulVec_mulVec]
    exact supported_monomial_degree_bound _
  have lie_bracket_matrix_intertwine : ∀ j, minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) * scaled_corrections_mem_valuation_subring D ℂ = minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) := fun j => by rw [← correction_base_change, ← map_rational_matrix_mul_1, ProjectiveVarieties_1.correction_mul_eq_intertwiner e a]
  have gc : ∀ j x, local_matrix_subgroup D ℂ *ᵥ x = 0 → exists_nonzero_twisted_power_sum γ *ᵥ minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ x = minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) *ᵥ exists_nonzero_twisted_power_sum A *ᵥ x := fun j x o => by
    conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, o, zero_add, mulVec_add, S.exists_cartan_fixed_pointwise h.2.2.1 (dot_product_singleton_words x), mulVec_add]
    rw [← lie_bracket_matrix_intertwine, ← mulVec_mulVec (BinaryPolynomial_1 D ℂ *ᵥ x), (exists_evaluation_multiplier (dot_product_singleton_words x)).2.1, mulVec_zero, add_zero, lie_bracket_matrix_intertwine, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => matrix_ext_of_eval_eq fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (matrix_actions_of_mem_middle (map_ring_bifiltration_exp_mul_exp j v)).1
    simp only [← mulVec_mulVec]
    rw [adjoint_coordinate_identity_1 e a exists_weighted_intertwiner m o, gc _ _ o, adjoint_coordinate_identity_1 e a exists_weighted_intertwiner (transform_mem_substitution_relations h m) (mul_vec_mem_kernel h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (exists_uniform_witnesses _ _).1, o]; simp), mulVec_add (exists_nonzero_twisted_power_sum A), mulVec_smul, mulVec_smul, (lie_automorphism_iff_lift.1 h.2.1).exists_integral_commutator_expansion]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (is_algebraic_of_mem_adjoin_1 e j * F j)ᵀ * -J (Fin g) ℚ * (is_algebraic_of_mem_adjoin_1 e j * F j) = K
  have pd : (minpoly_eq_of_monic_irreducible ℝ K * complex_of_rooted_direction_system (local_component_lifting (e.σ μ₀).1)).PosDef := by
    convert ProjectiveVarieties_1.pos_def_sum_congruences (ProjectiveVarieties_1.symplectic_product_pos_def e a m) (E := fun j => minpoly_eq_of_monic_irreducible ℝ (is_algebraic_of_mem_adjoin_1 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show minpoly_eq_of_monic_irreducible ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change minpoly_eq_of_monic_irreducible ℝ _ * _ = _
    rw [map_rational_matrix_mul_1 _ (is_algebraic_of_mem_adjoin_1 e j * F j), map_rational_matrix_mul_1 _ (-J _ ℚ), ProjectiveVarieties_1.matrix_base_change_transpose, mul_assoc, hF.real_lift_commutes_with_period a h₀ m]
    simp only [mul_assoc]
  have com_109 : (minpoly_eq_of_monic_irreducible ℂ K).det ≠ 0 := by
    rw [← map_rational_transform ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have shifted_commutator_sandwich_eq_zero : (exists_nonzero_twisted_power_sum γ)ᵀ * minpoly_eq_of_monic_irreducible ℂ K * exists_nonzero_twisted_power_sum γ = minpoly_eq_of_monic_irreducible ℂ K := by
    rw [← hK, show minpoly_eq_of_monic_irreducible ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => exists_endomorphism_of_transcendence_basis fun x y => ?_
    have o := fun x => (matrix_actions_of_mem_middle (map_ring_bifiltration_exp_mul_exp j x)).1
    have u : minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) * minpoly_eq_of_monic_irreducible ℂ (F j) * exists_nonzero_twisted_power_sum γ = minpoly_eq_of_monic_irreducible ℂ (is_algebraic_of_mem_adjoin_1 e j) * exists_nonzero_twisted_power_sum A * minpoly_eq_of_monic_irreducible ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (minpoly_eq_of_monic_irreducible ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, lie_bracket_matrix_intertwine], by simp [o.symm]]
    change _ ⬝ᵥ (_ * minpoly_eq_of_monic_irreducible ℂ _ * _) *ᵥ _ = _ ⬝ᵥ minpoly_eq_of_monic_irreducible ℂ _ *ᵥ _
    rw [map_rational_matrix_mul_1 _ (is_algebraic_of_mem_adjoin_1 e j * F j), map_rational_matrix_mul_1 _ (-J _ ℚ), ProjectiveVarieties_1.matrix_base_change_transpose, show minpoly_eq_of_monic_irreducible ℂ (-J (Fin g) ℚ) = -minpoly_eq_of_monic_irreducible ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, ProjectiveVarieties_1.rat_cast_symplectic_matrix, map_rational_matrix_mul_1, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (exists_nonzero_twisted_power_sum γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [kernel_bracket_entry e a exists_weighted_intertwiner (o _) (o _), kernel_bracket_entry e a exists_weighted_intertwiner (mul_vec_mem_kernel h₀ h (o _)) (mul_vec_mem_kernel h₀ h (o _)), ← (lie_automorphism_iff_lift.1 h.2.1).exists_integral_commutator_expansion, S.exists_cartan_fixed_pointwise h.2.2.1 (bracket_mem_second_step (map_ring_bifiltration_exp_mul_exp j x) (map_ring_bifiltration_exp_mul_exp j y))]
  replace shifted_commutator_sandwich_eq_zero := congrArg det shifted_commutator_sandwich_eq_zero
  rw [det_mul, det_mul, det_transpose, show (exists_nonzero_twisted_power_sum γ).det = γ.det from (ofRealHom.map_det _).symm] at shifted_commutator_sandwich_eq_zero
  exact_mod_cast mul_left_cancel₀ com_109 (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination shifted_commutator_sandwich_eq_zero)
end ArithmeticAlgebra.DirectSumDecomposition
