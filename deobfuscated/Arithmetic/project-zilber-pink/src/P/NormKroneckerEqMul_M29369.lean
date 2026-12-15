import P.HomogeneousSystemOfIntegralExtension_M19001
import P.NumberFieldPolynomialGrowthBound_M37361
import P.ExistsExponentialCountingParameters_M13951

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialMatrixSubspaces
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.ConjugateIntegralOrder
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion exists_valuation_comparison_family theta_locus_at)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant matrix_subspace_map_condition DifferentialHeightData TorusCoordinateRealization bounded_lift_relation bounded_period_condition Gal_100 RationalAndLocalMatrixData preserves_tagged_data dou_100 coordinate_estimate_eq homogeneous_of_coordinate_eq coordinate_estimates_map ht_nonneg_of_number_field height_eq_of_complex_coordinates_eq adjugate_entry_mem number_field_sup_adjoin_range)
open differentiable_function_integral_estimate (ConjugateIntegralOrder FiniteMatrixPresentation EquivariantFiltrationFamily)
open differentiable_function_integral_estimate.P (transfer_derivation_bounds conjugate_integral_order_spec conjugate_order_of_bounded_features finite_feature_double block_entry_formulas)
open PolynomialMatrix_4 (E Le valuation_comparison_of_relations)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {B : PeriodDomainRepresentation g} (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (C : B.D.LevelIndexedCoordinateFamily) (C' : B.E.LevelIndexedCoordinateFamily)

structure PolynomialMatrixComplexityBounds (U c c1 operators_commute : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  exi_138 : PolynomialMatrix_4.ContainsSpecialLinear_1 U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log operators_commute ≤ U ∧ 0 < operators_commute ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : Equ_100, (∀ k : Equ_100, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ LevelFieldConditions 𝒟 C C' K
  ar : ConjugateIntegralOrder (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) (map_aeval_eq_zero_of_ker_le M 𝔲) V q →
    q' ∈ V ∧ SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M))) (map_aeval_eq_zero_of_ker_le M 𝔲 q') = SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M))) (map_aeval_eq_zero_of_ker_le M 𝔲 q) ∧ ¬ theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) (map_aeval_eq_zero_of_ker_le M 𝔲) V q'
  li : ∀ p ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) p, is_admissible_matrix.galois_equivariant_correspondence_growth.NormalizedWeightCoordinates M 𝔲 T ∧ ∀ (k : Equ_100) [NumberField k], dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ (RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T))).ncard ≤ U
  inv_product_pos_and_le_inv_mul_pow : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y y', TorusCoordinateRealization M T k y → TorusCoordinateRealization M T' k y' →
    (DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T'))) (ht y / A + A ^ c1) ∨ bounded_lift_relation 𝔲 (A ^ c1) T T') ∧
    (DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧
      (T' ∉ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T) ∨ Gal_100 M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ bounded_period_condition 𝔲 (E 170 R') T')
  level_product_equiv : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : Equ_100) [NumberField k] ξ, equivariant_coordinate_condition_1 C y k ξ → C.GeneratedFunctionAlgebra k y' → finite_scale_index.H.projective_point_field_condition B.D y (A ^ c) ∨
    DifferentialHeightData k (fun O => finite_scale_index.H.CoprimeTripleSequence C y O ∨ (matrix_subspace_map_condition (definable_coordinate_bounds (C.θ 3 y)) (definable_coordinate_bounds (C.θ 3 y')) O ∧ y' ∉ finite_scale_index.mem_of_iterate_smul_relation (B.D.norm_kronecker_eq_mul 3) {y})) (ht ξ / A + A ^ c)
  embedding_weight_criterion : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : Equ_100) [NumberField k₀] [NumberField k], C'.GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → C'.GeneratedFunctionAlgebra k y' →
    ScaleDominates B.E (A ^ c) y y' ∨ DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds (C'.θ 3 y)) (definable_coordinate_bounds (C'.θ 3 y'))) (field_height_constant k₀ / A + (A + finrank ℚ k) ^ c)
  valuation_condition_of_embedding_weights : ∀ y (k : Equ_100) [NumberField k] ξ (t : ℝ), equivariant_coordinate_condition_1 C y k ξ → DifferentialHeightData k (finite_scale_index.H.CoprimeTripleSequence C y) t → ht ξ ≤ c * (field_height_constant k + t + (finrank ℚ k : ℝ) ^ 2)
  exists_period_growth_index : ∀ y ∈ B.D.X, ∀ (k : Equ_100) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = definable_coordinate_bounds (C.θ M y) i) → (∃ ξ, equivariant_coordinate_condition_1 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (operators_commute : ℂ) = 1 → matrix_subspace_map_condition (definable_coordinate_bounds (C.θ M y)) (definable_coordinate_bounds (C.θ M y')) O → matrix_subspace_map_condition (definable_coordinate_bounds (C.θ 3 y)) (definable_coordinate_bounds (C.θ 3 y')) O ∧
        (¬ finite_scale_index.H.CoprimeTripleSequence C y O → y' ∈ finite_scale_index.mem_of_iterate_smul_relation (B.D.norm_kronecker_eq_mul 3) {y} → y' ∈ finite_scale_index.mem_of_iterate_smul_relation (B.D.norm_kronecker_eq_mul M) {y})
  finite_set_condition_of_polynomial : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M))) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧ bounded_lift_relation 𝔲 N s.1 p.1 ∧ ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s)) →
    (∀ p ∈ T, ∀ q ∈ T, HomogeneousEliminationData ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) p) ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) (map_aeval_eq_zero_of_ker_le M 𝔲) V p
  hb : ∀ x ∈ V, ¬ theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) (map_aeval_eq_zero_of_ker_le M 𝔲) V x → ∀ (k k₁ : Equ_100) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = definable_coordinate_bounds (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → dou_100 M ∈ k →
      (∀ i, definable_coordinate_bounds (𝒟.θ x.1) i ∈ k) → TorusCoordinateRealization M x.1 k₁ y → is_admissible_matrix.galois_equivariant_correspondence_growth.NormalizedWeightCoordinates M 𝔲 x.1 → DifferentialHeightData k (Gal_100 M 𝔲 x.1) t →
        ht y ≤ U * (field_height_constant k + t + finrank ℚ k + (ht α' + ht ω))

theorem norm_kronecker_eq_mul {U c β : ℕ} (h_loc_2271 : PolynomialMatrix_4.ContainsSpecialLinear_1 U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_⟩ <;>
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem transfer_bound_mul (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) {k : Equ_100} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : transfer_derivation_bounds (x * y) ≤ transfer_derivation_bounds x + transfer_derivation_bounds y := by
  have e := block_entry_formulas h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show transfer_derivation_bounds (x * y) = _ from e, show transfer_derivation_bounds x = _ from block_entry_formulas h0 k ⟨x, a⟩, show transfer_derivation_bounds y = _ from block_entry_formulas h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem field_height_constant_nonneg (k : Equ_100) [NumberField k] : 0 ≤ field_height_constant k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] PolynomialMatrix_4.E in
theorem exists_quartic_duplication_matrix (a : EmbeddingWeightHypotheses) {U c c1 operators_commute μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : PolynomialMatrixComplexityBounds 𝒟 C C' U c c1 operators_commute α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : ConjugateIntegralOrder α d H) (A2 : ConjugateIntegralOrder (Sum.elim α (definable_coordinate_bounds ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) p))) d t) (off_diagonal_entry_eq_zero : ¬ theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) (map_aeval_eq_zero_of_ker_le M 𝔲) V p) :
    ConjugateIntegralOrder (Sum.elim α (definable_coordinate_bounds ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) σ p p' ∧ (bounded_period_condition 𝔲 (E 170 (E 1 U)) p'.1 ∨ finite_scale_index.H.projective_point_field_condition B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨h_loc_2271, ⟨l1, h_loc_11205, h_loc_318, h_loc_19327, matrix_relation_complexity_bound, normal_level_polynomial_bound⟩, ⟨K, coordinate_bilinear_form, complex_function_space, F⟩, h_arg_14268, ne, cf, li, inv_product_pos_and_le_inv_mul_pow, level_product_equiv, embedding_weight_criterion, valuation_condition_of_embedding_weights, exists_period_growth_index, finite_set_condition_of_polynomial, hb⟩ := J
  have A := SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem a.G.f.siegel_algebra_condition
  have h0 := a.h0
  obtain ⟨q0, definable_determinant_product_equations, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := norm_kronecker_eq_mul h_loc_2271 h_loc_11205 rfl
  have bQ := h_loc_2271.E 1
  generalize E 1 U = Q at *
  have dedekind_valuation_condition_1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) h_loc_2271)
  obtain ⟨β, hβ, q0, definable_determinant_product_equations, bracket_quadratic_form_le⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast definable_determinant_product_equations, by exact_mod_cast bracket_quadratic_form_le⟩
  have differential_field_condition_11 : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have exists_preimage_of_mem_degree_zero : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [differential_field_condition_11]
  have h_loc_15412 := inv_product_pos_and_le_inv_mul_pow _ exists_preimage_of_mem_degree_zero Q (by omega) q0
  have lL := Real.log_natCast_nonneg operators_commute
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at bracket_quadratic_form_le
  refine or_iff_not_imp_right.2 fun h_arg_3936 => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, CompatibleLevelOperators, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have summand_witt_lift : x ∈ B.X r := ⟨CompatibleLevelOperators.1, ex ▸ pm.2⟩
  have cusp_norm_bounds : ∀ {κ : Type} (v : κ → ℂ), HomogeneousEliminationData v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have matrix_tuple_value : HomogeneousEliminationData ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) p) ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) x) := homogeneous_elimination_comp ((𝒟.sep _ pm.1 _ CompatibleLevelOperators.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ CompatibleLevelOperators)) (ex ▸ cusp_norm_bounds _)
  obtain ⟨valuation_extension_of_weighted_sequences, -, complex_coordinate_transform_1⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, summand_witt_lift, matrix_tuple_value⟩ hp off_diagonal_entry_eq_zero
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have h_loc_6610 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) σ x x' →
      ¬ bounded_period_condition 𝔲 (E 170 Q) x'.1 ∧ ¬ finite_scale_index.H.projective_point_field_condition B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s exists_alg_equiv_of_fixed_values => not_or.1 fun u =>
    h_arg_3936 ⟨σ, x', fun i => s (some i), ⟨pm, exists_alg_equiv_of_fixed_values.2.1, homogeneous_of_coordinate_eq (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [coordinate_estimates_map exists_alg_equiv_of_fixed_values, coordinate_estimate_eq matrix_tuple_value]; ext i; simp [definable_coordinate_bounds])⟩, u.imp_right fun ⟨U, Y, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ => ⟨U, Y, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube.trans definable_determinant_product_equations⟩⟩
  obtain ⟨integral_matrix_hypotheses_of_growth, exists_bezout_on_zero_locus⟩ := h_loc_6610 (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨summand_witt_lift, summand_witt_lift, cusp_norm_bounds _⟩
  clear h_arg_3936
  obtain ⟨dg, -, -⟩ := conjugate_integral_order_spec h0 A2
  obtain ⟨-, Ha, H0⟩ := conjugate_integral_order_spec h0 A1
  obtain ⟨hge_100, h_arg_12194, -⟩ := conjugate_integral_order_spec h0 h_arg_14268
  rw [← coordinate_estimate_eq matrix_tuple_value] at dg ⊢
  have h_le_4049 : ∀ o, transfer_derivation_bounds (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(h_arg_12194 ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (definable_coordinate_bounds ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : Equ_100) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, scaled_product_le⟩ : ∃ (k : Equ_100) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := hge_100.elim dg
    have h_loc_24935 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, number_field_sup_adjoin_range ⊥ fun i => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k₀ (h_loc_24935 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_loc_24935)))).trans d0⟩
  have exists_level_fixing_number_field : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → preserves_tagged_data O σ → ∀ a ∈ (⊥ : Equ_100), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ adjugate_entry_mem ⊥ ξ i
  replace coordinate_bilinear_form := coordinate_bilinear_form k (mk (.inl none))
  obtain ⟨m1, dot_product_singleton_words⟩ := F.pow_mul_mem_of_span_mul_le a summand_witt_lift coordinate_bilinear_form fun i => mk (.inr i)
  obtain ⟨h_loc_23158, eta_nat_add⟩ := hn k (coordinate_bilinear_form F.z) m1
  replace h_loc_23158 : ∀ i, IsAlgebraic ℚ (exists_unique_adic_variable_lift 𝒟 C C' x i) := Sum.rec h_loc_23158 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, dot_product_singleton_words i⟩ : k))
  obtain ⟨k₁, _, h_arg_14589, h_mem_878, eta_nat_add, h_arg_1429⟩ : ∃ (k₁ : Equ_100) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, exists_unique_adic_variable_lift 𝒟 C C' x i ∈ k₁) ∧
      (RationalAndLocalMatrixData k (exists_unique_adic_variable_lift 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := number_field_sup_adjoin_range k h_loc_23158
    have u : (RationalAndLocalMatrixData k (exists_unique_adic_variable_lift 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (dot_product_singleton_words i)).trans (s' _ (dot_product_singleton_words i)).symm))
      (is_admissible_matrix.galois_equivariant_correspondence_growth.finite_and_ncard_le_finrank k _ fun i => adjugate_entry_mem k (exists_unique_adic_variable_lift 𝒟 C C' x) (Sum.inl i)).1).trans eta_nat_add
    exact ⟨_, this, le_sup_left, adjugate_entry_mem k _, u, is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_comparison_iff A k h_loc_23158 u⟩
  obtain ⟨y, homogeneous_system_of_integral_extension⟩ : ∃ y, TorusCoordinateRealization M x.1 k₁ y := ⟨_, (F.homogeneous_system_of_integral_extension summand_witt_lift (coordinate_bilinear_form.trans h_arg_14589) h_mem_878).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = definable_coordinate_bounds (C.θ M x.2) i := ⟨fun i => ⟨_, dot_product_singleton_words (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, dependent_pair_germ_bound, finite_prime_condition_of_max_valuation_diff⟩, lv⟩ := exists_period_growth_index _ summand_witt_lift.2 k ω (coordinate_bilinear_form F.unit_equation_ratio_height_le) (coordinate_bilinear_form F.blo_106) hω
  obtain ⟨h_loc_21711, h_arg_6406⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.finite_and_ncard_le_finrank ⊥ k mk
  obtain ⟨𝒮, h_arg_627, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = RationalAndLocalMatrixData ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨h_loc_21711.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ h_loc_21711.diff]; exact (Set.ncard_le_ncard Set.diff_subset h_loc_21711).trans h_arg_6406⟩
  have h_le_8259 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, sublattice_degree_inequalities, two_mul_I_ne_zero⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.exists_level_assignment 𝒮 (fun i coordinate_values => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (definable_coordinate_bounds ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) x')) = coordinate_values ∧
      bounded_lift_relation 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ ScaleDominates B.E (((β * 2 ^ i) ^ 2) ^ c) (B.image_kernel_factorizations x') (B.image_kernel_factorizations x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have log_product_ratio_le_matrix_bound : 2 ≤ β * 2 ^ i := differential_field_condition_11.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine integral_coordinate_specialization log_product_ratio_le_matrix_bound (fun f => finite_set_condition_of_polynomial x summand_witt_lift (SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M))) (map_aeval_eq_zero_of_ker_le M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans log_product_ratio_le_matrix_bound)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, exists_alg_equiv_of_fixed_values⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' exists_alg_equiv_of_fixed_values valuation_extension_of_weighted_sequences complex_coordinate_transform_1
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (sublattice_degree_inequalities.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have frame_residual := ht_nonneg_of_number_field y
  have z0 := ht_nonneg_of_number_field z
  have mul_mem_both := field_height_constant_nonneg k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have pol_105 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + field_height_constant k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + field_height_constant k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s tez_100 twm_100 analytic_tensor_entry => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right tez_100 (sq_nonneg _)) ((scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero u v).2.2.2 s twm_100 analytic_tensor_entry)
  have mem_102 := fun i u c' v w tez_100 => le i u c' v w 0 tez_100 le_rfl (sq_nonneg _)
  simp only [add_zero] at mem_102
  obtain ⟨height_one_prime_weight, hl⟩ : ∃ height_one_prime_weight, height_one_prime_weight = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift.number_field_height_estimate_2 a.G.f.siegel_algebra_condition ⊥ 1 one_pos exists_level_fixing_number_field _ ξ k 𝒮
    (fun t => height_one_prime_weight + U ^ 3 * ((ht y + ht z + field_height_constant k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log operators_commute + Y))) hk h_arg_627 fun coordinate_values h' k' _ transfer_of_algebraic_independent_images h_mem_1746 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_arg_627.le h'
      obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hj fun i => σ₀ (ξ i)
      show DifferentialHeightData k' _ (height_one_prime_weight + U ^ 3 * ((ht y + ht z + field_height_constant k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log operators_commute + Y)))
      generalize j _ = i at derivation_coordinate_eq_sum deriv_eq_sub_base_value ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (is_admissible_matrix.galois_equivariant_correspondence_growth.height_bound_for_tagged_conjugates a.wt h0 k' (transfer_of_algebraic_independent_images (mk (.inl o))) (h_mem_1746 (.inl o)) ho (h_le_4049 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (is_admissible_matrix.galois_equivariant_correspondence_growth.adjoin_range_compositum_bound A a.wt ⊥ k k' hk one_pos exists_level_fixing_number_field h_loc_23158 eta_nat_add s0 transfer_of_algebraic_independent_images h_mem_1746
        (t := (ht y + ht z + field_height_constant k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log operators_commute + Y)) (by positivity) fun σ mul_vec_eq_zero_of_det_ne_zero s2 k₃ _ h_lt_204 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have determinant_product_equations_of_pos : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := complex_function_space σ (determinant_product_equations_of_pos none)
      obtain ⟨x', exists_alg_equiv_of_fixed_values, e⟩ := F.exists_alg_equiv_of_fixed_values a s1 summand_witt_lift
      have e' : Sum.elim a' (definable_coordinate_bounds ((exists_generators_with_coordinate_ratios 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (coordinate_estimates_map exists_alg_equiv_of_fixed_values) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.homogeneous_system_of_integral_extension summand_witt_lift (coordinate_bilinear_form.trans h_lt_204) ad_cube_apply_eq_ad_apply
      obtain ⟨p2, r2⟩ := F.homogeneous_system_of_integral_extension exists_alg_equiv_of_fixed_values.2.1 (coordinate_bilinear_form.trans h_lt_204) (e ▸ number_field_polynomial_data_2)
      have hy := (height_eq_of_complex_coordinates_eq h0 fun i => (p1.2.2 i).trans (homogeneous_system_of_integral_extension.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + field_height_constant k by linarith only [z0, mul_mem_both])
      have hz := (height_eq_of_complex_coordinates_eq h0 fun i => (r1.2 i).trans (dependent_pair_germ_bound.2 i).symm).trans_le (show ht z ≤ ht y + ht z + field_height_constant k by linarith only [frame_residual, mul_mem_both])
      have A2 := (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero derivation_coordinate_eq_sum l1).2.1.trans' differential_field_condition_11
      rw [← e]
      rcases deriv_eq_sub_base_value with rfl | quadratic_forms_eq_sum_embeddings
      · by_cases o : x'.1 ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) x.1)
        · refine is_admissible_matrix.galois_equivariant_correspondence_growth.DifferentialHeightData.mono (differential_height_of_unit_implication a.wt h_loc_19327 ((level_product_equiv _ exists_preimage_of_mem_degree_zero _ _ k₃ _ r1 r2.1).resolve_left exists_bezout_on_zero_locus) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨coordinate_condition_reindex_1 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.nonproportional_of_distinct_unit_residues summand_witt_lift exists_alg_equiv_of_fixed_values.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ exists_alg_equiv_of_fixed_values.2.1.2 O v (coordinate_condition_reindex_1 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [mem_102 0 derivation_coordinate_eq_sum _ le_rfl _ hz]
        · exact ((h_loc_15412 _ _ k₃ _ _ p1 p2).2.resolve_right (h_loc_6610 _ _ determinant_product_equations_of_pos exists_alg_equiv_of_fixed_values).1).mono (fun O m => ⟨coordinate_condition_reindex_1 m .inl, .inl o⟩)
            (by linarith only [lL, mem_102 0 derivation_coordinate_eq_sum _ l1 _ hy])
      rcases (inv_product_pos_and_le_inv_mul_pow _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, tez_100, w⟩
      · exact w.mono (fun O m => coordinate_condition_reindex_1 m .inl) (by linarith only [lL, mem_102 i derivation_coordinate_eq_sum _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := conjugate_field_condition σ hk (k₃ := k₃) (fun t u => (mul_vec_eq_zero_of_det_ne_zero t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (determinant_product_equations_of_pos o) (h_lt_204 (mk (.inl o)))) fun i => number_field_polynomial_data_2 (.inr (.inl i)))
      rcases embedding_weight_criterion _ A2 _ _ k₀ (k ⊔ k₀) ⟨map_mem_base_domain exists_alg_equiv_of_fixed_values.2.1, inferInstance, s1 _ F.h_le_963 ▸ map_ring_bifiltration_exp_mul_exp _ (coordinate_bilinear_form F.h_le_963), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.block_matrix_complexity_bound s1 exists_alg_equiv_of_fixed_values) (s, t)) (map_ring_bifiltration_exp_mul_exp _ (dot_product_singleton_words (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨map_mem_base_domain summand_witt_lift, inferInstance,
          le_sup_left (a := k) (coordinate_bilinear_form F.h_le_963), fun s t => le_sup_left (a := k) (dot_product_singleton_words (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (quadratic_forms_eq_sum_embeddings ⟨x', ⟨σ, determinant_product_equations_of_pos, exists_alg_equiv_of_fixed_values⟩, e', ⟨𝔮, N₁, tez_100.trans (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero derivation_coordinate_eq_sum l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le h_lt_204 lie_bracket_matrix_intertwine)).1 v).mono (fun O m => matrix_subspace_map_of_coordinates (coordinate_condition_reindex_1 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i derivation_coordinate_eq_sum _ le_rfl (field_height_constant k₀) _ (by linarith only [f1, frame_residual, z0]) (Nat.cast_nonneg _) f2])
  have diagonal_exponent_le_add_one : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + field_height_constant k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + field_height_constant k) / β + Y :=
    fun c' v u w => (mem_102 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le differential_field_condition_11) (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero (Nat.zero_le _) v).2.1) le_rfl)
  have h_ne_zero_720 := two_pos.trans_le differential_field_condition_11
  have e2 := (valuation_condition_of_embedding_weights _ k z _ dependent_pair_germ_bound (((level_product_equiv _ exists_preimage_of_mem_degree_zero _ _ k z dependent_pair_germ_bound dependent_pair_germ_bound.1).resolve_left exists_bezout_on_zero_locus).mono (fun _ => .inl)
    (diagonal_exponent_le_add_one _ le_rfl _ (by linarith only [frame_residual, mul_mem_both])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_loc_11205) (by positivity))
  have spe_100 := hb x valuation_extension_of_weighted_sequences complex_coordinate_transform_1 k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + field_height_constant k) / β + Y)) (by positivity) (coordinate_bilinear_form F.z) m1 homogeneous_system_of_integral_extension nm
    (((a.wt k).2.2.2 k₁ _ _ U h_arg_14589).2 h_arg_1429 (((h_loc_15412 _ _ k₁ y y homogeneous_system_of_integral_extension homogeneous_system_of_integral_extension).2.resolve_right integral_matrix_hypotheses_of_growth).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (diagonal_exponent_le_add_one _ l1 _ (by linarith only [z0, mul_mem_both]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (height_eq_of_complex_coordinates_eq h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have h_loc_21143 : (U : ℝ) + 1 ≤ Q := by exact_mod_cast eva_104
  obtain ⟨integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := exists_exponential_counting_parameters (X := d + H + 2) frame_residual z0 mul_mem_both dedekind_valuation_condition_1 eventually_zero_of_wronskian_eq_zero H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 h_le_8259)
    (le_trans (by exact_mod_cast scaled_product_le) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) h_loc_318 (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj bracket_quadratic_form_le definable_formula_exists_arrays h_loc_21143 e1 e2
    (finite_prime_condition_of_max_valuation_diff.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_loc_11205) (by positivity))) spe_100
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have commutator_eq_pairing_smul : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at log_product_ratio_le_matrix_bound commutator_eq_pairing_smul integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq ⊢
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q := by linarith only [h_loc_21143, dedekind_valuation_condition_1]
  have h_loc_18786 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [log_product_ratio_le_matrix_bound]) has_maximal_galois_displacement).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le has_maximal_galois_displacement (by linarith only [log_product_ratio_le_matrix_bound])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.matrix_image_feature_bounds h0 𝒟.α (x := SiegelGeometry.F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => h_mem_878 (.inl (i, _))⟩
    (fun i => ((conjugate_integral_order_spec h0 ⟨k₁, inferInstance, y, le_rfl, homogeneous_system_of_integral_extension.2.2, integral_polynomial_hypothesis_of_aux_conditions⟩).2.1 (i, _) :)) (frame_residual.trans integral_polynomial_hypothesis_of_aux_conditions) matrix_relation_complexity_bound
  have polynomial_bound_by_sixth_power := finite_feature_double h0 n1 power_growth_estimate_of_le_pow
  rw [is_admissible_matrix.galois_equivariant_correspondence_growth.matrix_image_coordinates_eq 𝒟 (differentiable_function_integral_estimate.P.projective_ratio_map n0)] at polynomial_bound_by_sixth_power
  have eight_mul_sq_le_add_three_cube := (conjugate_integral_order_spec h0 ⟨k, inferInstance, ω, le_rfl, hω, eval_zero_combination_eq_sq⟩).2.1
  have ScaledDerivationConditions := frame_residual.trans integral_polynomial_hypothesis_of_aux_conditions
  have mixed_sum_le_cube := mul_le_mul_of_nonneg_right h_loc_21143 ScaledDerivationConditions
  have triple_mul_le_cube := le_mul_of_one_le_left ScaledDerivationConditions has_maximal_galois_displacement
  obtain ⟨k₂, n₂, w, evr_100, blm_100, def_100⟩ := conjugate_order_of_bounded_features h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [commutator_eq_pairing_smul, h_loc_18786, triple_mul_le_cube, ScaledDerivationConditions])
    · exact (congrArg transfer_derivation_bounds (mul_div_mul_comm _ _ _ _)).trans_le ((transfer_bound_mul h0 (m1 (i.1.1, i.2.1)) (dot_product_singleton_words (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (polynomial_bound_by_sixth_power _) (eight_mul_sq_le_add_three_cube (i.1.2, i.2.2))).trans (by linarith only [mixed_sum_le_cube, ScaledDerivationConditions])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, evr_100, blm_100, def_100.trans (differentiable_function_integral_estimate.P.exists_exponential_counting_parameters bQ log_product_ratio_le_matrix_bound (by linarith only [has_maximal_galois_displacement]))⟩
end ArithmeticAlgebra.PolynomialMatrixSubspaces
