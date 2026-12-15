import P.ValuationExtensionCondition_M48103
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter
open SiegelGeometry (WittCoordinateLift ThresholdIndexedPath HomogeneousEliminationData complex_family_growth exists_uniform_residue_bound)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition bounded_period_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open PeriodDomainRepresentation
def _root_.AlgebraicPolynomials.period_representation_condition (infinite_place_bounds_1 : ℕ) (Q : ∀ (g r _M : ℕ) (_ : is_admissible_matrix.Sub r) (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  differentiable_function_integral_estimate.matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (exists_generators_with_coordinate_ratios 𝒟.θ θ)
def _root_.AlgebraicPolynomials.period_coordinate_condition_1 (infinite_place_bounds_1 : ℕ) (S : DerivationEmbeddingInvariance) (Q : ∀ (g r _M : ℕ) (_ : is_admissible_matrix.Sub r) (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  differentiable_function_integral_estimate.matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : PeriodDomainRepresentation g, Q g r M 𝔲 B _ (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M))
def _root_.AlgebraicPolynomials.arithmetic_degree_compatibility (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (θ x) (θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates _ 𝔲, ⊥) x)
def _root_.AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun g r M 𝔲 B _ _ θ => ∀ l x, lie_subspace_compatible l x → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 →
  SiegelGeometry.F.matrix_domain_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧
    SiegelGeometry.F.dim (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound l x
def _root_.AlgebraicPolynomials.indexed_infinite_place_condition_1 (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => 3 ∣ M → ∀ r (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, PowerSeriesIntegralModel x → (∀ t ∈ Metric.ball (0 : ℂ) 1, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, lie_subspace_compatible l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) ∧ ∀ a b,
    complex_family_growth a (fun t => Sum.elim (exists_uniform_residue_bound (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    complex_family_growth b (fun t => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ (x t)) → dyadic_quadratic_valuation_bound l (x 0) + 1 ≤ a + b
def _root_.AlgebraicPolynomials.arithmetic_height_bound_at_level (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), SiegelGeometry.F.Closed_1 (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ SiegelGeometry.F.dim (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧ is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation 𝔲 N s.1 p.1 ∧ ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s)) →
    (∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p
def _root_.AlgebraicPolynomials.infinite_place_coefficient_bound (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r M 𝔲 B _ _ θ => SiegelGeometry.F.DistinctProjectiveOrbit (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) (BoundedCoefficientFamily M)
def _root_.AlgebraicPolynomials.even_theta_relations_hold (infinite_place_bounds_1 : ℕ) (S : DerivationEmbeddingInvariance) : Prop := AlgebraicPolynomials.period_coordinate_condition_1 infinite_place_bounds_1 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ SiegelGeometry.F.Spec (B.X r) θ (is_subalgebra_orbit_image M 𝔲) (map_aeval_eq_zero_of_ker_le M 𝔲) (BoundedCoefficientFamily M) ζ
def _root_.AlgebraicPolynomials.theta_degree_condition_1 (infinite_place_bounds_1 : ℕ) (S : DerivationEmbeddingInvariance) : Prop := AlgebraicPolynomials.period_coordinate_condition_1 infinite_place_bounds_1 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  SiegelGeometry.F.Closed_1 (B.X r) (SiegelGeometry.F.complex_point_set θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, SiegelGeometry.F.complex_polynomial_ideal_degree_condition K d (θ p) →
    ¬ SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p → BoundedCoefficientFamily M (map_aeval_eq_zero_of_ker_le M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      SiegelGeometry.F.FilteredMatrixExpansion (B.X r) θ σ p p' ∧ (bounded_period_condition 𝔲 c p'.1 ∨ H.projective_point_field_condition B.D p'.2 c)
end ArithmeticMatrix
end
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter Topology Metric MvPolynomial PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData complex_family_growth exists_uniform_residue_bound)
open SiegelGeometry.F (exists_valuation_comparison_family complex_point_set Alg_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.AlgebraicPolynomials.period_subspace_preimage_closed (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r _ _ B _ _ θ => ∀ W, fib_100.SubspaceDivisorData B.E 3 W → SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) {x ∈ B.X r | B.image_kernel_factorizations x ∈ W}
def _root_.AlgebraicPolynomials.even_theta_bound (infinite_place_bounds_1 : ℕ) (S : DerivationEmbeddingInvariance) : Prop := AlgebraicPolynomials.period_coordinate_condition_1 infinite_place_bounds_1 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', SiegelGeometry.F.FilteredMatrixExpansion (B.X r) θ σ x x') ∧ ∀ x', SiegelGeometry.F.FilteredMatrixExpansion (B.X r) θ σ x x' → ∃ u, (S.C B.E).GaloisLevelCompatibility σ (B.image_kernel_factorizations x) (B.image_kernel_factorizations x') u
def _root_.AlgebraicPolynomials.arithmetic_degree_bound_at_level (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun g r M 𝔲 B _ _ θ => ∀ V (Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲) (x : ℂ → B.P r), SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) V → PowerSeriesIntegralModel x →
  (x 0).1 ∈ Z.Pol_101 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, lie_subspace_compatible l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 (x 0)) (x 0)) fun t => smooth_transition_chain_rule (x t)) →
    SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V (x 0)
def _root_.AlgebraicPolynomials.indexed_regular_condition (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r M 𝔲 B _ _ θ => ∀ V, SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) V → ∀ p ∈ V,
  ¬ SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p → is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_set_point_condition 𝔲 {T | (T, p.2) ∈ V} p.1
def _root_.AlgebraicPolynomials.uniform_representation_condition (infinite_place_bounds_1 : ℕ) (Q : ∀ (g r M : ℕ) (𝔲 : is_admissible_matrix.Sub r) (_ : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ], (complex_coordinate_condition B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  differentiable_function_integral_estimate.matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def _root_.AlgebraicPolynomials.arithmetic_height_compatibility (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.uniform_representation_condition infinite_place_bounds_1 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, SiegelGeometry.F.Closed_1 (B.X r) (complex_point_set (exists_generators_with_coordinate_ratios 𝒟.θ θ) K) W ↔
      SiegelGeometry.F.Closed_1 (B.X r) (complex_point_set (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) K) W ∧ ∀ x ∈ W, analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios 𝒟.θ θ x) ≤ is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) ∧
      is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) ≤ is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ⊆ SiegelGeometry.F.exists_column_choice_for_det_product (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) K x →
        is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) = is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, is_admissible_matrix.laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, SiegelGeometry.F.SubspaceCorrespondence (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = aeval_preserves_congruence γ δ x
def _root_.AlgebraicPolynomials.infinite_place_polynomial_bound_1 (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (𝔩 : SiegelGeometry.Lie (g + r)) T, is_admissible_matrix.lie_subspace_compatible 𝔩 T →
  SiegelGeometry.F.Closed_1 (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (exists_valuation_comparison_family (is_admissible_matrix.co M)) (SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T))
def _root_.AlgebraicPolynomials.infinite_place_height_bound (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.uniform_representation_condition infinite_place_bounds_1 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, lie_subspace_compatible l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) ≤ dyadic_quadratic_valuation_bound l x
def _root_.AlgebraicPolynomials.valuation_condition_of_polynomial_system (infinite_place_bounds_1 : ℕ) : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → analytic_hypothesis_2 → AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1 → analytic_polynomial_condition_11 → AlgebraicPolynomials.infinite_place_height_bound infinite_place_bounds_1 → AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1
def _root_.AlgebraicPolynomials.even_theta_relations_of_bounds (infinite_place_bounds_1 : ℕ) : Prop := unlikely_intersection_height_bound_3 → hypersurface_action_compatibility → uniform_finite_valuation_pair_cover → analytic_regularity_hypothesis_3 → analytic_hypothesis_2 → relation_witness_polynomial_condition → polynomial_analytic_regularity → AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1 → AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1 → AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1 → closure_of_points_with_constrained_ratios → analytic_polynomial_hypothesis_9 → ∀ S, AlgebraicPolynomials.even_theta_bound infinite_place_bounds_1 S → AlgebraicPolynomials.even_theta_relations_hold infinite_place_bounds_1 S
def _root_.AlgebraicPolynomials.theta_uniformity (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => 3 ∣ M → ∀ r 𝔲 h_arg_533 (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (h_arg_11444 : is_admissible_matrix.dist_le_of_observable_family_close g r M h_arg_533) (B B' : PeriodDomainRepresentation g) (E₂ : IsHypersurfacePresentation) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition B'.D.n ℝ → κ' → ℂ) 𝒯 h_arg_14064 (K : Subfield ℂ),
  fib_100.analytic_polynomial_principle (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' h_arg_14064 → Alg_100 ≤ K → (∀ y, B.D.complex_matrix_function_condition y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.complex_matrix_function_condition y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, is_admissible_matrix.SmallRangeSequence 𝔥 Y → ∃ T T', Y = is_admissible_matrix.polynomial_sum_bound T T' ∧
    ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T, ∀ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g h_arg_533) T', is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound Z Z')) →
  SiegelGeometry.F.Closed_1 (B.X r ×ˢ B'.X r) (complex_point_set (fun x (i : _ × _) => exists_generators_with_coordinate_ratios 𝒟.θ θ x.1 i.1 * exists_generators_with_coordinate_ratios h_arg_11444.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ mem_of_iterate_smul_relation M {p.1}, ∃ z' ∈ mem_of_iterate_smul_relation M {p.2}, LieFactorIsomorphism B B' e₂ 𝔥 G z z'}
def _root_.AlgebraicPolynomials.infinite_place_polynomial_bound (infinite_place_bounds_1 : ℕ) : Prop := valued_extension_condition_7 → hypersurface_action_compatibility → uniform_finite_valuation_pair_cover → analytic_regularity_hypothesis_3 → relation_witness_polynomial_condition → AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1 → AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1 → AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1 → filtration_integrability_condition_1 → AlgebraicPolynomials.arithmetic_degree_bound_at_level infinite_place_bounds_1 → analytic_coordinate_hypothesis → AlgebraicPolynomials.arithmetic_height_bound_at_level infinite_place_bounds_1 ∧ AlgebraicPolynomials.infinite_place_coefficient_bound infinite_place_bounds_1
def _root_.AlgebraicPolynomials.uniform_local_cover_condition (infinite_place_bounds_1 : ℕ) (Q : ∀ (S : DerivationEmbeddingInvariance) (g M : ℕ), (∀ a : FiniteRelationWitnesses g M, IsQuasiperiodicLift S a) → FiniteRelationWitnesses g M → Prop) : Prop :=
  ∀ (S : DerivationEmbeddingInvariance) g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => 3 ∣ M → ∀ f a, Q S g M f a
def _root_.AlgebraicPolynomials.lie_relation_dimension_compatibility (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.uniform_local_cover_condition infinite_place_bounds_1 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, lie_subspace_compatible l x₀ → is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ l.1 →
  ∃ 𝔮 h_arg_4013 admissible_subobject analytic_matrix_bounds t, ∃ (E' : IsHypersurfacePresentation), ∃ e', ∃ h : fib_100.analytic_polynomial_principle (E := E') e', is_admissible_matrix.LieSubalgebraReduction 𝔮 l.1 h_arg_4013 admissible_subobject ∧
    (∀ x, lie_subspace_compatible l x → is_admissible_matrix.SmallRangeSequence 𝔮 x.1 ∧ dyadic_quadratic_valuation_bound l x = dyadic_quadratic_valuation_bound l x₀ ∧ ∃ x', EvenHeightInequalities l h_arg_4013 t x x') ∧
    ∃ R : (f a).map_aeval_eq_zero_of_ker_le.Bou_100 (f ⟨a.r, admissible_subobject, analytic_matrix_bounds, a.B.up h⟩).map_aeval_eq_zero_of_ker_le, R.lam + Module.finrank ℚ a.𝔲 = dyadic_quadratic_valuation_bound l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ mem_of_iterate_smul_relation M {p}, ∃ x' ∈ mem_of_iterate_smul_relation (B := a.B.up h) M {p'}, EvenHeightInequalities l h_arg_4013 t x x'
def _root_.AlgebraicPolynomials.infinite_place_bound_condition_2 (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r M 𝔲 B _ _ θ => SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family θ) (period_function_space_2 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
end ArithmeticMatrix
end
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter Topology Metric MvPolynomial PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData complex_family_growth power_series_order_ideal)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym is_matrix_lie_algebra)
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily siegel_uniformization_1 LocalSiegelChart IntegralMatrixAction InvariantPrincipalOpenData conjugate_point_condition period_relation_action)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.AlgebraicPolynomials.arithmetic_coefficient_bound_at_level (infinite_place_bounds_1 : ℕ) : Prop := differentiable_function_integral_estimate.matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : Equ_100) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    is_admissible_matrix.galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (𝒟.θ T) i ∈ k) → is_admissible_matrix.galois_equivariant_correspondence_growth.TorusCoordinateRealization M T k₁ y → is_admissible_matrix.galois_equivariant_correspondence_growth.NormalizedWeightCoordinates M 𝔲 T → is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_set_point_condition 𝔲 V T →
    DifferentialHeightData k (is_admissible_matrix.galois_equivariant_correspondence_growth.Gal_100 M 𝔲 T) t → ht y ≤ C * (field_height_constant k + t + Module.finrank ℚ k + ht a)
end ArithmeticMatrix
end
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter Topology PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.AlgebraicPolynomials.field_tower_derivation_property (infinite_place_bounds_1 : ℕ) (Q : ∀ (n : ℕ) (D : ApproximateRootTranslations n) (_ : complex_coordinate_condition n ℂ) (κ : Type) [Fintype κ], (complex_coordinate_condition n ℂ → κ → ℂ) → Subgroup (matrix_transformation_group n) → Prop) : Prop :=
  AlgebraicPolynomials.period_representation_condition infinite_place_bounds_1 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : TaggedMatrixPreservation D μ₀ r B 𝔲) Γ, μ₀ ∈ homogeneous_system_of_integral_extension D → e.matrix_subgroup_level_condition M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def _root_.AlgebraicPolynomials.infinite_place_condition (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.field_tower_derivation_property infinite_place_bounds_1 fun _ D μ₀ _ _ Θ _ => ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family Θ) W → SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (affine_pullback_mem D μ₀) W
def _root_.AlgebraicPolynomials.archimedean_polynomial_condition (infinite_place_bounds_1 : ℕ) : Prop := AlgebraicPolynomials.field_tower_derivation_property infinite_place_bounds_1 fun _ D μ₀ _ _ Θ Γ => ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) W → SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family Θ) W
end ArithmeticMatrix
end
namespace AlgebraicPolynomials
def infinite_place_bound_1 (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r, is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_pair_condition_2 g r M fun _ _ _ => True
structure ArithmeticCompatibility (infinite_place_bounds_1 : ℕ) : Prop where
  (good : is_admissible_matrix.arithmetic_level_condition infinite_place_bounds_1) (multiadditive_extension : is_admissible_matrix.exists_analytic_bounds_of_symmetric_subspace infinite_place_bounds_1) (pair : is_admissible_matrix.infinite_place_bound_condition_1 infinite_place_bounds_1) (as : is_admissible_matrix.number_field_place_bound infinite_place_bounds_1)
end AlgebraicPolynomials
