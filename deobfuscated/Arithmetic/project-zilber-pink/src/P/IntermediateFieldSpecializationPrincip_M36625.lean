import P.IntegralFieldRealization_M06259

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
open PolynomialMethods (ContainsSpecialLinear_1 is_dependent_over_set bounded_automorphy_condition HeightGrowthBounds)
open SiegelGeometry (HomogeneousEliminationData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def matrix_ring_condition : Prop := ∀ (D D' : IsHypersurfacePresentation) R, HeightGrowthBounds D R → HeightGrowthBounds D' R → ∃ (E : IsHypersurfacePresentation) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), fib_100.analytic_polynomial_principle e ∧ HeightGrowthBounds E (F R)
def field_automorphism_action_lift : Prop := power_series_evaluation_condition S 8 fun _ _ a _ R => ∀ σ : ℂ ≃+* ℂ, (∀ z, is_dependent_over_set (F R) z → σ z = z) → ∀ x x', SiegelGeometry.F.FilteredMatrixExpansion (a.B.X a.r) (a.θ S) σ x x' →
  ∃ u, (S.C a.B.E).GaloisLevelCompatibility σ (a.B.image_kernel_factorizations x) (a.B.image_kernel_factorizations x') u
def matrix_ring_generation_condition : Prop := ∀ g r R, ContainsSpecialLinear_1 R → g + r ≤ R → ∀ (𝔮 𝔫 h_arg_4013 : SiegelGeometry.Lie (g + r)) (𝔲 admissible_subobject : is_admissible_matrix.Sub r) T T', is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 → is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting admissible_subobject →
  is_admissible_matrix.LieSubalgebraReduction 𝔮 𝔫 h_arg_4013 admissible_subobject → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ 𝔫 → is_admissible_matrix.SmallRangeSequence 𝔮 T → is_admissible_matrix.lie_subspace_compatible 𝔫 T → T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T → is_admissible_matrix.SmallRangeSequence h_arg_4013 T' → is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.witt_lie_lift 𝔲 T) T →
  is_admissible_matrix.PolynomialExpressionBound 𝔫 R → is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_period_condition admissible_subobject R T' →
    ∃ 𝔪, is_admissible_matrix.lie_subspace_compatible 𝔪 T ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ 𝔪 ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.witt_lie_lift 𝔲 T) T ∧ is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔫 T < is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔪 T ∧ is_admissible_matrix.PolynomialExpressionBound 𝔪 (F R)
def subalgebra_compatibility_join_bound : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → ∀ (U V : RootCorootAxioms D.n) y, D.lie_subspace_compatible U y → D.lie_subspace_compatible V y → D.lie_subspace_compatible (U ⊔ V) y →
  (∃ n ≤ R, D.subalgebra_compatibility U n) → (∃ n ≤ R, D.subalgebra_compatibility V n) → ∃ n ≤ F R, D.subalgebra_compatibility (U ⊔ V) n
structure Sc {g r : ℕ} {B : PeriodDomainRepresentation g} {E' E₂ : IsHypersurfacePresentation} {e' : Fin B.LieDirectSumDecomposition.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : fib_100.analytic_polynomial_principle e') (e₂ : Fin B.E.n ⊕ Fin E'.n ≃ Fin E₂.n)
    (l : B.L r) (𝔮 h_arg_4013 : SiegelGeometry.Lie (g + r)) (admissible_subobject : is_admissible_matrix.Sub r) (t : complex_coordinate_condition B.E.n ℤ) (b : ℕ) : Prop where
  sl : is_admissible_matrix.LieSubalgebraReduction 𝔮 l.1 h_arg_4013 admissible_subobject
  block_perturbation_estimate : ∀ y, B.E.lie_subspace_compatible l.2 y → ∃ y' ∈ B.E.analytic_sequence_of_auxiliary_hypotheses l.2 y, fib_100.ComplexVectorPairData B.E l.2 t y'
  sz : PolynomialExpressionBound l b
  two : ∃ 𝔥 G, is_admissible_matrix.PolynomialExpressionBound 𝔥 b ∧ (∃ n ≤ b, E₂.subalgebra_compatibility G n) ∧ (∀ Y, is_admissible_matrix.SmallRangeSequence 𝔥 Y ↔ ∃ T T', Y = is_admissible_matrix.polynomial_sum_bound T T' ∧ is_admissible_matrix.SmallRangeSequence 𝔮 T ∧ is_admissible_matrix.SmallRangeSequence h_arg_4013 T' ∧ T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 T) ∧
    ∀ z z', LieFactorIsomorphism B (B.up h) e₂ 𝔥 G z z' ↔ is_admissible_matrix.SmallRangeSequence 𝔮 z.1 ∧ EvenHeightInequalities l h_arg_4013 t z z'
def matrix_ring_closure_condition : Prop := power_series_evaluation_condition S 6 fun g M a _ R => ∀ (E' E₂ : IsHypersurfacePresentation) e' (h : fib_100.analytic_polynomial_principle (E := E') e') e₂, fib_100.analytic_polynomial_principle (E := E₂) e₂ → HeightGrowthBounds E' R → HeightGrowthBounds E₂ R →
  ∀ (l : a.B.L a.r) x, lie_subspace_compatible l x → is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ l.1 → PolynomialExpressionBound l R → ∃ 𝔟 𝔮 h_arg_4013 admissible_subobject, ∃ (analytic_matrix_bounds : is_admissible_matrix.dist_le_of_observable_family_close g a.r M admissible_subobject), ∃ t, is_admissible_matrix.SmallRangeSequence 𝔮 x.1 ∧ is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ 𝔟 ∧
    is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 x.1 = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ differentiable_function_integral_estimate.EncodingSizeBounds analytic_matrix_bounds (F R) ∧ Sc h e₂ (𝔟, l.2) 𝔮 h_arg_4013 admissible_subobject t (F R)
def intermediate_field_specialization_principle : Prop := power_series_evaluation_condition S 9 fun g M a f R => ∀ h_arg_533 (h_arg_11444 : is_admissible_matrix.dist_le_of_observable_family_close g a.r M h_arg_533) (B' : PeriodDomainRepresentation g) (E₂ : IsHypersurfacePresentation) e₂ 𝔥 (G : RootCorootAxioms E₂.n), rep_top_eq_smul ⟨a.r, h_arg_533, h_arg_11444, B'⟩ R →
  fib_100.analytic_polynomial_principle (E := E₂) e₂ → HeightGrowthBounds E₂ R → is_admissible_matrix.PolynomialExpressionBound 𝔥 R → (∃ n ≤ R, E₂.subalgebra_compatibility G n) → (∀ X, is_admissible_matrix.SmallRangeSequence 𝔥 X → ∃ T T', X = is_admissible_matrix.polynomial_sum_bound T T') →
  bounded_automorphy_condition (F R) fun w : (f.map_aeval_eq_zero_of_ker_le.κ → ℂ) × (Fin h_arg_11444.n × Fin ((S.C B'.D).r M) → ℂ) => ∃ z z', LieFactorIsomorphism a.B B' e₂ 𝔥 G z z' ∧
    HomogeneousEliminationData (a.θ S z) w.1 ∧ HomogeneousEliminationData (FiniteRelationWitnesses.θ S ⟨a.r, h_arg_533, h_arg_11444, B'⟩ z') w.2
def matrix_ring_condition_3 : Prop := point_direction_relation (fun F S => matrix_ring_condition F ∧ period_growth_number_field_polynomial_condition F S) intermediate_field_specialization_principle
def matrix_ring_condition_5 : Prop := PolynomialMethods.K.algebraic_dependence_condition_2 → point_direction_relation (fun F S => matrix_ring_condition F ∧ field_automorphism_action_lift F S ∧ matrix_ring_generation_condition F ∧ subalgebra_compatibility_join_bound F ∧ matrix_ring_closure_condition F S ∧ intermediate_field_specialization_principle F S ∧ valuation_frame_condition_3 F S ∧ number_field_height_condition_12 F S) number_field_polynomial_bound_condition_1
end ArithmeticAlgebra
