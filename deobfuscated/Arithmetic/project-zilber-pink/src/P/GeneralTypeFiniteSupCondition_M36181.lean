import P.FieldHeightConstantLeSum_M42450
import P.ArithmeticCompatibility_M13139
import P.AdjointInvariantProjector_M89331
import P.RelationWitnessCompatible_M79764
import P.ExistsCombinedThetaData_M85176
import P.LocalSubgroupData_M31581

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.H
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration bounded_automorphy_condition HeightGrowthBounds IteratedIdealBounds ExplicitInequalities_1)
open SiegelGeometry (HomogeneousEliminationData number_field_evaluation_estimate exi_130)
open SiegelGeometry.F (exists_valuation_comparison_family)
def exists_full_rank_ad_intertwiner : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.SmallRangeSequence U y → ∃ (H : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.aev_100 U ∧ y - exists_positive_trace_ratio φ *ᵥ H.y₀ ∈ derivation_residue_set (U ⊓ D.exists_common_valuation_denominator U) ∧
  (fun x => exists_positive_trace_ratio φ *ᵥ x + (y - exists_positive_trace_ratio φ *ᵥ H.y₀)) '' H.X = D.analytic_sequence_of_auxiliary_hypotheses U y
def finite_matrix_index_condition : Prop := fib_100.universal_height_condition fun g D _ π => ∀ M 𝒯 R, SiegelGeometry.Sig_100 g M 𝒯 → 3 ∣ M → ContainsSpecialLinear_1 R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → SiegelGeometry.WittCoordinateLift g), polynomial_differentiation_condition_1.Sig_100 D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ exi_130 g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ fib_100.ThetaLevelConditions D M Λ k fun y (I : Fin m → SiegelGeometry.FiniteRelationWitnesses g M) => H y * ∏ l, number_field_evaluation_estimate M (t y) (I l)
def general_type_finite_sup_condition : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯 → ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Y →
  Maximal (fun W => SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧ W ⊆ Y) Z → (bounded_automorphy_condition R fun z => ∃ p ∈ Y, HomogeneousEliminationData (θ p) z) → bounded_automorphy_condition (A 9 R) fun z => ∃ p ∈ Z, HomogeneousEliminationData (θ p) z
def period_tuple_condition : Prop := ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ r R, differentiable_function_integral_estimate.rep_top_eq_smul g r M R → ∀ (𝔥 : SiegelGeometry.Lie (g + r)) T, is_admissible_matrix.SmallRangeSequence 𝔥 T → is_admissible_matrix.PolynomialExpressionBound 𝔥 R →
  bounded_automorphy_condition (A 30 R) fun z => ∃ T' ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T), HomogeneousEliminationData (is_admissible_matrix.co M T') z
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def multivariate_valuation_condition_1 : Prop := ∀ D R, HeightGrowthBounds D R → ∀ U y, D.SmallRangeSequence U y → (∃ n ≤ R, D.subalgebra_compatibility U n) →
  bounded_automorphy_condition (F R) fun z => ∃ x ∈ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y), HomogeneousEliminationData ((S.C D).θ 3 x) z
def multivariate_valuation_of_matrix_hypotheses : Prop := exists_full_rank_ad_intertwiner → ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → PolynomialMethods.valuation_reduction_principle F → PolynomialMethods.prime_finset_condition_6.integral_polynomial_condition_21 F → PolynomialMethods.multivariate_polynomial_condition_29.admissible_growth F → multivariate_valuation_condition_1 (mem_succ_of_bounded_iteration F) S
def wronskian_bounded_approximation : Prop := fib_100.universal_height_condition fun g D ρ π => ∀ M R, differentiable_function_integral_estimate.Ari_100 8 g M → PolynomialMatrix_4.E 95 M ≤ R → g ≤ R → HeightGrowthBounds D R → (∀ i, IteratedIdealBounds R (ρ (Pi.single i 1))) →
  ∃ G, bounded_automorphy_condition (F R) G ∧ ∀ τ ∈ exi_130 g, ∀ y ∈ D.X, ∀ a b, HomogeneousEliminationData (number_field_evaluation_estimate M τ) a → HomogeneousEliminationData ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {π τ})
def analytic_condition_of_derivative_continuity : Prop := finite_matrix_index_condition → PolynomialMethods.AdjointGeneratingTriple.graded_fraction_valuation_criterion → PolynomialMethods.AdjointGeneratingTriple.automorphy_bound_of_section_uniqueness → PolynomialMethods.PolynomialGrowth.finite_index_condition → PolynomialMethods.PolynomialGrowth.intermediate_matrix_condition → PolynomialMethods.PolynomialGrowth.bounded_degree_field_for_theta_frame → PolynomialMethods.PolynomialGrowth.intermediate_field_matrix_condition_5 →
  ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → PolynomialMethods.AnalyticCoordinates.adjoint_projector_polynomial_family_condition F → PolynomialMethods.AnalyticCoordinates.prime_field_principle F S → wronskian_bounded_approximation (mem_succ_of_bounded_iteration F) S
def finite_matrix_condition_69 : Prop := uniform_hypersurface_condition fun g r B => ∀ R (l : B.L r) x, valuative_approximation B R → g + r ≤ R → SmallRangeSequence l x → PolynomialExpressionBound l R → ∃ U, SmallRangeSequence (l.1, U) x ∧ analytic_sequence_of_auxiliary_hypotheses (l.1, U) x = analytic_sequence_of_auxiliary_hypotheses l x ∧
  (∃ n ≤ F R, B.E.subalgebra_compatibility U n) ∧ ∀ γ, is_admissible_matrix.laurent_series_compatible γ → ∀ η ∈ B.E.norm_kronecker_eq_mul 3, ∀ z ∈ B.X r, z.1 ∈ SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 →
    B.image_kernel_factorizations z ∈ arithmeticAction_1 η '' B.E.analytic_sequence_of_auxiliary_hypotheses U (B.image_kernel_factorizations x) → ∃ k, lie_subspace_compatible k z ∧ dyadic_quadratic_valuation_bound k z ≤ dyadic_quadratic_valuation_bound l x ∧
      analytic_sequence_of_auxiliary_hypotheses k z = {w ∈ B.X r | w.1 ∈ SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ B.image_kernel_factorizations w ∈ arithmeticAction_1 η '' B.E.analytic_sequence_of_auxiliary_hypotheses U (B.image_kernel_factorizations x)}
def finite_matrix_action_condition_1 : Prop := ∀ F, GradedFractionGenerators F → PolynomialMethods.valuation_reduction_principle F → finite_matrix_condition_69 (mem_succ_of_bounded_iteration F)
def matrix_index_compatibility : Prop := general_type_finite_sup_condition → period_tuple_condition → transformation_condition_1 → AlgebraicPolynomials.period_subspace_preimage_closed 8 → AlgebraicPolynomials.arithmetic_height_compatibility 8 → ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → multivariate_valuation_condition_1 F S → wronskian_bounded_approximation F S → finite_matrix_condition_69 F → period_growth_number_field_polynomial_condition (mem_succ_of_bounded_iteration F) S
end ArithmeticAlgebra.H
