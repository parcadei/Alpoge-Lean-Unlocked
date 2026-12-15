import P.CutOutInWeight_M26472
import P.DifferentialValuationCut_M32708
import P.ExistsBoundedRationalWitness_M26497
import P.BlockDiagonalAdjoint_M76958
import P.SquareCornerBounds_M28939

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators FixedFieldGeneratorBounds mem_succ_of_bounded_iteration derivation_finset_prod is_dependent_over_set dependent_automorphy_entries bounded_automorphy_condition HeightGrowthBounds IteratedIdealBounds UnitRatioConditions ReductionCompatible)
open differentiable_function_integral_estimate (ConjugateIntegralOrder FiniteMatrixPresentation EquivariantFiltrationFamily theta_family_bound rational_place_family domain_pair_card_and_coefficient_bounds)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family theta_locus_at FilteredMatrixExpansion)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition)

section
variable (S : IndexedLocus)
def PeriodGrowthBounds (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ is_dependent_over_set b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ bounded_automorphy_condition b fun x : S.κ → ℂ => ∃ p ∈ S.X, HomogeneousEliminationData (S.θ p) x
def GradedDomain {S S' : IndexedLocus} (R : S.Bou_100 S') (b : ℕ) : Prop :=
  bounded_automorphy_condition b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ HomogeneousEliminationData (S.θ p) z.1 ∧ HomogeneousEliminationData (S'.θ p') z.2
def derivation_bound_principle (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), FiniteMatrixPresentation R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ EquivariantFiltrationFamily S.X S.θ 𝒢 a, ConjugateIntegralOrder a d H → ConjugateIntegralOrder (Sum.elim a (definable_coordinate_bounds (S.θ p))) d t → ¬ theta_locus_at S.X S.θ S.sp (EquivariantFiltrationFamily S.X S.θ 𝒢 a) p → Q μ a d H p
def polynomial_height_condition_6 (R c : ℕ) : Prop := derivation_bound_principle S R fun _ a d H p => ConjugateIntegralOrder (Sum.elim a (definable_coordinate_bounds (S.θ p))) d ((d + H + 2) ^ c)
def radius_degree_condition (R c : ℕ) : Prop := derivation_bound_principle S R fun _ a d H p => ConjugateIntegralOrder (Sum.elim a (definable_coordinate_bounds (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ FilteredMatrixExpansion S.X S.θ σ p p' ∧ S.Id c p'
def coefficient_growth_of_conjugate_order (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), ConjugateIntegralOrder (definable_coordinate_bounds (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.BoundedCoefficientFamily (S.sp p) N
def theta_locus_cardinality_criterion (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → is_relative_polynomial_zero_locus S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.BoundedCoefficientFamily (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, HomogeneousEliminationData (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, theta_locus_at S.X S.θ S.sp V p
def height_bound_condition_3 (c : ℕ) : Prop := S.BoundedCoefficientFamily S.X c ∧ ∀ N, {Z | S.is_subalgebra_orbit_image Z ∧ S.BoundedCoefficientFamily Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.is_subalgebra_orbit_image Z → S.BoundedCoefficientFamily Z N → theta_family_bound S.θ (S.mollify_support_and_fderiv Z) ((N + 2) ^ c) Z
def uniform_polynomial_height_condition_2 (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → IndexedLocus) (CanonicalAnticommutationRelations : ∀ j, S.Bou_100 (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ PeriodGrowthBounds (S' j) (z j) ∧ GradedDomain (CanonicalAnticommutationRelations j) (z j) ∧ (∀ R' ≥ z j, radius_degree_condition (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (CanonicalAnticommutationRelations j).R p p' ∧ (S' j).sd p' + (CanonicalAnticommutationRelations j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, is_dependent_over_set (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → FilteredMatrixExpansion S.X S.θ σ p p₁ → FilteredMatrixExpansion (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def ThetaDivisionTower : Prop := ∀ F S R, GradedFractionGenerators F → ContainsSpecialLinear_1 R → PeriodGrowthBounds S R → uniform_polynomial_height_condition_2 S F R → polynomial_height_condition_6 S R (derivation_finset_prod (mem_succ_of_bounded_iteration F) R)
def uniform_polynomial_growth_condition : Prop := ∀ F S R c, GradedFractionGenerators F → ContainsSpecialLinear_1 R → R ≤ c → PeriodGrowthBounds S R → polynomial_height_condition_6 S R c → coefficient_growth_of_conjugate_order S c → (∀ R' ≥ R, theta_locus_cardinality_criterion S R' (F R')) →
  rational_place_family S.X S.θ S.sp S.BoundedCoefficientFamily R (mem_succ_of_bounded_iteration F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (is_subalgebra_orbit_image : Set P → Prop)
def coordinate_lift_condition (ω : ℕ) (V : Set P) : Prop := {W | SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}.Finite ∧ {W | SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}.ncard ≤ ω ∧
  ∀ W, SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W → theta_family_bound θ (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) W) ω W
def polynomial_vanishing_on_lower_defect_sets (f : ℕ → ℕ) : Prop := ∀ d V, SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) V → theta_family_bound θ (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  CommonFormallyEtaleHypersurfaceChart Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) W → W ⊆ V →
    SiegelGeometry.F.local_derivation_defect X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image W < SiegelGeometry.F.local_derivation_defect X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V → ∀ p ∈ W, eval (θ p) Θ = 0
def number_field_degree_bounds (c : ℕ → ℕ) : Prop := ∀ δ V, is_relative_polynomial_zero_locus X θ Set.univ δ V → coordinate_lift_condition X θ is_subalgebra_orbit_image (c δ) V
structure TupleClosureAxioms (period_function_space_2 : Set P → Prop) (j s : ℕ) (h_arg_2979 : Set (Fin j → P) → Prop) (h_exists_141 : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, h_arg_2979 Z → SiegelGeometry.F.matrix_domain_condition (Set.univ.pi fun _ => X) (exists_valuation_comparison_family fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  lie_102 : {Z | h_arg_2979 Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | h_arg_2979 Z ∧ p ∈ Z} (h_exists_141 p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), period_function_space_2 Y → (∀ i, is_subalgebra_orbit_image (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | is_subalgebra_orbit_image T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ HomogeneousEliminationData (θ (p i)) (θ (p' i))) ∧ (SiegelGeometry.F.dim (Set.univ.pi fun _ => X)
      (exists_valuation_comparison_family fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (h_exists_141 p') : ℤ) ≤ s + ∑ i, ((SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) (Z i) : ℤ) +
        SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) Y - SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) T)
  low : ∀ V Y (p : Fin j → P), SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) V → IsLeast {Y | period_function_space_2 Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ h_exists_141 p → j * SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) Y ≤ SiegelGeometry.F.dim (Set.univ.pi fun _ => X)
      (exists_valuation_comparison_family fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (h_exists_141 p)
end
def arithmetic_family_polynomial_lifting : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 is_subalgebra_orbit_image b f, SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯 → SiegelGeometry.F.zilber_pink_height_bound_2 X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image → ContainsSpecialLinear_1 b →
  Fintype.card κ ≤ b → theta_family_bound θ (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → polynomial_vanishing_on_lower_defect_sets X θ is_subalgebra_orbit_image f →
    number_field_degree_bounds X θ is_subalgebra_orbit_image fun δ => f^[3 * b + 9] (δ + b)
def arithmetic_family_specialization_condition : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 is_subalgebra_orbit_image period_function_space_2 b (c : ℕ → ℕ), SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯 → SiegelGeometry.F.zilber_pink_height_bound_2 X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image →
  SiegelGeometry.F.zilber_pink_height_bound_2 X (exists_valuation_comparison_family θ) period_function_space_2 → (∀ Z, is_subalgebra_orbit_image Z → period_function_space_2 Z) → ContainsSpecialLinear_1 b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ h_arg_2979 h_exists_141, TupleClosureAxioms X θ is_subalgebra_orbit_image period_function_space_2 j b h_arg_2979 h_exists_141 ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), FiniteMatrixPresentation R 𝒢 → coordinate_lift_condition (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) h_arg_2979 (c R)
      (EquivariantFiltrationFamily (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → polynomial_vanishing_on_lower_defect_sets X θ is_subalgebra_orbit_image fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def valuative_approximation {g : ℕ} (B : PeriodDomainRepresentation g) (R : ℕ) : Prop := HeightGrowthBounds B.D R ∧ HeightGrowthBounds B.LieDirectSumDecomposition R ∧ HeightGrowthBounds B.E R ∧ ∀ i, IteratedIdealBounds R (B.ρ (Pi.single i 1))
def rep_top_eq_smul {g M : ℕ} (a : FiniteRelationWitnesses g M) (R : ℕ) : Prop := differentiable_function_integral_estimate.EncodingSizeBounds a.𝒟 R ∧ valuative_approximation a.B R
def power_series_evaluation_condition (k : ℕ) (Q : ∀ g M (a : FiniteRelationWitnesses g M), IsQuasiperiodicLift S a → ℕ → Prop) : Prop := ∀ g M, differentiable_function_integral_estimate.Ari_100 k g M → ∀ a f R, rep_top_eq_smul a R → Q g M a f R
def valuation_frame_condition_3 : Prop := ∀ g M, differentiable_function_integral_estimate.Ari_100 9 g M → ∀ a : FiniteRelationWitnesses g M, ∃ f : IsQuasiperiodicLift S a, ∀ R, rep_top_eq_smul a R → PeriodGrowthBounds f.map_aeval_eq_zero_of_ker_le (F R)
def period_representation_valuative_approximation : Prop := ∀ g (D : IsHypersurfacePresentation) R, g ≤ R → HeightGrowthBounds D R → ∃ B : PeriodDomainRepresentation g, B.D = D ∧ valuative_approximation B (F R)
def intermediate_field_condition_18 : Prop := power_series_evaluation_condition S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, CommonFormallyEtaleHypersurfaceChart Set.univ R (f k)) →
  (∀ p ∈ T, differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ ReductionCompatible a.B.D R p.2 ∧ SmallRangeSequence (l p) p ∧ PolynomialExpressionBound (l p) N ∧ ∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, PowerSeriesIntegralModel β' ∧ β' 0 = p ∧ p ∈ analytic_sequence_of_auxiliary_hypotheses (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, lie_subspace_compatible k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ analytic_sequence_of_auxiliary_hypotheses k p) → SiegelGeometry.complex_family_growth (1 + dyadic_quadratic_valuation_bound (k ⊓ l p') p) fun t => smooth_transition_chain_rule (β' t)
def number_field_degree_condition : Prop := power_series_evaluation_condition S 7 fun _ _ a f R => theta_locus_cardinality_criterion f.map_aeval_eq_zero_of_ker_le R (F R) ∧ ∀ e V, 0 < e → e ≤ R → is_relative_polynomial_zero_locus f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.map_aeval_eq_zero_of_ker_le.sd p = k ∧ is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation a.𝔲 N s.1 p.1 ∧ ScaleDominates a.B.E N (a.B.image_kernel_factorizations p) (a.B.image_kernel_factorizations s)) →
    (∀ p ∈ T, ∀ q ∈ T, HomogeneousEliminationData (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, theta_locus_at f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ f.map_aeval_eq_zero_of_ker_le.sp V p
def intermediate_field_condition_11 : Prop := power_series_evaluation_condition S 7 fun _ _ _ f R => height_bound_condition_3 f.map_aeval_eq_zero_of_ker_le (F R)
def period_growth_number_field_polynomial_condition : Prop := power_series_evaluation_condition S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, SmallRangeSequence l x → PolynomialExpressionBound l R →
  bounded_automorphy_condition (F R) fun z : is_admissible_matrix.is_admissible_complex_matrix g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x), HomogeneousEliminationData (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C a.B.D).θ M) p) z
def multivariate_polynomial_valuation_condition : Prop := power_series_evaluation_condition S 8 fun _ _ a f R => bounded_automorphy_condition (F R) fun z : (f.map_aeval_eq_zero_of_ker_le.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, HomogeneousEliminationData (a.θ S p) z.1 ∧
  HomogeneousEliminationData ((S.C a.B.E).θ 3 (a.B.image_kernel_factorizations p)) z.2
def square_corner_number_field_condition : Prop := ∀ D R, HeightGrowthBounds D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : Equ_100) [NumberField k] ξ, equivariant_coordinate_condition_1 (S.C D) y k ξ → (S.C D).GeneratedFunctionAlgebra k y' →
  H.projective_point_field_condition D y (A ^ F R) ∨ DifferentialHeightData k (fun O => H.CoprimeTripleSequence (S.C D) y O ∨
    (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y')) O ∧ y' ∉ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y})) (ht ξ / A + A ^ F R)
def number_field_matrix_condition_6 : Prop := ∀ D R, HeightGrowthBounds D R → ∀ y (k : Equ_100) [NumberField k] ξ (t : ℝ), equivariant_coordinate_condition_1 (S.C D) y k ξ →
  DifferentialHeightData k (H.CoprimeTripleSequence (S.C D) y) t → ht ξ ≤ F R * (field_height_constant k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def scale_dominates_or_differential_height_bound : Prop := ∀ D R, HeightGrowthBounds D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : Equ_100) [NumberField k₀] [NumberField k],
  (S.C D).GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → (S.C D).GeneratedFunctionAlgebra k y' → ScaleDominates D (A ^ F R) y y' ∨
    DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y'))) (field_height_constant k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def weighted_degree_of_theta_and_valuation_data : Prop := ∀ F S, FixedFieldGeneratorBounds F → PolynomialMethods.ExplicitInequalities_1 F S → square_corner_number_field_condition F S → number_field_matrix_condition_6 F S → PolynomialMethods.weighted_degree_sequence_condition (mem_succ_of_bounded_iteration F) S
def number_field_height_condition_12 : Prop := power_series_evaluation_condition S 8 fun _ _ _ f R => radius_degree_condition f.map_aeval_eq_zero_of_ker_le R (F R)
def arithmetic_analytic_bound_of_theta_frame : Prop := power_series_evaluation_condition S 8 fun _ _ _ f R => coefficient_growth_of_conjugate_order f.map_aeval_eq_zero_of_ker_le (F R)
def number_field_polynomial_bound_condition_1 : Prop := power_series_evaluation_condition S 9 fun _ _ _ f R => uniform_polynomial_height_condition_2 f.map_aeval_eq_zero_of_ker_le F (F R)
def square_corner_polynomial_hypothesis_1 : Prop := power_series_evaluation_condition S 9 fun _ _ _ f R => domain_pair_card_and_coefficient_bounds f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ f.map_aeval_eq_zero_of_ker_le.is_subalgebra_orbit_image f.map_aeval_eq_zero_of_ker_le.BoundedCoefficientFamily R (F R)
def shifted_degree_bounds_of_bot : Prop := power_series_evaluation_condition S 9 fun _ _ a f R => a.𝔲 = ⊥ → number_field_degree_bounds f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ f.map_aeval_eq_zero_of_ker_le.is_subalgebra_orbit_image fun δ => F (δ + R)
def number_field_polynomial_condition_227 : Prop := period_coordinate_condition_1 S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ number_field_degree_bounds (B.X r) θ (is_subalgebra_orbit_image M 𝔲) c

section
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
def matrix_transform_bound (R : ℕ) : Prop := projective_point_field_condition D R ∧ g + r ≤ R ∧ valuative_approximation B R ∧ IteratedIdealBounds R e.α ∧ (∀ i, IteratedIdealBounds R (e.ρ (Pi.single i 1))) ∧ is_admissible_matrix.finite_index_span_condition 𝔲 R
def ConstantFamily_1 {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (matrix_transformation_group n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ δ V → is_relative_polynomial_zero_locus (B.X r) θ Set.univ (c δ) (mem_of_iterate_smul_relation M (e.σ '' V))) ∧
  ∀ Z, is_relative_polynomial_zero_locus (B.X r) θ Set.univ δ Z → CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ (c δ) {μ ∈ prime_quotient_substitution_relations D μ₀ | e.σ μ ∈ Z}
end
def prime_matrix_hypothesis : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ R, ContainsSpecialLinear_1 R → projective_point_field_condition D R → ∃ (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r) (e : TaggedMatrixPreservation D μ₀ r B 𝔲), matrix_transform_bound e (F R)
def exists_level_subgroup_with_monomial_index : Prop := affine_embedding_principle fun _ D μ₀ _ _ _ _ e => ∀ R, matrix_transform_bound e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.matrix_subgroup_level_condition M Γ ∧ sta_100 D μ₀ Γ (F (R + M))
def number_field_bound_2 : Prop := affine_embedding_principle fun _ _ _ g _ B _ e => ∀ R M Γ, matrix_transform_bound e R → differentiable_function_integral_estimate.Ari_100 9 g M → M ≤ R → e.matrix_subgroup_level_condition M Γ →
  ConstantFamily_1 e (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def number_field_evaluation_property : Prop := affine_embedding_principle fun _ _ _ _ _ B _ e => SiegelGeometry.ThresholdIndexedPath fun M => 3 ∣ M → ∀ Γ, e.matrix_subgroup_level_condition M Γ → ∃ c, Monotone c ∧
  ConstantFamily_1 e (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) M Γ c
def paired_representation_bounds_empty : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ C, ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ → uniform_genus_bound D.box_parametrization_bot μ₀ Γ C → uniform_genus_bound D μ₀ Γ C
def paired_indices_of_signed_level_realization : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), ContainsSpecialLinear_1 R → projective_point_field_condition D R → sta_100 D μ₀ Λ R → sta_100 D μ₀ Γ R → Monotone C →
  uniform_genus_bound D μ₀ Λ C → uniform_genus_bound D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def polynomial_filtration_condition_2 : Prop := paired_representation_bounds_empty → paired_indices_of_signed_level_realization → ∀ F S, FixedFieldGeneratorBounds F → (∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 21 R) → valuation_frame_condition_3 F S → prime_matrix_hypothesis F → exists_level_subgroup_with_monomial_index F → number_field_bound_2 F S → shifted_degree_bounds_of_bot F S → genus_bound_core_condition
def number_field_polynomial_condition_190 : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ R, ContainsSpecialLinear_1 R → projective_point_field_condition D R →
  (∀ x ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, (∀ v ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 1 ∪ transfer_invariant_valuation_predicate D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r) (e : TaggedMatrixPreservation D μ₀ r B 𝔲), B.D.n = 0 ∧ matrix_transform_bound e (F R)
def number_field_coefficient_condition_2 : Prop := affine_embedding_principle fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, matrix_transform_bound e R → differentiable_function_integral_estimate.Ari_100 9 g M → M ≤ R → e.matrix_subgroup_level_condition M Γ →
  ConstantFamily_1 e (fun x => is_admissible_matrix.co M x.1) M Γ fun δ => F (δ + R)
def number_field_polynomial_condition_175 : Prop := paired_representation_bounds_empty → paired_indices_of_signed_level_realization → ∀ F, GradedFractionGenerators F → (∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 10 R) → number_field_polynomial_condition_190 F → exists_level_subgroup_with_monomial_index F → number_field_coefficient_condition_2 F → zilber_pink_condition
def zilber_pink_height_condition : Prop := paired_representation_bounds_empty → paired_indices_of_signed_level_realization → ∀ S, number_field_evaluation_property S → number_field_polynomial_condition_227 S → zilber_pink_height_condition_2
end ArithmeticAlgebra
