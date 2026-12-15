import P.WeightedIrreducibilityBounds_M35247
import P.DifferentialIntegrality_M03930

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 TaggedMatrixPreservation compatible_level_coordinates)
open polynomial_differentiation_condition_1 (FilteredRationalSection Sig_100)

def IsSymplecticLatticeComparison {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def BoundedTranscendenceData (D : IsHypersurfacePresentation) {κ : Type} [Fintype κ] (M w : ℕ) (s : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := (∀ i, D.OrthogonalTripotentDecomposition M w (s · i)) ∧
  ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def exists_combined_theta_data {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def graded_fraction_valuation_criterion : Prop := ∀ (D : IsHypersurfacePresentation) M w (κ : Type) [Fintype κ] (s : complex_coordinate_condition D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → BoundedTranscendenceData D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (differential_anticommutes_with_action D + 1)) κ ℂ, compatible_level_coordinates D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → IsSymplecticLatticeComparison D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, HomogeneousEliminationData (s x) p
def polynomial_family_condition_23 : Prop := absolute_value_hypothesis → polynomial_differential_condition_15.field_range_continuous_differential_condition → polynomial_differential_condition_15.unit_valuation_locus_realization → is_adjoint_weight_basis.filtered_section_integrality → graded_fraction_valuation_criterion
def section_norm_le_const_mul_minor_pow : Prop := ∀ (D : IsHypersurfacePresentation) k (κ : Type) [Fintype κ] (u : complex_coordinate_condition D.n ℝ → κ → ℂ), auxiliary_matrix_minor D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def polynomial_transform_condition_2 : Prop := absolute_value_hypothesis → is_adjoint_weight_basis.filtered_section_integrality → section_norm_le_const_mul_minor_pow
def polynomial_method_condition : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, EventuallyRingHom R (s y)) →
  bounded_automorphy_condition (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def automorphy_bound_of_section_uniqueness : Prop := ∀ (D : IsHypersurfacePresentation) Γ k (κ : Type) [Fintype κ] (s : complex_coordinate_condition D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ differential_anticommutes_with_action D * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D ≤ d → (∀ i, FilteredRationalSection D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, FilteredRationalSection D Γ 1 k (f · i)) → LieStructureConstants D f → n ≤ Δ * (k + 1) ^ differential_anticommutes_with_action D) →
  (∃ L : Matrix (Fin (differential_anticommutes_with_action D + 1)) κ ℂ, compatible_level_coordinates D.X fun y => L *ᵥ s y) → (∀ y ∈ S, EventuallyRingHom R (s y)) →
  (∀ j ≤ d, ∀ f, FilteredRationalSection D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → bounded_automorphy_condition (A 1 R) (IsSymplecticLatticeComparison D.X s)
def polynomial_generation_condition_6 : Prop := polynomial_differential_condition_15.unit_valuation_locus_realization → intermediate_valuation_condition_3 → automorphy_bound_of_section_uniqueness
def polynomial_elimination_condition_7 : Prop := ∀ (D : IsHypersurfacePresentation) α N, D.OrderedFamilyIso D α → rational_matrix_bound_2 N α → rational_matrix_bound_2 N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.OrthogonalTripotentDecomposition M k f → (D.OrthogonalTripotentDecomposition (M * q) k fun y => j y ^ k * f (aeval_eq_zero_iff_of_prime_relation α y)) ∧ ∃ g, D.OrthogonalTripotentDecomposition (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (aeval_eq_zero_iff_of_prime_relation α y)
def polynomial_relation_condition_47 : Prop := polynomial_differentiation_condition_1.zilber_pink_height_conjecture → polynomial_differentiation_condition_1.monomial_parameter_count_condition → polynomial_elimination_condition_7
def local_valuation_condition_12 : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.norm_kronecker_eq_mul 3, p.2 = arithmeticAction_1 γ p.1 → γ = 1
def polynomial_degree_condition_59 : Prop := Lie.bounded_convex_lie_chart_laws → local_valuation_condition_12
def polynomial_specialization_condition_56 : Prop := ∀ (D : IsHypersurfacePresentation) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, TaggedMatrixPreservation D M w z Δ →
  TaggedMatrixPreservation D M₁ w₁ z₁ Δ₁ → rational_matrix_point_condition D y α → M ∣ M₁ → BoundedTranscendenceData D M₁ w z' → (∀ x ∈ D.X, HomogeneousEliminationData (z (aeval_eq_zero_iff_of_prime_relation α x)) (z' x)) →
  BoundedTranscendenceData D M₁ (w₁ + (w + w)) (fun x => exists_combined_theta_data (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, HomogeneousEliminationData (z₁ y) p₁ → HomogeneousEliminationData (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    IsSymplecticLatticeComparison D.X (fun x => exists_combined_theta_data (z₁ x) (z x) (z' x)) (exists_combined_theta_data q.1 q.2 q.2) → HomogeneousEliminationData (z₁ y) q.1 ∧ HomogeneousEliminationData (z y) q.2
def multivariate_polynomial_property_11 : Prop := polynomial_differential_condition_15.unit_valuation_locus_realization → polynomial_differentiation_condition_1.prime_power_residue_ring → graded_fraction_valuation_criterion → local_valuation_condition_12 → polynomial_specialization_condition_56
def multivariate_polynomial_condition_91 : Prop := SiegelGeometry.F.zilber_pink_height_bound_13 → polynomial_differentiation_condition_1.prime_power_residue_ring → iterated_ideal_inverse_bounds_condition (A 20)
def polynomial_specialization_condition_16 : Prop := polynomial_differential_condition_15.unit_valuation_locus_realization → polynomial_differentiation_condition_1.prime_power_residue_ring → square_corner_polynomial_hypothesis → valuation_field_condition_29 → graded_fraction_valuation_criterion → automorphy_bound_of_section_uniqueness → polynomial_elimination_condition_7 → polynomial_specialization_condition_56 → iterated_ideal_inverse_bounds_condition (A 20) → ∀ F, GradedFractionGenerators F → prime_power_valuation_comparison F

end PolynomialMethods.AdjointGeneratingTriple
