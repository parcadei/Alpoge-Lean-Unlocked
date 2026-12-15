import P.AnalyticParametrization_M51321
import P.IntegralFieldRealization_M17284

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition exists_monic_division_degree_bound)
open MatrixReduction (ProjectiveBoxChart WeightedIrreducibilityBounds EquivariantDomainMap)

variable {D : IsHypersurfacePresentation} {p : ℕ} [Fact p.Prime]
def rational_transform_condition {n : ℕ} (L : IntegralLieBracket n) {F : Type} [Field F] [CharZero F] (g : transform_compatible n F) : Prop :=
  g.map (algebraMap F (AlgebraicClosure F)) ∈ Submonoid.closure
    {u | ∃ x, IsNilpotent (ad L (AlgebraicClosure F) x) ∧ u = IsNilpotent.exp (ad L (AlgebraicClosure F) x)}
def differential_integrality_property : Prop := uniform_matrix_algebra_condition fun {D _ p _} e c => (∀ g ∈ e.eventual_transform_set, ∀ q, rational_transform_condition D.L (g.map (· q))) ∧
  ∀ g ∈ fib_100 D p, Lie.ProductFieldAutomorphism D.L g ∧ g ^ c ∈ e.eventual_transform_set
def intermediate_field_property_1 : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 x, root_coordinate_condition_2 D 𝔱 x → (∀ δ, root_datum_compatible D 𝔱 δ → (∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) →
  ∀ (F : Type) [Field F] [CharZero F] (g : transform_compatible D.n F), rational_transform_condition D.L g → g * δ.map Rat.cast = δ.map Rat.cast * g →
    ∀ a ∈ 𝔱, (g *ᵥ fun i => (a i : F)) = fun i => (a i : F)) ∧
  ∃ t, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ 𝔱 ∧ D.n ≤ (minpoly ℚ (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))).natDegree - 1 + Module.finrank ℚ 𝔱
def root_coroot_compatibility_3 (a : transform_compatible D.n (EventuallyRingHom p)) (𝔱 : RootCorootAxioms D.n) (g : transform_compatible D.n (EventuallyRingHom p)) : Prop := ∀ x ∈ 𝔱, (a * g) *ᵥ a⁻¹ *ᵥ isa_101 p x = isa_101 p x
def FiniteComparisonData {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) (γ : transform_compatible D.n (EventuallyRingHom p)) (θ : transform_compatible D.n ℚ) (a : transform_compatible D.n (EventuallyRingHom p)) (𝔱 : RootCorootAxioms D.n) : Prop :=
  a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ (∃ x, root_coordinate_condition_2 D 𝔱 x) ∧ ∀ g ∈ e.eventual_transform_set, (g * γ = γ * g ∧ g * skew_adjoint_of_hermitian_contraction p θ = skew_adjoint_of_hermitian_contraction p θ * g ↔ root_coroot_compatibility_3 a 𝔱 g) ∧
    ∀ g' ∈ e.eventual_transform_set, root_coroot_compatibility_3 a 𝔱 g → root_coroot_compatibility_3 a 𝔱 g' → g * g' = g' * g
def root_span_mod (p : ℕ) (U : RootCorootAxioms D.n) : Submodule (EventuallyRingHom p) (complex_coordinate_condition D.n (EventuallyRingHom p)) := Submodule.span (EventuallyRingHom p) (isa_101 p '' (U : Set (complex_coordinate_condition D.n ℚ)))
def iterated_bound_of_le : Prop := uniform_matrix_algebra_condition fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → GeneralPosition_1 D U t y →
  C.GaloisLevelCompatibility e.v.σ y y u → TwoPointTestFunction u γ → ConjugatePeriodLattice r₀ (u r₀) 1 → EquivariantDomainMap r₀ u t → EvenAutomorphicFunctionConditions D t θ N → a ∈ exists_subgroup_matrix_decomposition D p 3 → root_coordinate_condition_2 D 𝔱 x → root_coroot_compatibility_3 a 𝔱 γ → 0 < f →
  root_datum_compatible D 𝔱 δ → skew_adjoint_of_hermitian_contraction p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : transform_compatible D.n ℚ), 0 < m ∧ root_datum_compatible D 𝔱 θ' ∧ skew_adjoint_of_hermitian_contraction p θ' * a = a * skew_adjoint_of_hermitian_contraction p θ ^ m) →
  FiniteComparisonData e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ isa_101 p z ∈ root_span_mod p U) ∧ ∀ g ∈ e.eventual_transform_set, root_coroot_compatibility_3 a 𝔱 g → g *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∧
    ∀ z ∈ U, g *ᵥ isa_101 p z ∈ root_span_mod p U
def exists_rank_bound_by_minpoly_degree : Prop := number_field_extension_condition_17 → uniform_matrix_algebra_condition fun {D _ p _} e c => ∀ (P : WittCoordinateLift e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), AnalyticParametrization P b γ → Nat.Coprime N p →
  integral_matrix_polynomial_bound.WeightedPullbackData D D N θ → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ P.y = P.y → skew_adjoint_of_hermitian_contraction p θ * γ = γ * skew_adjoint_of_hermitian_contraction p θ → FiniteComparisonData e γ θ a 𝔱 → root_datum_compatible D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → polynomial_ideal_point_set_condition (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, subset_polynomial P γ η j' ∧ root_coroot_compatibility_3 a 𝔱 η ∧ matrix_level_condition N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ auxiliary_prime_matrix_condition D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def local_fiber_equivalence_mod_three : Prop := uniform_matrix_algebra_condition fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, ∀ (E : OrthogonalTripotentDecomposition e) (δ : transform_compatible D.n ℚ) x (N : ℕ),
  e.Gal_100 Λ ϱ → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ →
  x ∈ D.X → integral_matrix_polynomial_bound.WeightedPullbackData D D N δ → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ x = x → ∃ h_loc_11591, ∃ B : ℕ, e.Gal_100 Λ h_loc_11591 ∧ (∀ g, e.root_datum_compatible ϱ g → e.root_datum_compatible h_loc_11591 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (h_loc_11591 i i') ≤ p ^ B
def eventually_subset_of_iterate_locus_closure : Prop := uniform_matrix_algebra_condition fun {D _ p _} e c => ∀ (P : WittCoordinateLift e) b γ (S : Submonoid (transform_compatible D.n (EventuallyRingHom p))) (N : ℕ), AnalyticParametrization P b γ →
  (∀ η ∈ S, η ∈ e.eventual_transform_set ∧ CompatibleValuationFamily P (P.exists_congruent_factor η) ∧ η * γ = γ * η ∧ matrix_level_condition N η) → (S : Set (transform_compatible D.n (EventuallyRingHom p))).encard ≤ p ^ c
def prime_polynomial_condition : Prop := uniform_matrix_algebra_condition fun {D C p _} e c => ∀ (P : WittCoordinateLift e) b γ u t θ N (w : ℕ → matrix_transformation_group D.n) w' 𝔱 U x, AnalyticParametrization P b γ →
  C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → Nat.Coprime N p → EvenAutomorphicFunctionConditions D t θ N → ad D.L ℝ P.y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 →
  TwoPointTestFunction (fun M => (w M).1) w' → FiniteComparisonData e γ θ w'⁻¹ 𝔱 → x ∈ D.analytic_sequence_of_auxiliary_hypotheses U P.y → (∀ z ∈ 𝔱, w' *ᵥ isa_101 p z ∈ root_span_mod p U) →
  (∀ M, Ari_100 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) → multivariate_polynomial_analytic_hypothesis.Sub p ((N * p) ^ c) U t P.y x u w 𝔱
def local_comparison_at_prime_power : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → uniform_matrix_algebra_condition fun {_ C p _} e c => ∀ (P : WittCoordinateLift e) b γ u E f x w 𝔱 δ₀ δ, AnalyticParametrization P b γ →
  C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → ProjectiveBoxChart C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → multivariate_polynomial_analytic_hypothesis.matrix_sequence_congruence p (p ^ c) u w δ
def intermediate_field_polynomial_condition_5 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ 𝔱 x δ₀ δ (N N' : ℕ), root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 δ₀ → root_datum_compatible D 𝔱 δ → polynomial_ideal_point_set_condition N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, polynomial_ideal_point_set_condition (d * N') δ)

def theta_presentation_condition_1 (S : DerivationEmbeddingInvariance) : Prop := number_field_extension_condition_17 → ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, IntegralValuations_3.val_166 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → ConjugatePeriodLattice r₀ (γ r₀) 1 → EquivariantDomainMap r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        multivariate_polynomial_analytic_hypothesis.Sub p E U t y x γ w 𝔱
def Core (S : DerivationEmbeddingInvariance) : Prop := theta_relation_condition S ∧ even_theta_relations_condition_1 S ∧ continuous_differential_condition ∧ valued_extension_condition_3 ∧ even_theta_relations_condition_5 ∧ valuation_reduction_principle ∧ differential_integrality_property ∧ absolute_value_hypothesis ∧ theta_valuation_condition ∧ intermediate_extension_bound_1 ∧ matrix_index_list_1 ∧ rational_box_arithmetic_condition ∧ projective_image_with_scalar_integrality ∧ valuative_field_condition_2 ∧ bounded_witness_of_ad_mul_vec_eq_zero ∧
  intermediate_field_property_1 ∧ intermediate_field_polynomial_condition_5 ∧ even_theta_compatibility ∧ box_prime_integrality_condition ∧ polynomial_family_property_1
def number_field_extension_condition_39 : Prop := ∀ S, Core S → height_lower_bound_under_transport → local_comparison_at_prime_power → IntegralValuations_3.theta_presentation_condition S
def matrix_submodule_compatibility_1 : Prop := ∀ S, Core S → even_theta_number_field_witnesses S → has_bounded_valuation_representation S → compatible_galois_orbit_of_witt_lift → iterated_bound_of_le → exists_rank_bound_by_minpoly_degree → local_fiber_equivalence_mod_three → prime_polynomial_condition → theta_presentation_condition_1 S

end finite_scale_index.RankedValueSpace
