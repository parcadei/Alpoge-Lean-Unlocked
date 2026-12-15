import P.FiniteComparisonData_M80093
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalNumberFieldEstimate_M25263
import P.EvenThetaDescentCondition_M59617
import P.PrimeIntegralCondition_M23623
import P.SiegelGeneratorStepCondition_M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition exists_monic_division_degree_bound)
open MatrixReduction (ProjectiveBoxChart WeightedIrreducibilityBounds EquivariantDomainMap)
variable {D : IsHypersurfacePresentation} {p : ℕ} [Fact p.Prime]
def uniform_power_mem_transform_set : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 10)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e c => (∀ g ∈ e.eventual_transform_set, ∀ q, rational_transform_condition D.L (g.map (· q))) ∧
  ∀ g ∈ fib_100 D p, Lie.ProductFieldAutomorphism D.L g ∧ g ^ c ∈ e.eventual_transform_set
def root_span_preservation_mod_prime : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 11)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → GeneralPosition_1 D U t y →
  C.GaloisLevelCompatibility e.v.σ y y u → TwoPointTestFunction u γ → ConjugatePeriodLattice r₀ (u r₀) 1 → EquivariantDomainMap r₀ u t → EvenAutomorphicFunctionConditions D t θ N → a ∈ exists_subgroup_matrix_decomposition D p 3 → root_coordinate_condition_2 D 𝔱 x → root_coroot_compatibility_3 a 𝔱 γ → 0 < f →
  root_datum_compatible D 𝔱 δ → skew_adjoint_of_hermitian_contraction p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : transform_compatible D.n ℚ), 0 < m ∧ root_datum_compatible D 𝔱 θ' ∧ skew_adjoint_of_hermitian_contraction p θ' * a = a * skew_adjoint_of_hermitian_contraction p θ ^ m) →
  FiniteComparisonData e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ isa_101 p z ∈ root_span_mod p U) ∧ ∀ g ∈ e.eventual_transform_set, root_coroot_compatibility_3 a 𝔱 g → g *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∧
    ∀ z ∈ U, g *ᵥ isa_101 p z ∈ root_span_mod p U
def auxiliary_prime_matrix_rank_bound : Prop := number_field_extension_condition_17 → uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e c => ∀ (P : WittCoordinateLift e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), AnalyticParametrization P b γ → Nat.Coprime N p →
  integral_matrix_polynomial_bound.WeightedPullbackData D D N θ → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ P.y = P.y → skew_adjoint_of_hermitian_contraction p θ * γ = γ * skew_adjoint_of_hermitian_contraction p θ → FiniteComparisonData e γ θ a 𝔱 → root_datum_compatible D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → polynomial_ideal_point_set_condition (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, subset_polynomial P γ η j' ∧ root_coroot_compatibility_3 a 𝔱 η ∧ matrix_level_condition N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ auxiliary_prime_matrix_condition D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def bounded_equivariant_orbit_data : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, ∀ (E : OrthogonalTripotentDecomposition e) (δ : transform_compatible D.n ℚ) x (N : ℕ),
  e.Gal_100 Λ ϱ → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ →
  x ∈ D.X → integral_matrix_polynomial_bound.WeightedPullbackData D D N δ → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ x = x → ∃ h_loc_11591, ∃ B : ℕ, e.Gal_100 Λ h_loc_11591 ∧ (∀ g, e.root_datum_compatible ϱ g → e.root_datum_compatible h_loc_11591 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (h_loc_11591 i i') ≤ p ^ B
def number_field_extension_condition_79 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e c => ∀ (P : WittCoordinateLift e) b γ (S : Submonoid (transform_compatible D.n (EventuallyRingHom p))) (N : ℕ), AnalyticParametrization P b γ →
  (∀ η ∈ S, η ∈ e.eventual_transform_set ∧ CompatibleValuationFamily P (P.exists_congruent_factor η) ∧ η * γ = γ * η ∧ matrix_level_condition N η) → (S : Set (transform_compatible D.n (EventuallyRingHom p))).encard ≤ p ^ c
def root_coroot_sequence_criterion : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e c => ∀ (P : WittCoordinateLift e) b γ u t θ N (w : ℕ → matrix_transformation_group D.n) w' 𝔱 U x, AnalyticParametrization P b γ →
  C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → Nat.Coprime N p → EvenAutomorphicFunctionConditions D t θ N → ad D.L ℝ P.y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 →
  TwoPointTestFunction (fun M => (w M).1) w' → FiniteComparisonData e γ θ w'⁻¹ 𝔱 → x ∈ D.analytic_sequence_of_auxiliary_hypotheses U P.y → (∀ z ∈ 𝔱, w' *ᵥ isa_101 p z ∈ root_span_mod p U) →
  (∀ M, Ari_100 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) → PolynomialMethods.ArithmeticPolynomial_4.root_coroot_sequence_condition (PolynomialMethods.ArithmeticPolynomial_4.local_number_field_estimate D.n) p ((N * p) ^ c) U t P.y x u w 𝔱
def finite_extension_condition : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 16)) (Sₜ := (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds c₁)) fun {_ C p _} e c => ∀ (P : WittCoordinateLift e) b γ u E f x w 𝔱 δ₀ δ, AnalyticParametrization P b γ →
  C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → ProjectiveBoxChart C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → PolynomialMethods.ArithmeticPolynomial_4.local_matrix_condition p (p ^ c) δ
def separable_minpoly_and_fixed_space : Prop := ∀ D : IsHypersurfacePresentation, PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds D) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ 𝔱 x δ₀ δ (N N' : ℕ), root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 δ₀ → root_datum_compatible D 𝔱 δ → polynomial_ideal_point_set_condition N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, polynomial_ideal_point_set_condition (d * N') δ)
def even_theta_field_condition_2 (S : DerivationEmbeddingInvariance) : Prop := number_field_extension_condition_17 → ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 37) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 37) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c' : ℕ) => 0 < c ∧
  ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, IntegralValuations_3.val_166 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → ConjugatePeriodLattice r₀ (γ r₀) 1 → EquivariantDomainMap r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        PolynomialMethods.ArithmeticPolynomial_4.root_coroot_sequence_condition (PolynomialMethods.ArithmeticPolynomial_4.local_number_field_estimate D.n) p E U t y x γ w 𝔱
def even_theta_descent (S : DerivationEmbeddingInvariance) : Prop := even_theta_integrality_1 S ∧ even_theta_integrality_condition_1 S ∧ root_datum_power_lift ∧ exists_level_correspondence_lifting ∧ integral_prime_condition ∧ prime_integral_condition ∧ uniform_power_mem_transform_set ∧ exists_witt_lift_parametrization ∧ siegel_generator_step_condition ∧ relation_witness_locus_of_parametrization ∧ exists_commuting_vector_stabilizer ∧ common_witness_for_commuting_fixed_matrices ∧ rational_descent_condition ∧ conjugate_diagonal_and_centralizer_condition ∧ bounded_automorphic_norm_identity ∧
  intermediate_field_property_1 ∧ separable_minpoly_and_fixed_space ∧ theta_field_polynomial_condition ∧ prime_integrality_condition ∧ polynomial_family_property_1
def intermediate_field_descent_2 : Prop := ∀ S, even_theta_descent S → extension_compatibility_condition → finite_extension_condition → IntegralValuations_3.even_theta_descent_condition S
def number_field_extension_condition_131 : Prop := ∀ S, even_theta_descent S → even_theta_field_condition_1 S → even_theta_field_condition S → field_of_definition_condition → root_span_preservation_mod_prime → auxiliary_prime_matrix_rank_bound → bounded_equivariant_orbit_data → root_coroot_sequence_criterion → even_theta_field_condition_2 S
end finite_scale_index.RankedValueSpace
