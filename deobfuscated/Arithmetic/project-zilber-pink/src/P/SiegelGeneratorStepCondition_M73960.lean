import P.AnalyticParametrization_M51321
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
def exists_witt_lift_parametrization : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ C _ _} e _ => ∀ y u, MatrixReduction.Num_100 C e.v y → C.GaloisLevelCompatibility e.v.σ y y u →
  ∃ E b γ, TwoPointTestFunction u γ ∧ AnalyticParametrization (⟨y, 1, E⟩ : WittCoordinateLift e) b γ
def siegel_generator_step_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e c => ∀ (P : WittCoordinateLift e) b γ, AnalyticParametrization P b γ → complex_line_coefficient P γ ∧
  (∀ η j, RationalBoxApproximation P η j → (∀ η' j', RationalBoxApproximation P η' j' → RationalBoxApproximation P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ subset_polynomial P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.eventual_transform_set, CompatibleValuationFamily P (P.exists_congruent_factor η) → ∃ j, RationalBoxApproximation P η j
def relation_witness_locus_of_mapped_gamma : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ (P : WittCoordinateLift e) b γ, AnalyticParametrization P b γ → ∀ q, rel_101 (γ.map (· q))
def relation_witness_locus_of_parametrization : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 36)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ (P : WittCoordinateLift e) b γ, AnalyticParametrization P b γ → rel_101 b ∧ ∀ η j, subset_polynomial P γ η j → rel_101 j
def bounded_automorphic_norm_identity : Prop := ∀ D : IsHypersurfacePresentation, PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds D) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ y ∈ D.X, ∀ (t : complex_coordinate_condition D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, EvenAutomorphicFunctionConditions D t θ N
def exists_commuting_vector_stabilizer : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : WittCoordinateLift e) b γ u, 2 < q.1.1 → AnalyticParametrization P b γ →
  C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → MatrixReduction.WeightedIrreducibilityBounds D q.1.1 P.y → ConjugatePeriodLattice q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.eventual_transform_set, CompatibleValuationFamily P (P.exists_congruent_factor η) ∧ η * γ = γ * η ∧ auxiliary_prime_matrix_condition D q η) ∧ ∀ t θ N, Nat.Coprime N p → EvenAutomorphicFunctionConditions D t θ N →
    ad D.L ℝ P.y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 → MatrixReduction.EquivariantDomainMap q.1.1 u t → ∃ η ∈ e.eventual_transform_set, CompatibleValuationFamily P (P.exists_congruent_factor η) ∧ η * γ = γ * η ∧ auxiliary_prime_matrix_condition D q η ∧
      η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∧ local_matrix_level_condition ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, matrix_level_condition ((q.1.1 * N) ^ j) η
def common_witness_for_commuting_fixed_matrices : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ (b : transform_compatible e.s.N e.K) (s : Finset (transform_compatible e.s.N e.K)), b ∈ growth_subalgebra.G e.H ⊤ ⊤ → rel_101 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring ∧ rel_101 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.Gal_100 ⊤ ϱ ∧ e.root_datum_compatible ϱ b ∧ ∀ j ∈ s, e.root_datum_compatible ϱ j
def rational_descent_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e c => ∀ c₀ Y, LevelCorrespondenceLifting e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), AnalyticParametrization P b γ → e.SiegelGeometryCoreHypotheses Λ e.μ b 1 → e.Gal_100 Λ ϱ →
  e.root_datum_compatible ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, PermutedRelationCompatibility Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def conjugate_diagonal_and_centralizer_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 11)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ (Z : WittCoordinateLift e) c x h η j q, EtaleSolution Z c x h → Lie.ProductFieldAutomorphism e.H.L h → η ∈ e.eventual_transform_set →
  j ∈ growth_subalgebra.G e.H ⊤ ⊤ → Eq (Z.exists_congruent_factor η) (Z.exists_fraction_of_adjoin_eq j) →
  auxiliary_prime_matrix_condition D q η → ∃ 𝔱 δ d, root_coordinate_condition_2 D 𝔱 Z.y ∧ root_datum_compatible D 𝔱 δ ∧ Nat.Coprime d p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d δ ∧ skew_adjoint_of_hermitian_contraction p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.eventual_transform_set, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ isa_101 p a = isa_101 p a) ∧
    ∀ ϱ, e.Gal_100 ⊤ ϱ → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ growth_subalgebra.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.root_datum_compatible ϱ j'
def even_theta_field_condition_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → ∀ (g : LocalSubgroupData D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds g).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds ζ)))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) =>
  ∀ y k η U t (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y →
  (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D (S.C D) p), e.toLocalSubgroupData = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → MatrixReduction.Num_100 (S.C D) e.v y ∧ ∀ (P : WittCoordinateLift e) b γ, P.y = y → AnalyticParametrization P b γ →
        ∃ E b' Λ, AnalyticParametrization (⟨y, 1, E⟩ : WittCoordinateLift e) b' γ ∧ witt_lift_compatible U t Λ (⟨y, 1, E⟩ : WittCoordinateLift e)
def field_of_definition_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 18)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ U t Λ (P : WittCoordinateLift e) b γ η j ϱ, GeneralPosition_1 D U t P.y → witt_lift_compatible U t Λ P → AnalyticParametrization P b γ → subset_polynomial P γ η j →
  η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → (∀ a ∈ U, η *ᵥ isa_101 p a ∈ Submodule.span (EventuallyRingHom p) (isa_101 p '' (U : Set (complex_coordinate_condition D.n ℚ)))) →
  e.Gal_100 ⊤ ϱ → e.root_datum_compatible ϱ b → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) ∧ ∃ h_loc_11591, e.Gal_100 Λ h_loc_11591 ∧ ∀ g, e.root_datum_compatible ϱ g → e.root_datum_compatible h_loc_11591 g
def extension_compatibility_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ C _ _} e _ => ∀ j, ∃ a, finite_feature_condition C e.v j a
def even_theta_field_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (v : Pad_200 p) j, c < p →
  finite_feature_condition (S.C D) v j ((j * p + 2) ^ c)
def theta_field_polynomial_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 19)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → LevelCorrespondenceLifting e c₀ Y →
  GeneralPosition_1 D U t P.y → witt_lift_compatible U t Λ P →
  AnalyticParametrization P b γ → (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) → PermutedRelationCompatibility Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → finite_feature_condition C e.v (2 * N) a →
  ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U P.y, ∃ (w : ℕ → matrix_transformation_group D.n) (w' : transform_compatible D.n (EventuallyRingHom p)) (E : OrthogonalTripotentDecomposition e), w' ∈ exists_subgroup_matrix_decomposition D p 3 ∧ TwoPointTestFunction (fun M => (w M).1) w' ∧
    orbit_approximation (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, Ari_100 p M → (w M ∈ D.norm_kronecker_eq_mul 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        multivariate_polynomial_analytic_hypothesis.SiegelGeneratorStep C e.v E' M P.y (arithmeticAction_1 (w M) x) ∧ multivariate_polynomial_analytic_hypothesis.SiegelGeneratorStep C e.v E' M (arithmeticAction_1 (w M) x) P.y
end finite_scale_index.RankedValueSpace
