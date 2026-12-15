import P.TrdegOfIndependentCoordinatePolynomial_M43630

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition)
def InvolutionPreservingRepresentation (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def uniform_modulus_separating_integer_span : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def irreducibility_polynomial_measure_condition : Prop := ∀ n (L : IntegralLieBracket n) T (R : finitary_prime_condition.EquivariantProjection L T) (V : Submodule ℂ (complex_coordinate_condition n ℂ)), (homogeneous_system_of_integral_extension L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.polynomial_family_relation_of_det_bound j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def matrix_submodule_stability : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y U (B : ℕ), D.SmallRangeSequence U y → D.subalgebra_compatibility U B → InvolutionPreservingRepresentation D U →
  ∃ x 𝔱 δ, Gal_100 D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def matrix_submodule_generation : Prop := ∀ D, valuative_differential_condition D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.SmallRangeSequence U y → D.subalgebra_compatibility U B → InvolutionPreservingRepresentation D U →
  ∃ (D₁ : IsHypersurfacePresentation) (ι : ThetaOrbitSeparation D D₁) (X N s : ℕ) (τ : Fin s → transform_compatible D₁.n ℚ), valuative_differential_condition D₁ ∧ D₁.n ≤ n ∧ bounded_presentation_embedding D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ polynomial_ideal_point_set_condition N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D₁.norm_kronecker_eq_mul M, ι * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le β.1 * ι
def matrix_submodule_generation_criterion : Prop := uniform_modulus_separating_integer_span → irreducibility_polynomial_measure_condition → matrix_submodule_stability → finitary_prime_condition.hypersurface_size_condition → finitary_prime_condition.scalar_extension_hypothesis → finitary_prime_condition.scaled_presentation_condition → finitary_prime_condition.intermediate_field_matrix_condition_4 → finitary_prime_condition.integral_field_condition → matrix_submodule_generation
def weighted_pullback_of_analytic_tests : Prop := ∀ D D₁ (ι : ThetaOrbitSeparation D D₁) N X, valuative_differential_condition D → valuative_differential_condition D₁ → bounded_presentation_embedding D D₁ ι N X → ∃ (e : ℕ) (j : complex_coordinate_condition D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.norm_kronecker_eq_mul 3, ∀ Γ₁ ≤ D₁.norm_kronecker_eq_mul 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le β.1 * ι) → ∀ k, ∀ f ∈ exists_local_analytic_test D₁ Γ₁ k,
    (fun y => j y ^ k * f (aeval_eq_zero_iff_of_prime_relation ι y)) ∈ exists_local_analytic_test D Γ (e * k)
def even_theta_compatibility_8 (S : DerivationEmbeddingInvariance) : Prop := polynomial_differentiation_condition_1.even_theta_size_condition S → matrix_submodule_generation → weighted_pullback_of_analytic_tests → prime_field_condition_10 → prime_map_matrix_norm_bound
end finite_scale_index.indexed_polynomial_row
