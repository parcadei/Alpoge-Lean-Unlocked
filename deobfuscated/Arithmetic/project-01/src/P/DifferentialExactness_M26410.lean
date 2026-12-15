import P.NormKroneckerEqMul_M25832

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.Y
open SiegelGeometry MvPolynomial
variable {g : ℕ} (Γ : Subgroup (GermExpressionBound g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (WittCoordinateLift g))

def intermediate_polynomial_condition_3 : Prop := ∃ 𝒬 : Finset (Set (WittCoordinateLift g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, dyadic_derivation_condition Γ Q ∧ Q ⊆ V ∧ complex_set_ideal_degree_condition K M (dim (filtered_piece_le_homogeneous_image Γ) Q) ω Q ∧ subgroup_growth_condition_1 Γ ω' Q) ∧
    ∀ S, dyadic_derivation_condition Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def exists_polynomial_nonzero_on_subset : Prop := matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) V → ∀ S, IsLeast {S | dyadic_derivation_condition Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ CommonFormallyEtaleHypersurfaceChart K k P ∧ (∃ τ ∈ V, eval (number_field_evaluation_estimate M τ) P ≠ 0) ∧
    ∀ T, dyadic_derivation_condition Γ T → T ⊆ S → dim (filtered_piece_le_homogeneous_image Γ) V + dim (filtered_piece_le_homogeneous_image Γ) T < dim (filtered_piece_le_homogeneous_image Γ) S → ∀ τ ∈ V ∩ T, eval (number_field_evaluation_estimate M τ) P = 0

def dim_one_orbit_and_subgroup_growth : Prop := matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) V → dim (filtered_piece_le_homogeneous_image Γ) V = 1 → ∀ S, IsLeast {S | dyadic_derivation_condition Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (WittCoordinateLift g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, dyadic_derivation_condition Γ T → T ⊆ S → dim (filtered_piece_le_homogeneous_image Γ) T + 2 ≤ dim (filtered_piece_le_homogeneous_image Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = arithmeticAction_1 γ.1 τ₀) ∧ complex_polynomial_ideal_degree_condition K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | dyadic_derivation_condition Γ T₀ ∧ τ ∈ T₀} T₀ ∧ subgroup_growth_condition_1 Γ ω' T₀

def DifferentialExactness (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) → ∀ V, Closed_1 (filtered_piece_le_homogeneous_image Γ) V →
    ∀ δ D e K, 0 < e → complex_intermediate_field_bound D K → is_bounded_polynomial_ideal K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      intermediate_polynomial_condition_3 Γ K M ω ω' V ∧ exists_polynomial_nonzero_on_subset Γ K M ω V ∧ dim_one_orbit_and_subgroup_growth Γ K M ω ω' V

def Uniform_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ C κ, DifferentialExactness g M C κ
def residue_model_polynomial_vector_condition : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → DifferentialExactness g M (characteristic_locus g M) (exists_integral_lift_of_integer M)

def torsion_conjecture : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ exi_130 g, complex_polynomial_ideal_degree_condition ⊥ M d τ →
    ∃ S, IsLeast {S | dyadic_derivation_condition Γ S ∧ τ ∈ S} S ∧ subgroup_growth_condition_1 Γ ((exists_integral_lift_of_integer M * d : ℝ) ^ exists_integral_lift_of_integer M) S

end PolynomialMatrix_4.Y
