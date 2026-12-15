import P.IterateGrowthBounds_M05918

set_option autoImplicit false
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open W (valuative_differential_condition bounded_presentation_embedding)
def galois_rigid_equations_of_embedding_parameters : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∀ D₀ n q p b c₁, valuative_differential_condition D₀ → ContainsSpecialLinear_1 D₀ → 0 < b → 0 < p → analytic_polynomial_bound_3 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι B B → IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → d ≤ B →
    FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def homogeneous_quotient_representation_condition : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∀ (D : IsHypersurfacePresentation) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → valuative_differential_condition D → IterateGrowthBounds (g := g) D 1 r τ B q →
  EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → analytic_polynomial_bound_3 g M b → Sig_100 D Γ Y → FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → let z := fun y => SiegelGeometry.number_field_evaluation_estimate (M * (3 * d)) (τ y)
  analytic_charts_on_homogeneous_zero_locus D.X z (W.differential_anticommutes_with_action D) ∧ ∀ k f, FilteredRationalSection D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end finite_scale_index.polynomial_differentiation_condition_1.U
