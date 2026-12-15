import P.DifferentialValuationCut_M32708

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix finite_scale_index PeriodDomainRepresentation
section
variable {n : ℕ} (D : ApproximateRootTranslations n) (μ₀ a : complex_coordinate_condition n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def FiniteComparisonData : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def exi_113 : Set (complex_coordinate_condition n ℂ) := {μ ∈ prime_quotient_substitution_relations D μ₀ | Sum.elim a μ ∈ is_admissible_matrix.rational_span ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def IsSaturated_1 {g r : ℕ} (𝔲 : is_admissible_matrix.Sub r) (𝔥 : SiegelGeometry.Lie ((g + g) + (r + r))) : Prop := ∀ T T', is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound T T') →
  ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T, ∀ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T', is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound Z Z')
def matrix_submodule_condition_2 : Prop := uniform_hypersurface_condition fun _ r B => ∀ 𝔲 (E₂ : IsHypersurfacePresentation) e₂ 𝔥 (G : RootCorootAxioms E₂.n) γ, ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, fib_100.analytic_polynomial_principle (E := E₂) e₂ → is_admissible_matrix.laurent_series_compatible γ → IsSaturated_1 𝔲 𝔥 →
  ∃ h_arg_9587 G', IsSaturated_1 𝔲 h_arg_9587 ∧ ∀ a, ∀ z ∈ B.X r, LieFactorIsomorphism B B e₂ 𝔥 G a z ↔ LieFactorIsomorphism B B e₂ h_arg_9587 G' a (aeval_preserves_congruence γ δ z)
def lie_factor_locus_realization : Prop := affine_embedding_principle fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ prime_quotient_substitution_relations D μ₀, ∀ (E₂ : IsHypersurfacePresentation) e₂, fib_100.analytic_polynomial_principle (E := E₂) e₂ →
  (∀ G, FiniteComparisonData D G → (exi_113 D μ₀ a G).Nonempty → ∃ 𝔥 G₂, IsSaturated_1 𝔲 𝔥 ∧ {z | LieFactorIsomorphism B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' exi_113 D μ₀ a G) ∧
  ∀ 𝔥 G₂, IsSaturated_1 𝔲 𝔥 → ∀ μ ∈ prime_quotient_substitution_relations D μ₀, LieFactorIsomorphism B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, FiniteComparisonData D G ∧ exi_113 D μ₀ a G = {μ' ∈ prime_quotient_substitution_relations D μ₀ | LieFactorIsomorphism B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def lie_matrix_submodule_condition : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → infinite_place_bound_condition_2 → tagged_matrix_analytic_condition → local_conjugate_weight_compatibility → zilber_pink_height_bound_13 → analytic_matrix_condition_4 → even_theta_relations_condition_5 → infinite_place_condition → archimedean_polynomial_condition → matrix_submodule_condition_2 → lie_factor_locus_realization → matrix_hypothesis_1 → matrix_relation_condition → arithmetic_degree_compatibility → arithmetic_polynomial_degree_condition_2 →
  (∃ S, even_theta_matrix_condition S) → pullback_matrix_submodule_condition
end ArithmeticMatrix
