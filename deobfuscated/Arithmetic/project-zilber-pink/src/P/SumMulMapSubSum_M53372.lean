import P.TaggedMatrixPreservation_M38515

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index PeriodDomainRepresentation
def sum_mul_map_sub_sum {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def intermediate_field_polynomial_condition_5 : Prop := affine_embedding_principle fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (mollify_support_and_fderiv D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ), sum_mul_map_sub_sum s (F * u) = u.det ^ q * sum_mul_map_sub_sum s F) ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → sum_mul_map_sub_sum s (of F) ≠ 0 ∧
    ∀ (γ : matrix_transformation_group n) (β : SiegelGeometry.GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), is_admissible_matrix.laurent_series_compatible β → finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x) →
      ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = aeval_preserves_congruence β δ (e.σ μ') ∧
        sum_mul_map_sub_sum s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (SiegelGeometry.den β.1 (e.σ μ').1).det *
          B.D.automorphy_factor_pow_ne_zero_and_continuous (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = sum_mul_map_sub_sum s (of F)
def intermediate_field_valuation_condition_20 : Prop := affine_embedding_principle fun n D μ₀ g r B _ e => ∀ μ₁ ∈ prime_quotient_substitution_relations D μ₀,
  (∀ F F', IntegralDifferentialBasis D μ₀ μ₁ F → IntegralDifferentialBasis D μ₀ μ₁ F' → ∃ u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) (MvPolynomial (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n) ℂ),
    IntegralDifferentialBasis D μ₀ μ₁ (L.map (MvPolynomial.eval (smooth_transition_chain_rule (e.σ μ₁))) :) ∧ ∀ μ ∈ prime_quotient_substitution_relations D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (smooth_transition_chain_rule (e.σ μ))) = -L.map (MvPolynomial.eval (smooth_transition_chain_rule (e.σ μ)))
def polynomial_relation_condition_15 : Prop := affine_embedding_principle fun n D μ₀ g r B _ e => ∃ (l : SiegelGeometry.upper_half_plane_relation (g + r) ℂ × complex_coordinate_condition B.D.n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ) (C : ℝ), ∀ μ ∈ prime_quotient_substitution_relations D μ₀,
  μ = l (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1, block_mem_lie_algebra_iff (e.σ μ).2) ∧ ∃ a t, real_matrix_condition D μ₀ a ∧ t ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • block_mem_lie_algebra_iff t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ).1 i j).im|) ∧ ∀ F, IntegralDifferentialBasis D μ₀ μ₀ F → IntegralDifferentialBasis D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IntegralDifferentialBasis D μ₀ μ ((1 + ad D.L ℂ (-(I • block_mem_lie_algebra_iff t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end ArithmeticMatrix
