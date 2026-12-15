import P.BaseChangeCompatibility_M94514
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {p : ℕ} (e : Loc p)
def matrix_membership_descent_of_field_map : Prop := growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), growth_subalgebra.AffineRelationSystem c (⊤ : Subring K) →
  ∀ g : transform_compatible _ K, g.map ι ∈ growth_subalgebra.G H Λ ⊤ → g ∈ growth_subalgebra.G H Λ ⊤
def matrix_valuation_comparison_3 : Prop := ∀ s : HomogeneousMonomialCircuit, PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds s) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun ε => PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds s) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < ε ∧ ∀ p (e : Loc p), e.toHomogeneousMonomialCircuit = s → c < p → ∀ (F : Subfield ℂ) (T : IsTerm p ε e.K F), e.BaseChangeCompatibility T →
  ∀ Λ ϱ (B : ℕ), e.Gal_100 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ growth_subalgebra.T e.H ⊤, ∃ h_loc_11591 ∈ growth_subalgebra.G e.H Λ (⊤ : Subring F),
    h_loc_11591.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * h_loc_11591 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), h_loc_11591⁻¹ * h_loc_11591.map g ∈ growth_subalgebra.N e.H Λ T.O.toSubring
def matrix_valuation_preservation : Prop := growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  growth_subalgebra.is_valuation_uniformizer O v → growth_subalgebra.AffineRelationSystem c O.toSubring → ∀ k ∈ growth_subalgebra.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : complex_coordinate_condition _ F, wit_100 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ RingBifiltration H μ (k * ex H Z)
def matrix_valuation_growth : Prop := growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : IsTerm p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → IntegralValuations_3.NumberFieldApproximationData H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ growth_subalgebra.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ growth_subalgebra.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ growth_subalgebra.N H Λ T.O.toSubring) →
  ∃ h ∈ growth_subalgebra.G H Λ (⊤ : Subring K), (∃ k ∈ growth_subalgebra.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.exists_uniform_valuation_bound_of_is_algebraic μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ growth_subalgebra.G H Λ (⊤ : Subring K), scaled_corrections_mem_valuation_subring T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ growth_subalgebra.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ growth_subalgebra.G H Λ T.W.toSubring ∧
    ∃ w ∈ growth_subalgebra.N H Λ (⊤ : Subring F), ∃ k ∈ growth_subalgebra.G H Λ T.O.toSubring, scaled_corrections_mem_valuation_subring T.O T.v k ∧ RingBifiltration H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def matrix_valuation_condition_2 : Prop := growth_subalgebra.ideal_valuation_condition_3 → growth_subalgebra.ideal_valuation_condition_11 → matrix_valuation_growth
def matrix_valuation_bound : Prop := exists_base_change_compatible_term → matrix_membership_descent_of_field_map → matrix_valuation_comparison_3 → matrix_valuation_preservation → matrix_valuation_growth → ideal_matrix_compatibility_1
end finite_scale_index.RankedValueSpace
