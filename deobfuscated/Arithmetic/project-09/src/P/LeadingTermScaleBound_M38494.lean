module
public import P.ExistsLipschitzRemainder_M00584

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion
open Fintype (card)

def leading_term_scale_bound (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → S.Exceptional_1 e x ∨ logHeight (S.min_115 v) ≤ w_arith.V.number_field_polynomial_relation_1.rhs S ε C x

def number_field_degree_function_condition (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.valid_leading_assignment lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, projective_point_field_condition S.β n (S.ρ i)) →
    leading_term_scale_bound S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def polynomial_growth_bound_17 (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def iterated_polynomial_bound_3 (G : ℕ → ℕ) (d n : ℕ) : ℕ := polynomial_growth_bound_17 G (n + d)

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
