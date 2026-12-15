module
public import P.PrimeMatrixConditionOfSiegelGeometry_M45999
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open NumberField Height Module

def IntegralProjectiveFamily (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def extension_height_condition (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IntegralProjectiveFamily F K n t y c ∧ logHeight c ≤ h

def dedekind_weight_condition_2 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], RegularFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → (stable_lift_count_estimate F K).encard ≤ B

def effective_growth_condition : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], RegularFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g →
    (N : ℕ∞) < (stable_lift_count_estimate F K).encard → extension_height_condition F K n (C * (1 + Real.log |(discr F : ℝ)|))

def uniform_boundedness_of_preperiodic_points : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], RegularFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g →
    (stable_lift_count_estimate F K).encard ≤ B

def derivation_valuation_condition (𝒟 : Set ℕ) : Prop := w_arith.V.admissible_error_bound 𝒟 fun C L => C * (1 + L)

def weighted_order_bound : Prop := ∀ d : ℕ, w_arith.V.admissible_error_bound {d} fun C L => L + C

end w_arith.tower_pairing_criterion
