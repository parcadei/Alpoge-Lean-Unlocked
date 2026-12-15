module
public import P.PolynomialDependencyCondition_M08075
public import P.WeierstrassIntegralityCondition_M97360
public import P.DedekindFieldHypothesis_M49273
public import P.NumberRingIdealFactorizationCondition_M07829
public import P.DedekindArithmeticCondition_M61146
public import P.IntegralZeroSetBounds_M77382

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def binary_map_arithmetic_condition {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : HomogeneousBinaryMap F δ) : Prop :=
  f.MatrixNormConvexity ∧ ∀ g M, f.FilteredMatrixExpansion g M → g.MatrixNormConvexity → f.size ≤ g.size

def binary_form_exceptional_height_bound : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), binary_form_degree_condition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pair_family_condition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + ε * pair_family_height x + C * (1 + log |(discr F : ℝ)|)

def dedekind_localization_condition_2 : Prop := AbcStatement_1.parameter_fiber_height_condition → binary_form_exceptional_height_bound

def binary_map_pair_height_lower_bound : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ),
    binary_map_arithmetic_condition f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.projective_iterates_proportional (u i)) →
      (∀ s, pair_family_condition (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ pair_family_height (choice f u s)

def uniform_binary_map_bound_by_degree (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition B

def coordinate_derivation_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : HomogeneousBinaryMap F δ, binary_map_arithmetic_condition f → f.binary_map_bound_condition B) → uniform_binary_map_bound_by_degree F

def dedekind_ramification_condition_4 : Prop :=
  polynomial_specialization_condition_5 → polynomial_dependency_condition → polynomial_relation_condition_12 → coefficient_polynomial_condition → binary_form_exceptional_height_bound → dedekind_field_hypothesis →
    coordinate_derivation_condition_2 → log_height_le_mul_binary_map_size → dedekind_arithmetic_condition_9 → binary_map_pair_height_lower_bound → DifferentialCoordinateSystem → dedekind_field_condition →
      ∀ (F : Type) [Field F] [NumberField F], uniform_binary_map_bound_by_degree F

def dedekind_residue_condition_10 : Prop := binary_map_pair_height_lower_bound → IntegralZeroSetBounds

end w_arith.uniform_boundedness_of_preperiodic_points
