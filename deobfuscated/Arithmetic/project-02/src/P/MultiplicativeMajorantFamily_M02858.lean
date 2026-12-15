import P.CurveValuationCondition_M52777

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module NumberField IsDedekindDomain SmoothCurve_1

structure MultiplicativeMajorantFamily {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, submodule_dimension_bound_of_span C l * Real.log (Ideal.absNorm l.asIdeal) + A
  wronskian_bounds_of_group_data : residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  OverField_1 : height_threshold_condition C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  ideal_norm_of_number_field_data : height_threshold_condition C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), ((2 * g + 1) / (g - 1) * number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def residue_model_polynomial_vector_condition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F), 2 ≤ g → finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → MultiplicativeMajorantFamily C g (1 / (n + 1)) (A (g, d, n))

def computable_curve_residue_degree_bounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      height_threshold_condition C ((2 * g + 1) / (g - 1) * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e) ∧
        4 * (g - 1) * residue_degree_eq_finrank_of_surjective C 1 ≤ g * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e

def computable_log_norm_sum_bound : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F), 2 ≤ g → finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, filtration_data_of_injective_cast C l ≠ 0 → curve_valuation_condition_1 C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end w_arith.ValuedFieldExtensions_5
