import P.WeightedProductLeOfBounds_M82275
import P.SubmoduleDimensionBoundOfSpan_M67448

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module NumberField IsDedekindDomain SmoothCurve_1

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (l : HeightOneSpectrum (𝓞 F))

def number_field_constant_2 : ℝ :=
  sInf (insert (2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℝ) (weighted_product_le_of_bounds C.prime_matrix_condition_of_siegel_geometry '' {s | valuation_threshold_condition C (l.valuation F).valuationSubring s}))

def curve_local_constant_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.prime_matrix_condition_of_siegel_geometry → 0 ≤ number_field_constant_2 C l ∧ number_field_constant_2 C l ≤ submodule_dimension_bound_of_span C l ∧
    ∀ s, valuation_threshold_condition C (l.valuation F).valuationSubring s → number_field_constant_2 C l ≤ weighted_product_le_of_bounds C.prime_matrix_condition_of_siegel_geometry s

def dedekind_field_hypothesis_1 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), (number_field_constant_2 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end w_arith.ValuedFieldExtensions_5
