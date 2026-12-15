import P.RelativeFunctionFieldCondition_M29161

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve_1 IsLocalRing

def curve_valuation_condition_1 {F : Type} [Field F] (C : SmoothCurve_1 F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), integral_model_level_condition C O ν t i ∧ relative_function_field_condition c ∧
    ∀ y, y ∈ U y ∧ regular_differential_on t (U y) (c y • ω) ∧ ∀ z ∈ U y, is_unit_at z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → differential_order_condition t (U y) (c y • ω) z m)

def dedekind_norm_condition_20 : Prop := smooth_curve_bound_criterion fun g _ _ _ C _ e => height_threshold_condition C ((2 * g + 1) / (g - 1) * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e)

def curve_height_threshold_with_discriminant : Prop := smooth_curve_bound_criterion fun g F _ _ C _ e => height_threshold_condition C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def finite_curve_family_cover : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve_1 F), ∀ C : SmoothCurve_1 F, C.prime_matrix_condition_of_siegel_geometry = g →
    (∀ l, filtration_data_of_injective_cast C l ≠ 0 → curve_valuation_condition_1 C (l.valuation F).valuationSubring m) → ∃ i, C.uniform_curve_point_bound (T i)

def dedekind_norm_condition_28 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧
  filtration_data_of_injective_cast C l ≠ 0 ∧ curve_valuation_condition_1 C (l.valuation ℚ).valuationSubring m ∧ valuation_ramification_bound C (l.valuation ℚ).valuationSubring m

end w_arith.ValuedFieldExtensions_5
