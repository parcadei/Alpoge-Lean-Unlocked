import P.ExistsIntegralModelAtLevel_M90412

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory Module NumberField IsDedekindDomain SmoothCurve_1

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F)

def absolute_value_extension_estimate (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : SmoothCurve_1 E)
  (p : C'.X ⟶ C.X), is_curve_cover p → number_field_height_condition_5 C' m (finrank F E * h)}

def residue_degree_eq_finrank_of_surjective (m : ℕ) : ℝ := sInf (absolute_value_extension_estimate C m)

def number_field_ideal_condition_16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (m : ℕ), 2 ≤ C.prime_matrix_condition_of_siegel_geometry → 0 < m →
  (absolute_value_extension_estimate C m).Nonempty ∧ BddBelow (absolute_value_extension_estimate C m)

def curve_bound_with_log_norms : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, exists_integral_model_at_level C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    residue_degree_eq_finrank_of_surjective C m - residue_degree_eq_finrank_of_surjective C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end w_arith.ValuedFieldExtensions_5
