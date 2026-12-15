import P.AbsoluteValueExtensionEstimate_M25365

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module NumberField IsDedekindDomain SmoothCurve_1

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (l : HeightOneSpectrum (𝓞 F))

def filtration_data_of_injective_cast : ℕ∞ := ⨅ (ν : ℕ) (_ : exists_integral_model_at_level C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def submodule_dimension_bound_of_span : ℕ := (min ((2 * C.prime_matrix_condition_of_siegel_geometry - 2 : ℕ) : ℕ∞) (3 * filtration_data_of_injective_cast C l)).toNat

def finite_support_and_local_vanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), {l | filtration_data_of_injective_cast C l ≠ 0}.Finite ∧
  ∀ l, filtration_data_of_injective_cast C l = 0 ↔ C.frobenius_lift_condition (l.valuation F).valuationSubring

def BlockNormalForm : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, submodule_dimension_bound_of_span C l * Real.log (Ideal.absNorm l.asIdeal) + A

end w_arith.ValuedFieldExtensions_5
