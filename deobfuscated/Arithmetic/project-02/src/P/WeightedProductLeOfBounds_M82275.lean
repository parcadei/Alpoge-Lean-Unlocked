import P.AbsoluteValueExtensionEstimate_M25365

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve_1

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def differential_order_condition {O : ValuationSubring F} {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens)
    (θ : Ω[𝒳.functionField⁄Base t]) (y : 𝒳) (m : ℕ) : Prop := m = 1 ∨ ∀ a : O,
  constants_1 t a ∈ Submodule.span (localRing_1 y) {c | ∃ f ∈ exists_polynomial_of_independent_ratios U, D (Base t) _ f = c • θ} →
    a ∈ IsLocalRing.maximalIdeal O ^ m

def valuation_threshold_condition (O : ValuationSubring F) (s : ℝ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ), integral_model_level_condition C O ν t i ∧ (∀ y, 0 < m y) ∧
    (∀ y, ∃ U θ, y ∈ U ∧ regular_differential_on t U θ ∧ ∀ z ∈ U, differential_order_condition t U θ z (m z)) ∧
    ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth) →
        ∑ p ∈ T, (1 / m (p (IsLocalRing.closedPoint k)) : ℝ) ≤ s

def weighted_product_le_of_bounds (g : ℕ) (s : ℝ) : ℝ := if 6 * s ≤ 2 * g - 2 then 3 * s else 2 * g - 2 - (2 * g - 2) ^ 2 / (12 * s)

def dedekind_field_condition_6 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurve_1 F) (C' : SmoothCurve_1 E)
  (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d →
  C.prime_matrix_condition_of_siegel_geometry = g → is_curve_cover p → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, valuation_threshold_condition C (l.valuation F).valuationSubring s ∧ weighted_product_le_of_bounds g s ≤ r l) →
    number_field_height_condition_5 C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

def weighted_log_norm_discriminant_estimate : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, valuation_threshold_condition C (l.valuation F).valuationSubring s ∧ weighted_product_le_of_bounds g s ≤ r l) →
    residue_degree_eq_finrank_of_surjective C m - residue_degree_eq_finrank_of_surjective C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end w_arith.ValuedFieldExtensions_5
