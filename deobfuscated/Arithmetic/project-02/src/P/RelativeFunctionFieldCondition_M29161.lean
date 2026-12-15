import P.Szpiro_M14091

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve_1 IsLocalRing

def relative_function_field_condition {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ localRing_1 z ∧
    (z ∈ W ↔ is_unit_at z (s / c z ^ n))

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def valuation_ramification_bound (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), integral_model_level_condition C O ν t i ∧
    (∀ y, y ∈ U y ∧ regular_differential_on t (U y) (c y • ω) ∧ differential_order_condition t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, is_unit_at z (c y / c z)) ∧ relative_function_field_condition c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def height_threshold_condition [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  is_curve_cover p → (∀ l ∈ S, valuation_ramification_bound C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def valuation_index_of_ramification_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → valuation_ramification_bound C O n → valuation_subring_index_condition_1 C O n

def smooth_curve_height_threshold : Prop := smooth_curve_bound_criterion fun g _ _ _ C N e => height_threshold_condition C ((4 * g + 2) * N + e)

def dedekind_field_condition_105 : Prop := ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧
  valuation_ramification_bound C (l.valuation ℚ).valuationSubring 2

end w_arith.ValuedFieldExtensions_5
