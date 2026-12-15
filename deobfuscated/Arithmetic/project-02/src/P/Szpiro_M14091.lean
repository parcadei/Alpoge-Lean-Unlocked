import P.NumberFieldConstant_M78892

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve_1 IsLocalRing

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def valuation_subring_index_condition_1 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), integral_model_level_condition C O ν t i ∧
    (∀ y, y ∈ U y ∧ regular_differential_on t (U y) (c y • ω) ∧ differential_order_condition t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ exists_polynomial_of_independent_ratios (U y)) ∧ (∀ i j, has_rational_function_value (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def number_field_height_threshold [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  is_curve_cover p → (∀ l ∈ S, valuation_subring_index_condition_1 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def smooth_curve_bound_criterion (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve_1 F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def valuation_coefficient_bound : Prop := smooth_curve_bound_criterion fun g _ _ _ C _ e =>
  number_field_height_threshold C ((2 * g + 1) / (g - 1) * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e)

def matrix_family_valuation_condition : Prop := smooth_curve_bound_criterion fun g _ _ _ C _ e => 4 * (g - 1) * residue_degree_eq_finrank_of_surjective C 1 ≤ g * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e

def Szpiro_1 : Prop := smooth_curve_bound_criterion fun g _ _ _ C N e => number_field_height_threshold C ((4 * g + 2) * N + e)

def ideal_norm_condition_2 : Prop := smooth_curve_bound_criterion fun g F _ _ C _ e => number_field_height_threshold C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def smooth_curve_linear_bound : Prop := smooth_curve_bound_criterion fun g _ _ _ C N e => residue_degree_eq_finrank_of_surjective C 1 ≤ g / 2 * N + e

def smooth_curve_discr_prime_sum_bound : Prop := smooth_curve_bound_criterion fun g F _ _ C _ e => residue_degree_eq_finrank_of_surjective C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) + e

def finite_uniform_curve_bound_family : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve_1 F), ∀ C : SmoothCurve_1 F, C.prime_matrix_condition_of_siegel_geometry = g → (∀ l, filtration_data_of_injective_cast C l ≠ 0 → ∃ k : ℕ,
    valuation_subring_index_condition_1 C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * number_field_constant_2 C l + η ≤ (g - 1) * k) →
      ∃ i, C.uniform_curve_point_bound (T i)

def prime_ideal_height_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve_1 F), ∀ C : SmoothCurve_1 F, C.prime_matrix_condition_of_siegel_geometry = g → (∀ l, filtration_data_of_injective_cast C l ≠ 0 → ∃ ν : ℕ,
    valuation_threshold_condition C (l.valuation F).valuationSubring (ν / m) ∧
      valuation_subring_index_condition_1 C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.uniform_curve_point_bound (T i)

def exists_curve_over_rat_with_index_condition : Prop := ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧
  valuation_subring_index_condition_1 C (l.valuation ℚ).valuationSubring 2

def exists_curve_with_reciprocal_threshold : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧
  filtration_data_of_injective_cast C l ≠ 0 ∧ valuation_threshold_condition C (l.valuation ℚ).valuationSubring (1 / m) ∧
    valuation_subring_index_condition_1 C (l.valuation ℚ).valuationSubring m

end w_arith.ValuedFieldExtensions_5
