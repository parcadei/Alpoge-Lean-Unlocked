import P.MultiplicativeMajorantFamily_M44278
import P.CurveValuationCondition_M52777

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve_1 IsLocalRing
open scoped NNReal

def number_field_ideal_condition_33 : Prop := uniform_field_map_condition fun {F E} _ _ _ _ _ C C' _ f i => IntegralProjectiveFamily C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → integral_differential_tensor_lattice C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → IntegralDifferentialBasis C' f i m ξ s t → 0 < a →
    residue_degree_eq_finrank_of_surjective C m = differential_tensor_weight C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def ideal_factorization_condition_18 : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → regular_differential_on f U θ → y ∈ U →
    point_multiplicity_condition f (maximalIdeal O) y m → (differential_order_condition f U θ y k ↔ k ≤ m)

def norm_comparison_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local_1 l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, integral_model_level_condition C _ ν f i) ↔ IntegralProjectiveFamily C f i ∧ ENat.card (marked_geometric_fiber f (maximalIdeal _)) ≤ ν

def valuation_patch_fiber_lower_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (l : HeightOneSpectrum (𝓞 F)),
  filtration_data_of_injective_cast C l = exists_fixed_tripotent_of_idempotent C l ∧ (2 ≤ C.prime_matrix_condition_of_siegel_geometry → number_field_constant_2 C l = local_component_lifting C l) ∧
    (∀ m, curve_valuation_condition_1 C (l.valuation F).valuationSubring m ↔ bogomolov_miyaoka_yau_bound_1 C l m) ∧
    ∀ n, valuation_ramification_bound C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local_1 l)))
      (i : C.X ⟶ 𝒳), ValuationPatchCover C f i ∧ n ≤ ∑ᶠ q : marked_geometric_fiber f (maximalIdeal _), q.1.2

def arithmetic_degree_condition_7 : Prop := uniform_field_map_condition fun {F E} _ _ _ _ _ C C' _ f i => ValuationPatchCover C' f i →
  ∀ h, height_threshold_condition C h → arithmetic_scheme_invariant f / finrank F E ≤ h

def dedekind_height_condition_45 (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, submodule_dimension_bound_of_span C l * N l + A ∧
    height_threshold_condition C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), N l) + A) ∧
    residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), (number_field_constant_2 C l + ε) * N l + A ∧
    height_threshold_condition C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), ((2 * g + 1) / (g - 1) * number_field_constant_2 C l + ε) * N l + A)

def bmy_bound_of_dedekind_height : Prop := finite_support_and_local_vanishing → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → dedekind_height_condition_45 g d ε A → bogomolov_miyaoka_yau_bound g d ε A

def dedekind_arithmetic_condition_44 : Prop := finite_support_and_local_vanishing → BlockNormalForm → dedekind_field_hypothesis_1 → smooth_curve_height_threshold → curve_height_threshold_with_discriminant → finite_curve_family_cover → dedekind_norm_condition_28 →
  MultiplicativeMajorantFamily ∧ bogomolov_miyaoka_yau_condition_3 ∧ branch_index_type

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
