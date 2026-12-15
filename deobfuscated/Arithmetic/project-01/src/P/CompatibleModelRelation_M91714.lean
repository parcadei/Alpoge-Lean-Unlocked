import P.FieldRangeLeOfRatiosGenerate_M82759

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

def compatible_model_relation {σ : ValuativeRankOneBounds} {A J' : Type} [CommRing A] (G' : J' → is_polynomial_map σ.N' A) (P P₂ : CompatibleCoordinateModel σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, power_series_evaluation_condition (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ tangent_1 (gen G') φ x) → P₂.gram_form_eq_quadratic_of_sum φ β' x w = P.gram_form_eq_quadratic_of_sum φ β x w

def indexed_valuation_condition {σ : ValuativeRankOneBounds} (J : Type) {J' : Type} (ϑ : indexed_valuation_space σ J') : Prop := uniform_coordinate_family_property J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → GeneratedDegreeBound σ.N) P₂, Isc_100 U G₂ G' P₂ → (∀ y ∈ U, compatible_model_relation (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖valuation_le_aeval_pow ϑ G' P₂ y v‖ = ‖valuation_le_aeval_pow ϑ G' P y v‖

def polynomial_span_condition : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : reindexed_weighted_element σ.N' J') (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ),
    IntertwinerKernelBounds (σ.r * σ.n) σ.d' 0 0 c θ ∧ WeightedVanishingCondition J u u' θ ϑ ν ∧ indexed_valuation_condition J ϑ

end ProjectiveVarieties_1
