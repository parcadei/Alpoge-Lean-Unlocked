module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def valuation_extension_condition_23 : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : base_field) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap base_field F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def valuation_extension_with_displacement_bound : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → weighted_extension_compatibility → is_valuation_extension → weighted_valuation_extension_condition_1 → power_nonresonance → is_valuation_preserving →
  forall_field_towers fun E F _ _ _ _ _ _ => ∀ (s : AbsoluteValueExtensionPoint) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : base_field), finrank E F = s.p → IntegralValuationFrame s v T →
    gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap base_field E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap base_field F ζ * z → ∃ w : Valuation F ℝ≥0,
      top_form_bound s w (gram_form_eq_quadratic_of_sum base_field (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def valuation_extension_with_power_approximation : Prop := intermediate_valuation_restriction → weighted_extension_compatibility → subfield_valuation_restriction_condition → universal_valuation_condition_1 fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : base_field) (r : ℝ≥0), IntegralValuationFrame s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : base_field), LocallyScaledValuation s v' ∧
      IntegralDifferentialBasis v' T' ∧ gram_form_eq_quadratic_of_sum base_field ψ T = gram_form_eq_quadratic_of_sum base_field (ψ * algebraMap base_field E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap base_field E k ^ s.p - 1) ≤ r * s.v c

def restricted_valuation_condition_2 : Prop := weighted_extension_compatibility → forall_field_towers fun E F _ _ _ _ _ _ => ∀ (s : AbsoluteValueExtensionPoint)
  (v : Valuation F ℝ≥0) (ζ : base_field) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap base_field F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → OpenFlagRestriction E v ((z - 1) / algebraMap base_field F (ζ - 1))

end w_arith.AbelianHeights_1.Dual.Lift
