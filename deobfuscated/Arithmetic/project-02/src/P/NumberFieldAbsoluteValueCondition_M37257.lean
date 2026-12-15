import P.RelativeFunctionFieldCondition_M29161

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential SmoothCurve_1

def number_field_absolute_value_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → integral_model_level_condition C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_1 t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ regular_differential_on t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • exists_joint_modular_model F m (D F _ (e x)) ∈ C.tensor_differentials ∅ m ∧ local_differential_bound_1 (e s • exists_joint_modular_model F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ exists_polynomial_of_independent_ratios (U y)

end w_arith.ValuedFieldExtensions_5
