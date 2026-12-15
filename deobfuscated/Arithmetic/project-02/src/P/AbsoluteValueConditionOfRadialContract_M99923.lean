import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem absolute_value_condition_of_radial_contraction_1 : absolute_value_condition_of_radial_contraction_2 := by
  intro T K _ _ _ X s b hb β N w hN h1 c ρ hρ μ hμ θ φ ψ a a' exists_theta_ne_zero hθ p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
  obtain ⟨f, rfl⟩ : ∃ f, φ = f * θ ^ w := ⟨_, (div_mul_cancel₀ φ (pow_ne_zero _ exists_theta_ne_zero)).symm⟩
  obtain ⟨f', rfl⟩ : ∃ f, ψ = f * θ ^ w := ⟨_, (div_mul_cancel₀ ψ (pow_ne_zero _ exists_theta_ne_zero)).symm⟩
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ exists_theta_ne_zero)] at p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
  lift ρ to ℝ≥0 using hρ.le
  have key : ∀ f f' a, μ f ≤ 1 → μ (f' - algebraMap base_field K a) < 1 → μ (f * X.D f') < ρ⁻¹ := fun f f' a h h' => by
    have := T.inertia_action_of_finite_order base_field K X s b hb β N hN c ρ hρ μ hμ (f' - algebraMap base_field K a)
    rw [h1, map_sub, X.D.map_algebraMap, sub_zero, NNReal.coe_one, one_pow, one_mul] at this
    rw [map_mul, ← one_mul ρ⁻¹]
    exact (mul_le_of_le_one_left' h).trans_lt ((lt_mul_inv_iff₀ hρ).mpr (lt_of_le_of_lt (mod_cast this) h'))
  have h2 := μ.map_sub_lt (key f f' a' p1 transpose_mul_form_eq_form_mul) (key f' f a p2 projection_eq_of_bracket_eq_zero)
  rw [← one_mul ρ⁻¹, lt_mul_inv_iff₀ (show 0 < ρ from hρ)] at h2
  have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have h3 : (μ θ * ρ) ^ (2 * w) ≤ 1 := pow_le_one' (mod_cast hθ) _
  rw [e, map_mul, map_pow]
  exact_mod_cast lt_of_eq_of_lt (by ring) ((mul_le_of_le_one_left' h3).trans_lt h2)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
