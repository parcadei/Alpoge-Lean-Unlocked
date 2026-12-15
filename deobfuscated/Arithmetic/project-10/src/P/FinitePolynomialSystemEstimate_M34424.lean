module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem prime_dvd_iff_reduction_zero_1 (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem exists_shear_killing_first_two_coefficients (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem exists_reindex_of_indep (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [prime_dvd_iff_reduction_zero_1] at hb
  obtain ⟨σ, h₁, h₂⟩ := exists_shear_killing_first_two_coefficients (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [prime_dvd_iff_reduction_zero_1, map_ofNat]

private noncomputable def finite_polynomial_system_estimate (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section valuation_tower_compatibility_4

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem shear_a_one : (finite_polynomial_system_estimate s • W).a₁ = W.a₁ + 2 * s := by
  simp [finite_polynomial_system_estimate, variableChange_def]

private theorem shear_a_two : (finite_polynomial_system_estimate s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [finite_polynomial_system_estimate, variableChange_def]

private theorem shear_a_three : (finite_polynomial_system_estimate s • W).a₃ = W.a₃ := by
  simp [finite_polynomial_system_estimate, variableChange_def]

private theorem shear_a_four : (finite_polynomial_system_estimate s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [finite_polynomial_system_estimate, variableChange_def]

private theorem shear_preserves_a_six : (finite_polynomial_system_estimate s • W).a₆ = W.a₆ := by
  simp [finite_polynomial_system_estimate, variableChange_def]

private theorem shear_preserves_b_two : (finite_polynomial_system_estimate s • W).b₂ = W.b₂ := by
  simp [finite_polynomial_system_estimate, variableChange_b₂]

private theorem shear_preserves_b_six : (finite_polynomial_system_estimate s • W).b₆ = W.b₆ := by
  simp [finite_polynomial_system_estimate, variableChange_b₆]

private theorem shear_preserves_b_eight : (finite_polynomial_system_estimate s • W).b₈ = W.b₈ := by
  simp [finite_polynomial_system_estimate, variableChange_b₈]

private theorem cusp_at_origin_shear (h : HasCuspAtOrigin_1 W) : HasCuspAtOrigin_1 (finite_polynomial_system_estimate s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [HasCuspAtOrigin_1, shear_a_three, shear_a_four, shear_preserves_a_six, shear_preserves_b_two]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end valuation_tower_compatibility_4

private theorem coefficient_orders_at_least_one {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : HasCoefficientOrders_1 W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem exists_shear_raising_coefficient_orders (W : WeierstrassCurve ℤ_[p])
    (h : HasCuspAtOrigin_1 W) : ∃ s : ℤ_[p], HasCoefficientOrders_1 (finite_polynomial_system_estimate s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := exists_reindex_of_indep W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := cusp_at_origin_shear W s h
  refine ⟨s, ?_⟩
  simp only [HasCoefficientOrders_1, pow_one, shear_a_one, shear_a_two]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem weierstrass_prime_reduction : local_curve_condition_3 := by
  intro p _ W κ hW hκ
  cases κ with
  | h_arg_4673 n => exact absurd rfl (hκ n)
  | h_arg_11857 | h_arg_12436 | h_arg_4618 =>
    obtain ⟨s, hs⟩ := exists_shear_raising_coefficient_orders W hW.1
    refine ⟨finite_polynomial_system_estimate s, hs, ?_⟩
    simp only [has_reduction_type, shear_preserves_a_six, shear_preserves_b_six, shear_preserves_b_eight] at hW ⊢
    exact ⟨cusp_at_origin_shear W s hW.1, hW.2⟩
  | h_arg_5960 n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact coefficient_orders_at_least_one hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact coefficient_orders_at_least_one hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | h_arg_2413 | h_arg_3775 | h_arg_14552 =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact coefficient_orders_at_least_one hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end Corollaries_1
