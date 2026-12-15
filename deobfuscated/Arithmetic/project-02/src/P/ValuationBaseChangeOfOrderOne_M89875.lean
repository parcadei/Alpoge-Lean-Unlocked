import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.FiniteArithmetic.IntegerInterval

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)

omit [IsCurveFunctionField k F] in
private theorem coeff_eq_zero_below_valuation {z x : F} {i : ℤ} (hi : i < P.valuation_pow_degree_le_of_total_degree_le x) : P.exists_nonzero_coeff_expansion z i x = 0 := by
  unfold Place_1.exists_nonzero_coeff_expansion
  simp [hi]

omit [IsCurveFunctionField k F] in
theorem coeff_laurent_expansion {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.exists_nonzero_coeff_expansion z i x := by
  have hb : BddBelow (Function.support fun j => P.exists_nonzero_coeff_expansion z j x) := by
    refine ⟨P.valuation_pow_degree_le_of_total_degree_le x, fun j hj => ?_⟩
    by_contra h
    exact hj (coeff_eq_zero_below_valuation P (not_le.mp h))
  have h_loc_15932 : (Function.support fun j => P.exists_nonzero_coeff_expansion z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold Place_1.exists_dual_tangent_expansion
  simp [h_loc_15932]

theorem valuation_base_change_of_order_one (hO : interpolation_intermediate_polynomial_condition) (h_loc_3178 : intermediate_field_polynomial_principle) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [h_loc_3178 k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [coeff_laurent_expansion P φ hφ]
      exact coeff_eq_zero_below_valuation P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← coeff_laurent_expansion P φ hφ]
      exact h _ hlt

private noncomputable def restrict_derivation_to_integers (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [IsCurveFunctionField k F] in
private theorem derivation_apply_eq (D : Derivation k F F) (x : F) :
    restrict_derivation_to_integers D x = D x := rfl

theorem exists_normalized_derivation (hD : extension_polynomial_criterion) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have h_loc_3784 : ∀ j : ℤ, P.exists_nonzero_coeff_expansion z j (0 : F) = 0 := fun j => by
    rw [← coeff_laurent_expansion P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, restrict_derivation_to_integers Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [derivation_apply_eq, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (restrict_derivation_to_integers Φ.D) 0 hz hb).2 Φ.x 0
    rw [derivation_apply_eq, Φ.hD, derivation_apply_eq, h0] at h
    simp only [h_loc_3784, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← coeff_laurent_expansion P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, restrict_derivation_to_integers δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [derivation_apply_eq, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (restrict_derivation_to_integers δ) 0 hz hb).1
  intro w hw
  have coordinate_height_bound_one : restrict_derivation_to_integers δ z ∈ P.R := by
    rw [derivation_apply_eq, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 coordinate_height_bound_one w hw

end w_arith.IntermediateFieldIndependence_2.FiniteArithmetic.IntegerInterval
