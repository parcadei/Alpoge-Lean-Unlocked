module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private noncomputable def unit_variable_change (w : ℤ_[p]ˣ) : VariableChange ℤ_[p] := ⟨w⁻¹, 0, 0, 0⟩

private theorem reduction_type_unit_smul (W : WeierstrassCurve ℤ_[p]) (w : ℤ_[p]ˣ) (κ : SzpiroCase)
    (h : has_reduction_type W κ) : has_reduction_type (unit_variable_change w • W) κ := by
  have hd : cubicDisc_1 (unit_variable_change w • W) = (w : ℤ_[p]) ^ 12 * cubicDisc_1 W := by
    simp only [cubicDisc_1, unit_variable_change, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  have hq : (unit_variable_change w • W).a₄ ^ 2 - 4 * (unit_variable_change w • W).a₂ * (unit_variable_change w • W).a₆ =
      (w : ℤ_[p]) ^ 8 * (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [unit_variable_change, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  rcases κ with n | _ | _ | _ | _ | n | _ | _ | _ <;>
  simp_all [has_reduction_type, HasCoefficientOrders_1, HasCuspAtOrigin_1, HasStarOrders_1, SatisfiesStarCondition_1,
    unit_variable_change, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₂, variableChange_b₆, variableChange_b₈,
    variableChange_c₄, variableChange_Δ]


private theorem reduction_type_change (hT : curve_prime_bound_condition)
    {W W' : WeierstrassCurve ℤ_[p]} {κ κ' : SzpiroCase} (D : VariableChange ℚ_[p])
    (hD : D • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) (hu : ‖(D.u : ℚ_[p])‖ ≤ 1)
    (hΔ : W'.Δ ≠ 0) (hW : has_reduction_type W κ) (hW' : has_reduction_type W' κ') :
    κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation := by
  set v : ℤ_[p] := ⟨D.u, hu⟩ with wed_100
  have h_loc_22464 : (v : ℚ_[p]) = D.u := rfl
  set W'' : WeierstrassCurve ℤ_[p] :=
    ⟨v * W'.a₁, v ^ 2 * W'.a₂, v ^ 3 * W'.a₃, v ^ 4 * W'.a₄, v ^ 6 * W'.a₆⟩ with h_loc_16231
  set S : VariableChange ℚ_[p] := ⟨D.u⁻¹, 0, 0, 0⟩ with hS
  have h_loc_22387 : (S * D) • W.baseChange ℚ_[p] = W''.baseChange ℚ_[p] := by
    rw [mul_smul, hD]
    ext <;> simp [hS, h_loc_16231, h_loc_22464, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have h_loc_20915 : algebraMap ℤ_[p] ℚ_[p] ((1 : ℤ_[p]ˣ) : ℤ_[p]) = (S * D).u := by
    simp [hS, VariableChange.mul_def]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : IsIntegral ℤ_[p] (W''.baseChange ℚ_[p]) := ⟨⟨W'', rfl⟩⟩
  obtain ⟨r, hr⟩ := r_integral_of_u_integral h_loc_22387 h_loc_20915
  obtain ⟨s, hs⟩ := s_integral_of_u_integral h_loc_22387 h_loc_20915
  obtain ⟨t, ht⟩ := t_integral_of_u_integral h_loc_22387 h_loc_20915
  have h_loc_18551 : W'' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W := by
    refine WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    beta_reduce
    rw [← map_variableChange]
    refine h_loc_22387.symm.trans ?_
    congr 1
    ext
    · rw [← h_loc_20915]
      simp [VariableChange.map]
    all_goals simp [VariableChange.map, hr, hs, ht]
  have h_loc_8922 : padic_curve_relation W W'' := ⟨r, s, t, h_loc_18551⟩
  have h_ne_zero_249 : W.Δ = W''.Δ := by simp [h_loc_18551, variableChange_Δ]
  by_cases hp : (p : ℤ_[p]) ∣ v
  · refine absurd ?_ (hT p W W'' κ h_loc_8922 hW).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h_loc_16231]
    · simpa using hp.mul_right W'.a₁
    all_goals exact (pow_dvd_pow_of_dvd hp _).mul_right _
  · obtain ⟨w, hw⟩ : IsUnit v :=
      PadicInt.isUnit_iff.mpr (le_antisymm v.norm_le_one
        (not_lt.mp fun h => hp ((PadicInt.norm_lt_one_iff_dvd v).mp h)))
    have aev_102 : W'' = unit_variable_change w • W' := by
      ext <;> simp [unit_variable_change, h_loc_16231, hw, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
    refine ⟨(hT p W W'' κ h_loc_8922 hW).1 κ' (aev_102 ▸ reduction_type_unit_smul W' w κ' hW'), ?_⟩
    have hw0 : (w : ℤ_[p]).valuation = 0 := by
      have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
      rw [Units.mul_inv, PadicInt.valuation_one] at h
      omega
    rw [h_ne_zero_249, aev_102, variableChange_Δ]
    simp only [unit_variable_change, inv_inv]
    rw [PadicInt.valuation_mul (pow_ne_zero _ w.ne_zero) hΔ, PadicInt.valuation_pow, hw0]
    simp

theorem prime_reduction_invariance : weierstrass_reduction_condition_2 := by
  intro hT p _ E hE W W' κ κ' ⟨C, hC⟩ ⟨C', hC'⟩ hW hW'
  have hD : (C' * C⁻¹) • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    rw [← hC, mul_smul, inv_smul_smul, hC']
  have hΔ : ∀ {V : WeierstrassCurve ℤ_[p]} {B : VariableChange ℚ_[p]},
      B • E = V.baseChange ℚ_[p] → V.Δ ≠ 0 := by
    intro V B hB h0
    have h := congr_arg WeierstrassCurve.Δ hB
    simp [WeierstrassCurve.baseChange, variableChange_Δ, map_Δ, h0, hE] at h
  set D := C' * C⁻¹ with h_le_1179
  rcases le_or_gt ‖(D.u : ℚ_[p])‖ 1 with hu | hu
  · exact reduction_type_change hT D hD hu (hΔ hC') hW hW'
  · have hu' : ‖(D⁻¹.u : ℚ_[p])‖ ≤ 1 := by
      change ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have h := reduction_type_change hT D⁻¹ (by rw [← hD, inv_smul_smul]) hu' (hΔ hC) hW' hW
    exact ⟨h.1.symm, h.2.symm⟩

end Corollaries_1.ConductorCount_1
