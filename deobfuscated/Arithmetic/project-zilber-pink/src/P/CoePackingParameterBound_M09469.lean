import P.LiftWittPolynomials_M08444

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open w_arith.E.finsupp_integer_weight_compatibility (packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad level_operator_weight transform_filtered_polynomial IsRelativeDerivation_1 triple_packing_mul_cube inv_forty_mul_sixth_power diagonal_homeomorph)

private theorem coe_packing_parameter_bound (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold packing_parameter_bound_1
  push_cast
  ring

private theorem ceil_packing_parameter_mul_le {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(packing_parameter_bound_1 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [coe_packing_parameter_bound]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem relative_derivation_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : IsRelativeDerivation_1 n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_packing_parameter_mul_le (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold IsRelativeDerivation_1
  linarith

private theorem level_weight_mul_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_ne_zero_669 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : level_operator_weight n k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ transform_filtered_polynomial k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlo_118 : (0 : ℝ) < (packing_parameter_bound_1 n k : ℝ) := by rw [coe_packing_parameter_bound]; positivity
  have hr0 : (0 : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * γ i := mul_nonneg hlo_118.le h_ne_zero_669
  have hD1 : (IsRelativeDerivation_1 n k γ i : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold IsRelativeDerivation_1
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have analytic_norm_bound_eq : (IsRelativeDerivation_1 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast relative_derivation_le hk hn hγ
  have hA : 1 / (packing_parameter_bound_1 n k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (packing_parameter_bound_1 n k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ)
        ≤ 1 / (packing_parameter_bound_1 n k : ℝ) * ((packing_parameter_bound_1 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [coe_packing_parameter_bound]
          field_simp
  have hB : inv_forty_mul_sixth_power k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ inv_forty_mul_sixth_power k := by unfold inv_forty_mul_sixth_power; positivity
    calc inv_forty_mul_sixth_power k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ inv_forty_mul_sixth_power k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left analytic_norm_bound_eq hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold inv_forty_mul_sixth_power
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (diagonal_homeomorph k : ℝ) := by unfold diagonal_homeomorph; push_cast; positivity
  unfold level_operator_weight transform_filtered_polynomial
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (diagonal_homeomorph k : ℝ) - (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * (IsRelativeDerivation_1 n k γ i : ℝ)) / (diagonal_homeomorph k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem polynomial_filtration_condition_holds_2 : packing_parameter_and_degree_bounds := by
  intro ι n s k τ γ g hn hnk hτ h_le_1456
  have hk : 1 ≤ k := by omega
  have matrix_comparison_of_local_data : 0 < k := by omega
  have e : triple_packing_mul_cube n k = 12 * ((n + 1) * k ^ 5) := by unfold triple_packing_mul_cube packing_parameter_bound_1; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold exists_integral_lift_of_integer
    apply Nat.ceil_le.2
    rw [coe_packing_parameter_bound]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, h_ne_zero_669, hγ⟩ := h_le_1456 i hi
    refine ⟨?_, ?_, level_weight_mul_le hk hnk h_ne_zero_669 hγ⟩
    · unfold IsRelativeDerivation_1
      push_cast
      linarith [Nat.le_ceil ((packing_parameter_bound_1 n k : ℝ) * γ i)]
    · have hc := ceil_packing_parameter_mul_le (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
      rw [e]
      unfold IsRelativeDerivation_1
      linarith
  · have evr_100 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have blm_100 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
    have def_100 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
    rw [e]
    unfold trace_projected_ad_mul_ad
    linarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
