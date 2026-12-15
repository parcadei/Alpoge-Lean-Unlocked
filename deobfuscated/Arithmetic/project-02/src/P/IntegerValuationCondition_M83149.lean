import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem integer_valuation_condition : valuation_comparison_condition_14 := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.rank_preserving_evaluation_bound F).rec_101 hP
  have h_loc_8439 : (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction ≠ 0 := (Q.rank_preserving_evaluation_bound F).homogeneous_reduction_ne_zero hP
  obtain ⟨z, h_arg_1171⟩ : ∃ z, z = (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction := ⟨_, rfl⟩
  rw [← h_arg_1171] at hz h_loc_8439
  have h_loc_12020 : ∀ a : F, a ∈ (Q.rank_preserving_evaluation_bound F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have h_ne_151 : ∀ a : F, a ≠ 0 → (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le a = 0 → Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.rank_preserving_evaluation_bound F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.rank_preserving_evaluation_bound F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.rank_preserving_evaluation_bound F).valuation_exponent_inv_3 hM ha]; omega))
    have g1 := ((hR k E Q _).mp (h_loc_12020 a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (h_loc_12020 _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.valuation_exponent_inv_3 hM ha'] at g2
    omega
  have h_loc_8389 : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E z) := by
    have h1 : z ∈ (Q.rank_preserving_evaluation_bound F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (h_loc_12020 z h1)).resolve_left ((map_ne_zero _).mpr h_loc_8439)
  have hfu : f = z ^ ((Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le f) * (f * z ^ (-(Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ h_loc_8439, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ h_loc_8439)
  have polynomial_bound_of_arithmetic_point : (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le (f * z ^ (-(Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ h_loc_8439), (Q.rank_preserving_evaluation_bound F).valuation_exponent_zpow_1 hM h_loc_8439, hz]
    ring
  have h_loc_1940 := h_ne_151 _ hu0 polynomial_bound_of_arithmetic_point
  unfold Place_1.exists_integral_tuple_nonvanishing
  rw [← h_arg_1171, Int.toNat_of_nonneg h_loc_8389]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr h_loc_8439)) ((map_ne_zero _).mpr hu0),
    Q.valuation_exponent_zpow_1 hM ((map_ne_zero _).mpr h_loc_8439), h_loc_1940]
  ring

end w_arith.IntermediateFieldIndependence_2
