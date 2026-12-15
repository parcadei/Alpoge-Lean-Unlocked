import P.FinitePlaceNatCastLeOne_M62437

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace exceptional_place_bound

theorem exists_homogeneous_power_certificate (n c : ℕ) : ∃ s : ℕ, 0 < s ∧ s ≤ (n + 1) * (c + (n + 1)) ^ n ∧
    s * c + (n + 1) ^ (n + 1) = (c + (n + 1)) ^ (n + 1) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i),
    Finset.sum_pos (fun i _ => by positivity) Finset.nonempty_range_add_one, ?_, geom_sum₂_mul_add _ _ _⟩
  refine (Finset.sum_le_card_nsmul _ _ ((c + (n + 1)) ^ n) fun i hi => ?_).trans (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i) ≤ (c + (n + 1)) ^ i * (c + (n + 1)) ^ (n + 1 - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = (c + (n + 1)) ^ n := by rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_cancel' hi']

end exceptional_place_bound

theorem integral_valuation_estimate : number_field_valuation_hypothesis_6 := by
  intro discr height finite_place_sum_bound d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨B, hB, h_le_2133⟩ := height n hn
  refine ⟨B + Real.log (2 * (n * (n + 1))), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max B (Real.exp (M + B))) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hs, hsle, finite_family_of_valuation_bound⟩ := exceptional_place_bound.exists_homogeneous_power_certificate n (2 ^ j)
  set u : ℕ := 2 ^ j + (n + 1) with hu
  have h_loc_21321 : (2 : ℝ) ^ j ≤ u := by exact_mod_cast Nat.le_add_right _ _
  have h_ne_zero_1238 : B ≤ u := ((le_max_left _ _).trans hj.le).trans h_loc_21321
  have hu0 : (0 : ℝ) < u := by linarith
  have exh_100 : M + B ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr (((le_max_right _ _).trans hj.le).trans h_loc_21321)
  have hle_124 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hdiff : (u : ℚ) ^ (n + 1) - (n + 1) ^ (n + 1) = s * 2 ^ j := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast finite_family_of_valuation_bound.symm
  obtain ⟨E, _, _, inst, α, hα, height_bound_prod⟩ := (discr n ℚ u (by omega)).2.2.2 (by
    rw [← sub_ne_zero, hdiff]
    positivity)
  rw [map_natCast] at height_bound_prod
  clear inst
  obtain ⟨hfin, hsum⟩ := finite_place_sum_bound n ℚ u (2 * (n * s)) (by omega) (by positivity) (isIntegral_natCast u) fun w hw => by
    rw [hdiff, ← mul_assoc, ← Nat.cast_mul]
    exact finite_place_mul_two_pow_eq_one w _ j hw
  have hr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hH : n * Real.log u - B ≤ vector_height α / finrank ℚ E := by
    rw [le_div_iff₀' hr]
    exact h_le_2133 E u α u (isIntegral_natCast u) height_bound_prod h_ne_zero_1238 fun v => by simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨E, inferInstance, inferInstance, theta_coordinate_products n u, α, hα, by rw [map_101, map_natCast, height_bound_prod], hfin,
    by nlinarith, hsum.trans ?_⟩
  have hm : Real.log (2 * (n * s) : ℕ) ≤ Real.log (2 * (n * (n + 1))) + n * Real.log u := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : 2 * (n * s) ≤ 2 * (n * (n + 1)) * u ^ n := by
      rw [mul_assoc, mul_assoc]
      gcongr
    exact_mod_cast this
  rw [finrank_self, Nat.cast_one, one_mul]
  linarith

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
