import P.FinitePlaceNatCastLeOne_M62437

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace bounded_bad_places_discriminant

theorem finrank_mul_le_div_of_tower (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {x y : ℝ}
    (h : finrank ℚ E * x ≤ y) : finrank ℚ F * x ≤ y / finrank F E := by
  have hE := finrank_mul_finrank ℚ F E
  have hpos : 0 < finrank F E := Nat.pos_of_mul_pos_left (hE ▸ finrank_pos (R := ℚ) (M := E))
  rw [le_div_iff₀ (Nat.cast_pos.2 hpos), mul_right_comm, ← Nat.cast_mul, hE]
  exact h

end bounded_bad_places_discriminant

theorem number_field_integrality_30 : integral_extension_bound_condition := by
  intro hD hH hP hF d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨B, hB, hH⟩ := hH n (by omega)
  refine ⟨(n + 1) * (Real.log (2 * n : ℕ) + (B + n * Real.log 2)), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Real.exp ((n + 1) * (|M| + B))) one_lt_two
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (n + 1) ^ (n + 1) + 2 ^ j := ⟨_, rfl⟩
  have hN₀ : 0 < N := by rw [hN]; positivity
  obtain ⟨F, _, _, u, hu, hr, hdisc⟩ := hF (n + 1) N n.succ_pos hN₀
  have hsub : u ^ (n + 1) - (n + 1) ^ (n + 1) = 2 ^ j := by
    rw [hu, hN]
    push_cast
    ring
  have hint : IsIntegral ℤ u := IsIntegral.of_pow n.succ_pos (hu ▸ isIntegral_natCast N)
  obtain ⟨E, _, _, _, α, hα, height_bound_prod⟩ := (hD n F u hn).2.2.2
    (by rw [← sub_ne_zero, hsub]; exact pow_ne_zero _ two_ne_zero)
  obtain ⟨hfin, hsum⟩ := hP n F u (2 * n) hn (by omega) hint fun w hw => by
    rw [hsub]
    exact finite_place_mul_two_pow_eq_one w n j hw
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N / (n + 1) := ⟨_, rfl⟩
  have hd₀ : (0 : ℝ) < n + 1 := by positivity
  have hL₁ : |M| + B ≤ L := by
    rw [hL, le_div_iff₀' hd₀, Real.le_log_iff_exp_le (Nat.cast_pos.2 hN₀), hN]
    push_cast
    exact hj.le.trans (le_add_of_nonneg_left (by positivity))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp L ^ (n + 1) = N := by
    rw [← Real.exp_nat_mul, hL, Nat.cast_succ, mul_div_cancel₀ _ hd₀.ne', Real.exp_log (Nat.cast_pos.2 hN₀)]
  have hM := abs_nonneg M
  have h_le_2133 := bounded_bad_places_discriminant.finrank_mul_le_div_of_tower F E <| hH E _ α (Real.exp L) hint.algebraMap height_bound_prod
    (by linarith [Real.add_one_le_exp L]) fun v => by
      refine (pow_le_pow_iff_left₀ (Real.exp_pos L).le (apply_nonneg v _) n.succ_ne_zero).1 (le_of_eq ?_)
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, ← map_pow, ← map_pow, hu, map_natCast, v.map_natCast]
  rw [Real.log_exp] at h_le_2133
  rw [Nat.cast_succ, add_sub_cancel_right, ← hL] at hdisc
  have hr₁ : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hr₂ : (finrank ℚ F : ℝ) ≤ n + 1 := by exact_mod_cast hr
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have exh_100 : 0 ≤ Real.log (2 * n : ℕ) := Real.log_natCast_nonneg _
  have h_mem_588 : 0 ≤ B + n * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  have hei_109 : |M| ≤ n * L - B := by nlinarith
  refine ⟨F, E, _, inferInstance, _, inferInstance, inferInstance, theta_coordinate_products n u, α, hr, hα,
    by rw [map_101, height_bound_prod], hfin, ?_, hsum.trans ?_, hdisc.trans ?_⟩
  · exact (le_abs_self M).trans (hei_109.trans ((le_mul_of_one_le_left (hM.trans hei_109) hr₁).trans h_le_2133))
  · exact mul_le_mul hr₂ (le_add_of_nonneg_right h_mem_588) exh_100 hd₀.le
  · have := mul_le_mul hr₂ (le_add_of_nonneg_left exh_100) h_mem_588 hd₀.le
    linarith

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
