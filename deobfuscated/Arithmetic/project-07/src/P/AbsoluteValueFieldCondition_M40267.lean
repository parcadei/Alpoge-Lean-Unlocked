module
public import P.PadicCoordinateEval_M99718

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

theorem absolute_value_field_condition_2 : place_bound_property := by
  intro F _ _ w a b x y hE hx hy hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : (3 * x ^ 2 + a) / 2 ≠ 0 := div_ne_zero hd h2
  have h_loc_22218 : ∀ u v : F, w (u - v) ≤ w u + w v := fun u v => by
    simpa [sub_eq_add_neg] using w.add_le u (-v)
  refine ⟨fun μ hA hB hC => ?_, fun hna abv_100 ha hb hx1 hΔ => ?_⟩
  · have hμ : 0 ≤ μ := (w.nonneg _).trans hA
    have e1 : 3 * x = (3 * x ^ 2 + a) / 2 / y * (3 * x * y / ((3 * x ^ 2 + a) / 2)) := by
      field_simp
    have e2 : 3 * y = 3 * x * (y / x) := by field_simp
    have spe_100 : 3 * a = 2 * (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) - (3 * x) ^ 2 := by
      field_simp
      ring
    have finite_prime_condition_of_max_valuation_diff : 27 * b = 3 * (3 * y) ^ 2 - (3 * x) ^ 3 - 3 * (3 * a) * (3 * x) := by
      linear_combination -27 * hE
    have tez_100 : w (3 * x) ≤ μ ^ 2 := by
      rw [e1, map_mul, show μ ^ 2 = μ * μ by ring]
      exact mul_le_mul hB hC (w.nonneg _) hμ
    have coordinate_exponent_2 : w (3 * y) ≤ μ ^ 3 := by
      rw [e2, map_mul, show μ ^ 3 = μ ^ 2 * μ by ring]
      exact mul_le_mul tez_100 hA (w.nonneg _) (by positivity)
    have auxiliary_coordinate_polynomial : w (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) ≤ μ ^ 4 := by
      rw [map_mul, map_mul, show μ ^ 4 = μ ^ 2 * μ * μ by ring]
      exact mul_le_mul (mul_le_mul tez_100 hA (w.nonneg _) (by positivity)) hB (w.nonneg _) (by positivity)
    have h_le_8115 : w ((3 * x) ^ 2) ≤ μ ^ 4 := by
      rw [map_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) tez_100 2
    have h_le_2930 : w ((3 * x) ^ 3) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) tez_100 3
    have h_le_19 : w ((3 * y) ^ 2) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 3) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) coordinate_exponent_2 2
    have h_loc_15217 : w (2 : F) ≤ 2 := by
      have := w.add_le (1 : F) 1
      rw [one_add_one_eq_two, map_one] at this
      linarith
    have h_loc_16128 : w (3 : F) ≤ 3 := by
      have := w.add_le (2 : F) 1
      rw [show (2 : F) + 1 = 3 by norm_num, map_one] at this
      linarith
    have weight_add : w (3 * a) ≤ 3 * μ ^ 4 := by
      rw [spe_100]
      refine (h_loc_22218 _ _).trans ?_
      rw [map_mul]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
    have h_le_6139 : 0 ≤ μ ^ 4 := by positivity
    have h_le_8774 : 0 ≤ μ ^ 2 := by positivity
    refine ⟨⟨by push_cast; linarith, fun _ => tez_100⟩, ⟨by push_cast; exact weight_add, fun hna => ?_⟩, ⟨?_, fun hna => ?_⟩⟩
    · have twm_100 : w (2 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
      rw [spe_100, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
      · rwa [map_neg_eq_map]
    · have matrix_submodule_bound_combined : w (3 * (3 * a) * (3 * x)) ≤ 3 * (3 * μ ^ 4) * μ ^ 2 := by
        rw [map_mul, map_mul]
        exact mul_le_mul (mul_le_mul h_loc_16128 weight_add (w.nonneg _) (by norm_num)) tez_100 (w.nonneg _) (by positivity)
      have t1 : w (3 * (3 * y) ^ 2) ≤ 3 * μ ^ 6 := by
        rw [map_mul]
        exact mul_le_mul h_loc_16128 h_le_19 (w.nonneg _) (by norm_num)
      rw [finite_prime_condition_of_max_valuation_diff]
      push_cast
      have s1 := h_loc_22218 (3 * (3 * y) ^ 2 - (3 * x) ^ 3) (3 * (3 * a) * (3 * x))
      have s2 := h_loc_22218 (3 * (3 * y) ^ 2) ((3 * x) ^ 3)
      linarith
    · have analytic_tensor_entry : w (3 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 3)
      have h_le_666 : w (3 * a) ≤ μ ^ 4 := by
        rw [spe_100, sub_eq_add_neg]
        have twm_100 : w (2 : F) ≤ 1 := by
          exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
        · rwa [map_neg_eq_map]
      have hneg : ∀ u v : F, w (u - v) ≤ max (w u) (w v) := fun u v => by
        rw [sub_eq_add_neg, ← map_neg_eq_map w v]
        exact hna _ _
      rw [finite_prime_condition_of_max_valuation_diff]
      refine (hneg _ _).trans (max_le ((hneg _ _).trans (max_le ?_ h_le_2930)) ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (3 : F), w.nonneg ((3 * y) ^ 2)]
      · rw [map_mul, map_mul, show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (w.nonneg _) (w.nonneg _)) analytic_tensor_entry).trans
          (mul_le_mul h_le_666 tez_100 (w.nonneg _) (by positivity))
  · have hn : ∀ n : ℕ, w (n : F) ≤ 1 := fun n => hna.apply_natCast_le_one (by simp) (by simp)
    have log_height_add_le_of_finrank_le : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u + v) ≤ 1 := fun u v hu wed_100 =>
      (hna u v).trans (max_le hu wed_100)
    have hsub : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u - v) ≤ 1 := fun u v hu wed_100 => by
      rw [sub_eq_add_neg]
      exact log_height_add_le_of_finrank_le _ _ hu (by rwa [map_neg_eq_map])
    have hmul : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u * v) ≤ 1 := fun u v hu wed_100 => by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) hu).trans wed_100
    have ten_101 : ∀ (u : F) (k : ℕ), w u ≤ 1 → w (u ^ k) ≤ 1 := fun u k hu => by
      rw [map_pow]
      exact pow_le_one₀ (w.nonneg _) hu
    have polynomial_bound_by_sixth_power : w (3 : F) ≤ 1 := by exact_mod_cast hn 3
    have eight_mul_sq_le_add_three_cube : w (4 : F) ≤ 1 := by exact_mod_cast hn 4
    have triple_mul_le_cube : w (6 : F) ≤ 1 := by exact_mod_cast hn 6
    have h_le_1824 : w (9 : F) ≤ 1 := by exact_mod_cast hn 9
    have h_loc_9960 : w (18 : F) ≤ 1 := by exact_mod_cast hn 18
    have h_loc_5304 : w (27 : F) ≤ 1 := by exact_mod_cast hn 27
    have twm_100 : w (2 : F) = 1 := by
      have h2' : w (2 : F) ≤ 1 := by exact_mod_cast hn 2
      have h23 : w (2 : F) * w 3 = 1 := by
        rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, abv_100]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 : F)]
    have unit : ∀ u : F, w u < 1 → w (u + 1) = 1 := fun u hu => by
      have := IsNonarchimedean.add_eq_right_of_lt (f_neg := fun c => map_neg_eq_map w c)
        (h_lt := (show w u < w 1 by rwa [map_one])) (hna := hna)
      rwa [map_one] at this
    have hwy : w y ≤ 1 := by
      have h : w (y ^ 2) ≤ 1 := by
        rw [hE]
        exact log_height_add_le_of_finrank_le _ _ (log_height_add_le_of_finrank_le _ _ (ten_101 _ _ hx1) (hmul _ _ ha hx1)) hb
      rw [map_pow] at h
      nlinarith [w.nonneg y]
    have hwf : w (3 * x ^ 2 + a) ≤ 1 := log_height_add_le_of_finrank_le _ _ (hmul _ _ polynomial_bound_by_sixth_power (ten_101 _ _ hx1)) ha
    by_cases hy1 : w y = 1
    · refine Or.inl ⟨hy1, ?_⟩
      rcases hx1.lt_or_eq with hlt | heq
      · exact Or.inr (unit x hlt)
      · exact Or.inl heq
    · have hylt : w y < 1 := lt_of_le_of_ne hwy hy1
      have hf : w (3 * x ^ 2 + a) = 1 := by
        by_contra eva_108
        have hflt : w (3 * x ^ 2 + a) < 1 := lt_of_le_of_ne hwf eva_108
        have local_valuation_transfer_of_variable_family : 4 * a ^ 3 + 27 * b ^ 2 =
            (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) - (18 * a * x - 27 * b) * y ^ 2 := by
          linear_combination (18 * a * x - 27 * b) * hE
        have h_loc_11832 : w (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 :=
          hsub _ _ (log_height_add_le_of_finrank_le _ _ (hmul _ _ eight_mul_sq_le_add_three_cube (ten_101 _ _ ha)) (hmul _ _ (hmul _ _ triple_mul_le_cube ha) (ten_101 _ _ hx1)))
            (hmul _ _ (hmul _ _ h_le_1824 hb) hx1)
        have h_loc_24325 : w (18 * a * x - 27 * b) ≤ 1 :=
          hsub _ _ (hmul _ _ (hmul _ _ h_loc_9960 ha) hx1) (hmul _ _ h_loc_5304 hb)
        have hy2 : w (y ^ 2) < 1 := by
          rw [map_pow]
          nlinarith [w.nonneg y]
        have hlt : w (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
          rw [local_valuation_transfer_of_variable_family, sub_eq_add_neg]
          refine (hna _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) h_loc_11832).trans_lt hflt
          · rw [map_neg_eq_map, map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) h_loc_24325).trans_lt hy2
        linarith
      refine Or.inr ⟨?_, unit y hylt⟩
      rw [map_div₀, hf, twm_100, div_one]

end Corollaries_1.Integral
