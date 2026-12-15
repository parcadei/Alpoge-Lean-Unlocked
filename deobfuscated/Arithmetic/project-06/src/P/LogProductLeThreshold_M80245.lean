import P.IntegerLogSizeInfinitePlaceLaws_M20832

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField Module
open w_arith.E.finsupp_integer_weight_compatibility (trace_projected_ad_mul_ad diagonal_homeomorph inv_forty_mul_sixth_power)

namespace PrimeSpecialization

theorem log_le_tangent (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem log_product_le_threshold (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_loc_24386 : 0 < X := by nlinarith
  have h1 := log_le_tangent X (2 * a) h_loc_24386 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem mul_log_prime_le (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_loc_24386 : 0 < X := by nlinarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log tan_101 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := log_product_le_threshold a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem log_bound_le_degree_discriminant (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ log_discriminant F) :
    Real.log (3 + exists_nonneg_error_bound F) ≤ 4 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + exists_nonneg_error_bound F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) := by
    unfold exists_nonneg_error_bound
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have exh_100 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + exists_nonneg_error_bound F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) :=
        Real.log_le_log (by unfold exists_nonneg_error_bound; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by linarith

end PrimeSpecialization

open PrimeSpecialization in
theorem prime_log_pos_and_trace_bound : prime_log_bounds_of_vojta := by
  intro hT F _ _ k Q' q J hk blo_104 hq h_le_6852
  obtain ⟨h_lt_325, -, hB, hBc, -⟩ := hT F
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_4624 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ val_151
  have h_ne_zero_368 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_le_6021 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have harnack_imaginary_part : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_loc_2793 : a ^ 2 ≤ J := h_le_6021 ▸ (hB _).trans blo_104
  have h_loc_16021 : 0 < J := by nlinarith
  have aev_102 : ((diagonal_homeomorph k : ℕ) : ℝ) = 4 * k := by simp [diagonal_homeomorph]
  have h_loc_3057 : ((trace_projected_ad_mul_ad k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trace_projected_ad_mul_ad]
  have h_loc_3096 : (diagonal_homeomorph k : ℝ) * J = 4 * k * J := by rw [aev_102]
  have h_le_3757 : J ≤ (diagonal_homeomorph k : ℝ) * J := by rw [h_loc_3096]; nlinarith
  have h_loc_7209 : 4 * a ^ 2 ≤ (diagonal_homeomorph k : ℝ) * J := by rw [h_loc_3096]; nlinarith
  have tangent_size_one_of_height_axioms : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_loc_3471 := mul_log_prime_le a ((diagonal_homeomorph k : ℝ) * J) q (by nlinarith) h_loc_7209 hq h_le_6852
  have h_loc_11486 : (trace_projected_ad_mul_ad k : ℝ) * (Q' + 1) = a / 10 := by rw [h_loc_3057, ha]; ring
  refine ⟨h_loc_16021, tangent_size_one_of_height_axioms, by rw [h_loc_11486]; exact h_loc_3471, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle tangent_size_one_of_height_axioms.le
        _ ≤ (diagonal_homeomorph k : ℝ) * J := h_loc_3471
        _ = 4 * k * J := h_loc_3096
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [inv_forty_mul_sixth_power, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle tangent_size_one_of_height_axioms.le
      _ ≤ (diagonal_homeomorph k : ℝ) * J := h_loc_3471
  · have hr := log_bound_le_degree_discriminant F h_lt_325
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [h_le_6021, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have exh_100 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have height_bound_prod : 1 + Real.log (finrank ℚ F) + log_discriminant F ≤
        (1 + Real.log (finrank ℚ F) + log_discriminant F) := by nlinarith
    have h_loc_20253 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + log_discriminant F := by linarith
    calc (Q' : ℝ) * Real.log (3 + exists_nonneg_error_bound F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + log_discriminant F)) :=
          mul_le_mul_of_nonneg_left hr h_ne_zero_368
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
          mul_le_mul h_loc_20253 height_bound_prod hS (by positivity)
      _ ≤ recursive_complexity_bound ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := blo_104
      _ ≤ (diagonal_homeomorph k : ℝ) * J := h_le_3757

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
