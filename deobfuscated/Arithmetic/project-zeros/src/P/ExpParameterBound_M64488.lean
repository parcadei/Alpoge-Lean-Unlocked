module

public import P.RootAbsLeOfCoeffBound_M29811

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates

theorem exp_parameter_bound {k : ℕ} (hk : 1 ≤ k) {c ideal_variable_locus : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (polynomial_criterion_of_level_bounds : t = s ^ 2)
    (hs1 : 1 ≤ s) (galois_compatibility_of_surjective_hom : (k : ℝ) ≤ s) (h_loc_7234 : 100 ≤ Θ) (hM1 : 1 ≤ M) (h_le_5179 : C ≤ Θ ^ ideal_variable_locus)
    (h_arg_1919 : 10 ^ 8 * Θ ^ (ideal_variable_locus + 3) ≤ Θ ^ c) (h_arg_6413 : 10 ^ 8 * Θ ^ (ideal_variable_locus + 5) ≤ Θ ^ c) (h_mem_1543 : (k : ℝ) ≤ T)
    (h_loc_3903 : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (harnack_imaginary_part : 1 ≤ a)
    (polynomial_differentiation : a ≤ 2) (hle_101 : 1 ≤ H) (h_le_1965 : Real.log (2 * H) ≤ 2 * Θ)
    (h_loc_15566 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have first_period_eq : (0 : ℝ) ≤ M := by linarith
  have h_loc_15991 := Real.sqrt_nonneg M
  have h_loc_10984 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt first_period_eq
  have h_loc_3530 : Real.sqrt M ≤ M := sqrt_le_self_of_one_le hM1
  have h_le_4589 : 0 ≤ Θ ^ ideal_variable_locus := pow_nonneg h_le_3767.le _
  have h_le_221 : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have h_lt_505 : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have projection_relations_vanish : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have h_le_555 : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) h_mem_1543
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h_le_555
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have ist_101 : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have ite_101 := mul_le_mul ist_101 hlk h_le_555 (sq_nonneg _)
      have ite_102 := mul_le_mul_of_nonneg_left ite_101 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul h_le_5179 hy hy0 h_le_4589
    have split_variable_equiv : Θ ^ ideal_variable_locus * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (ideal_variable_locus + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ ideal_variable_locus * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [h_loc_10984, ← pow_add]
    have h_le_8493 := mul_le_mul_of_nonneg_right h_arg_6413 h_le_221
    have h_loc_18914 := mul_nonneg (pow_nonneg h_le_3767.le (ideal_variable_locus + 5)) h_le_221
    have assemble_modular_levels : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [assemble_modular_levels, projection_relations_vanish]
    linarith only [hC, split_variable_equiv, h_le_8493, h_loc_18914]
  · have h_loc_12445 : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have h_loc_4416 : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have exh_100 : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have h_loc_5194 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have level_ne_one : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have h_loc_23798 : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have ist_101 : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have ite_102 := mul_le_mul_of_nonneg_right h_loc_15566 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) h_loc_23798
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [polynomial_criterion_of_level_bounds, ← pow_mul, Real.log_pow]
        norm_num
      have spe_100 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hlo_200 : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg h_loc_12445
      have := Real.log_nonneg h_loc_4416
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [exh_100]
      exact mul_nonneg (by positivity) hlo_200
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [exh_100]
      have ist_101 : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have ite_101 := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) ist_101 hlo_200 hc1
      linarith
    have hC := mul_le_mul h_le_5179 hy hy0 h_le_4589
    have ite_102 : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have fou_104 := mul_le_mul galois_compatibility_of_surjective_hom h_loc_3530 h_loc_15991 (by linarith)
    have c1 : 0 ≤ Θ ^ ideal_variable_locus * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg h_le_4589 hc1
    have derivation_coordinate_eq_sum := mul_le_mul_of_nonneg_left ite_102 c1
    have e1 : Θ ^ ideal_variable_locus * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (ideal_variable_locus + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (ideal_variable_locus + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg h_le_3767.le (ideal_variable_locus + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have deriv_eq_sub_base_value := mul_le_mul_of_nonneg_left fou_104 c2
    have e2 : 2898 * Θ ^ (ideal_variable_locus + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (ideal_variable_locus + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← polynomial_criterion_of_level_bounds]; ring]
      ring
    have h_mem_2364 := mul_le_mul_of_nonneg_right h_arg_1919 h_le_221
    have hn3 := mul_nonneg (pow_nonneg h_le_3767.le (ideal_variable_locus + 3)) h_le_221
    have assemble_modular_levels : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have leibniz_defect_le_1 : Θ ^ ideal_variable_locus * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ ideal_variable_locus * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [assemble_modular_levels, projection_relations_vanish]
    linarith only [hC, leibniz_defect_le_1, derivation_coordinate_eq_sum, e1, deriv_eq_sub_base_value, e2, h_mem_2364, hn3]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates
