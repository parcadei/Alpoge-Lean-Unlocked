module

public import P.LogCeilPowLe_M71816

@[expose] public section

noncomputable section

open Filter Real ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics.NaturalScaleBounds

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics.LogInequality

theorem elliptic_relation_descent (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := pow_ceil_logb_le (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have projection_eq_of_bracket_eq_zero : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have bracket_quadratic_form_le : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG bracket_quadratic_form_le (mul_nonneg p1 (by positivity))
  have mul_vec_eq_zero_of_det_ne_zero : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have determinant_product_equations_of_pos : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul mul_vec_eq_zero_of_det_ne_zero (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have valuation_bound_polynomial_eval : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := determinant_product_equations_of_pos
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC valuation_bound_polynomial_eval
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem quadratic_log_growth_bound (A c₀ SubspaceDivisorData x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (h_loc_13741 : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (period_coordinates_2 : 1 * log x ^ 3 ≤ x) (h_loc_15676 : 100 * log (max SubspaceDivisorData 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max SubspaceDivisorData 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have h_le_5598 : (4 : ℝ) ≤ max SubspaceDivisorData 4 := le_max_right _ _
  have h_le_912 : 0 < log (max SubspaceDivisorData 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have h_loc_12930 : 1 ≤ max SubspaceDivisorData 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le h_loc_12930 (one_le_pow₀ hS)
  have pol_110 : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := log_ceil_pow_le _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have h_le_4916 := log_nat_ceil_nonneg _ hy1
  have polynomial_relation_iff : log (⌈max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max SubspaceDivisorData 4) + 30 * c₀ * log x := by
    have := log_ceil_pow_le _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := ceil_mul_logb_add_le (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with h_arg_11927
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg pol_110 h_le_4916 (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max SubspaceDivisorData 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max SubspaceDivisorData 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have h_loc_20628 : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max SubspaceDivisorData 4) + 1) * n ≤ (100 * log (max SubspaceDivisorData 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn h_loc_20628) (by linarith)
  have hx2 : (100 * log (max SubspaceDivisorData 4) + 2) * x ≤ (100 * log (max SubspaceDivisorData 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max SubspaceDivisorData 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right h_loc_15676 (by positivity)
  have spe_100 : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem scale_estimate_of_bounds (B c₀ x h_loc_8211 : ℝ) (k : ℕ) (hx : 2 ≤ x) (h_loc_10063 : h_loc_8211 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * h_loc_8211 + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by positivity
  have h1 : h_loc_8211 ≤ |B| * log x := le_trans h_loc_10063 (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h_loc_12207 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * h_loc_8211 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 matrix_comparison_of_local_data
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_loc_12207
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem log_error_le_rpow (B c₀ x lie_hom_of_commutator : ℝ) (hx : 1 ≤ x) (hlh : lie_hom_of_commutator ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * lie_hom_of_commutator + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : lie_hom_of_commutator ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem log_index_estimate (B x h_loc_8211 lie_hom_of_commutator h_le_7708 : ℝ) (differential_coefficient_eval relation_idempotent_presentation k : ℕ) (hx : 2 ≤ x) (h_loc_10063 : h_loc_8211 ≤ B * log x)
    (hlh : lie_hom_of_commutator ≤ B * log x) (h_loc_4601 : h_le_7708 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (blo_104 : 2 * ((relation_idempotent_presentation : ℝ) * ((differential_coefficient_eval : ℝ) + 2)) * |B| * log x ≤ x) :
    k * h_loc_8211 + relation_idempotent_presentation * (lie_hom_of_commutator + (differential_coefficient_eval + 1) * h_le_7708) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by positivity
  have h_loc_16021 : (0 : ℝ) ≤ relation_idempotent_presentation := by positivity
  have h_ne_zero_368 : (0 : ℝ) ≤ (differential_coefficient_eval : ℝ) + 1 := by positivity
  have h_loc_12207 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * h_loc_8211 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ h_loc_10063) matrix_comparison_of_local_data
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_loc_12207
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : lie_hom_of_commutator + (differential_coefficient_eval + 1) * h_le_7708 ≤ |B| * log x + (differential_coefficient_eval + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ h_loc_4601) h_ne_zero_368)
  have abv_100 : (relation_idempotent_presentation : ℝ) * (lie_hom_of_commutator + (differential_coefficient_eval + 1) * h_le_7708) ≤ relation_idempotent_presentation * (|B| * log x + (differential_coefficient_eval + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 h_loc_16021
  nlinarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics.LogInequality
