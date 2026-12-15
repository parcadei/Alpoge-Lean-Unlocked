module

public import P.WeightedNormMulLe_M04716
public import P.LogAbsSubNegLe_M70207
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

set_option maxHeartbeats 800000 in
theorem sum_interval_error_le {R : ℕ} {Δ ε T c1 C1 δ : ℝ} (h_ne_zero_829 : 0 < Δ) (h_loc_7337 : Δ ≤ 1 / 4) (hε0 : 0 < ε)
    (h_loc_5674 : ε < 1 / 8) (hu0 : 1 ≤ 2 * ε * T) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hRT : (R : ℝ) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, 730 * Δ ^ 2 / c1 ^ 2 *
        ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
          ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1) ≤
      6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
        δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  have hT : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith
  have h_loc_3326 : ((R : ℝ) - 1) * Δ ≤ T := by
    have : ((R : ℝ) - 1) * Δ = R * Δ - Δ := by ring
    linarith
  have h_loc_23 : T / (2 * ε * T) = 1 / (2 * ε) := by
    field_simp
  have h_le_2112 : 2 * ε * T ≤ T / 4 := by
    have := mul_lt_mul_of_pos_right h_loc_5674 hT
    linarith
  have qua_113 := prime_matrix_vanishing (u0 := 2 * ε * T) (by linarith) h_ne_zero_829 hT.le h_loc_3326
  have hsq := sum_inverse_square_mesh_le (u0 := 2 * ε * T) (by linarith) h_ne_zero_829 R
  have lie_weight_generator := residue_polynomial_estimate h_ne_zero_829 R
  rw [integral_cutoff, h_loc_23] at qua_113
  set u0 := 2 * ε * T with h_arg_1210
  set M := 1 + 1 / (2 * ε) with h_arg_5284
  set l := Real.log M with h_arg_66
  set A := |C1| with h_arg_14139
  set L := Real.log (2 / ε) with h_loc_21268
  set p := Real.exp (-(ε * T)) with h_loc_5588
  clear_value u0 M l A L p
  have h_lt_837 : 0 < u0 := by linarith
  have hA : 0 ≤ A := by
    rw [h_arg_14139]
    exact abs_nonneg _
  have hinv : 4 < 1 / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_loc_17350 : 5 < M := by
    rw [h_arg_5284]
    linarith
  have h_lt_1269 : 0 < M := by linarith
  have level_ne_one : 1 ≤ l := by
    have : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) this
      _ = l := h_arg_66.symm
  have hL2 : L ≤ 2 * l := by
    have h1 : 2 / ε ≤ M ^ 2 := by
      have : 2 / ε = 4 * (1 / (2 * ε)) := by
        field_simp
        norm_num
      rw [this, h_arg_5284]
      nlinarith [sq_nonneg (1 / (2 * ε) - 1)]
    calc L = Real.log (2 / ε) := h_loc_21268
      _ ≤ Real.log (M ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * l := by
        rw [Real.log_pow, h_arg_66]
        push_cast
        ring
  have h_lt_325 : 0 ≤ L := by
    rw [h_loc_21268]
    exact Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have h_lt_598 : ε * L ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / ε by positivity)
    have h2 : ε * (2 / ε) = 2 := by field_simp
    rw [← h_loc_21268] at h1
    nlinarith
  have h_le_1485 : T ≤ u0 * M := by
    have : u0 * M = 2 * ε * T + T := by
      rw [h_arg_1210, h_arg_5284]
      field_simp
    rw [this]
    nlinarith
  have hp1 : p ≤ 1 := by
    rw [h_loc_5588]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : 0 < p := by
    rw [h_loc_5588]
    exact Real.exp_pos _
  have hxp : ε * T * p ≤ 1 := by
    have h1 := Real.add_one_le_exp (ε * T)
    have h2 : Real.exp (ε * T) * p = 1 := by
      rw [h_loc_5588, ← Real.exp_add]
      simp
    nlinarith
  have h_le_2969 : Δ ≤ 1 := by linarith
  have h_loc_5629 : ∀ r ∈ Finset.range R,
      730 * Δ ^ 2 / c1 ^ 2 * ((u0 / (u0 + r * Δ)) ^ 2 + ε * p * Real.exp (-((r : ℝ) * Δ / 2))) *
        (A * ((u0 + r * Δ) / 2 + L) + δ * T + 1) ≤
      730 / c1 ^ 2 * (A * u0 / 2 * (Δ * (u0 / (u0 + r * Δ))) +
        (A * L + δ * T + 1) * (Δ * (u0 / (u0 + r * Δ)) ^ 2) +
        (3 * A + δ + 1) * (Δ * Real.exp (-((r : ℝ) * Δ / 2)))) := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hr
    have h_le_8661 : (r : ℝ) * Δ + Δ ≤ T := by
      have := mul_le_mul_of_nonneg_right hr' h_ne_zero_829.le
      have h2 : ((r : ℝ) + 1) * Δ = r * Δ + Δ := by ring
      linarith
    have h_loc_24277 : 0 ≤ (r : ℝ) * Δ := by positivity
    set x := (r : ℝ) * Δ with h_arg_1444
    set b := u0 / (u0 + x) with h_arg_12842
    set q := Real.exp (-(x / 2)) with h_arg_1052
    have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by positivity
    have tan_101 : 0 ≤ q := (Real.exp_pos _).le
    have hbx : b ^ 2 * (u0 + x) = u0 * b := by
      have : u0 + x ≠ 0 := by positivity
      rw [h_arg_12842]
      field_simp
    clear_value x b q
    have hK0 : 0 ≤ A * ((u0 + x) / 2 + L) + δ * T + 1 := by
      have := mul_nonneg hA (show 0 ≤ (u0 + x) / 2 + L by linarith)
      have := mul_nonneg hδ hT.le
      linarith
    have h_loc_3842 : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1) ≤ 3 * A + δ + 1 := by
      have h1 : (u0 + x) / 2 ≤ T := by linarith
      have hεp : 0 ≤ ε * p := mul_nonneg hε0.le hp0.le
      have h2 : ε * p * ((u0 + x) / 2) ≤ 1 := by
        calc ε * p * ((u0 + x) / 2) ≤ ε * p * T := mul_le_mul_of_nonneg_left h1 hεp
          _ = ε * T * p := by ring
          _ ≤ 1 := hxp
      have h3 : ε * p * L ≤ 2 := by
        have : 0 ≤ ε * L := mul_nonneg hε0.le h_lt_325
        calc ε * p * L = p * (ε * L) := by ring
          _ ≤ 1 * (ε * L) := mul_le_mul_of_nonneg_right hp1 this
          _ ≤ 2 := by linarith
      have h4 : ε * p * (δ * T) ≤ δ := by
        calc ε * p * (δ * T) = δ * (ε * T * p) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hxp hδ
          _ = δ := by ring
      have h5 : ε * p ≤ 1 := by
        calc ε * p ≤ ε * 1 := mul_le_mul_of_nonneg_left hp1 hε0.le
          _ ≤ 1 := by linarith
      have abv_100 := mul_le_mul_of_nonneg_left h2 hA
      have h7 := mul_le_mul_of_nonneg_left h3 hA
      have : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)
          = A * (ε * p * ((u0 + x) / 2)) + A * (ε * p * L) + ε * p * (δ * T) + ε * p := by ring
      rw [this]
      linarith
    have int_109 : 0 ≤ (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1) :=
      mul_nonneg (by positivity) hK0
    have key : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
        A * u0 / 2 * (Δ * b) + (A * L + δ * T + 1) * (Δ * b ^ 2) + (3 * A + δ + 1) * (Δ * q) := by
      have h0 := mul_le_mul_of_nonneg_right h_le_2969 (mul_nonneg h_ne_zero_829.le int_109)
      have h1 : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
          Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by
        calc Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))
            = Δ * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by ring
          _ ≤ 1 * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := h0
          _ = _ := one_mul _
      have h2 : Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) =
          A * Δ / 2 * (b ^ 2 * (u0 + x)) + (A * L + δ * T + 1) * (Δ * b ^ 2) +
            Δ * q * (ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left h_loc_3842 (show 0 ≤ Δ * q by positivity)
      rw [hbx] at h2
      have h4 : A * Δ / 2 * (u0 * b) = A * u0 / 2 * (Δ * b) := by ring
      have h5 : Δ * q * (3 * A + δ + 1) = (3 * A + δ + 1) * (Δ * q) := by ring
      linarith
    calc 730 * Δ ^ 2 / c1 ^ 2 * (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)
        = 730 / c1 ^ 2 * (Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
  have hsum := Finset.sum_le_sum h_loc_5629
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  refine hsum.trans ?_
  have hc : 0 ≤ 730 / c1 ^ 2 := by positivity
  rw [show 6570 / c1 ^ 2 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0) =
    730 / c1 ^ 2 * (9 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  have nor_101 : 0 ≤ A * L + δ * T + 1 := by
    have := mul_nonneg hA h_lt_325
    have := mul_nonneg hδ hT.le
    linarith
  have hc3 : 0 ≤ 3 * A + δ + 1 := by linarith
  have t1 := mul_le_mul_of_nonneg_left qua_113 (show 0 ≤ A * u0 / 2 by positivity)
  have t2 := mul_le_mul_of_nonneg_left hsq nor_101
  have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_left lie_weight_generator hc3
  rw [Finset.mul_sum] at t1 t2 matrix_submodule_bound_combined
  refine le_trans (add_le_add (add_le_add t1 t2) matrix_submodule_bound_combined) ?_
  have hlo_200 : 0 ≤ l := by linarith
  have hul : u0 ≤ u0 * l := le_mul_of_one_le_right h_lt_837.le level_ne_one
  have hs1 : Δ + u0 * l ≤ 5 / 4 * (u0 * l) := by linarith
  have u1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ A * u0 / 2 by positivity)
  have h_loc_18930 : A * L ≤ A * (2 * l) := mul_le_mul_of_nonneg_left hL2 hA
  have h_mem_2306 : δ * T ≤ δ * (u0 * M) := mul_le_mul_of_nonneg_left h_le_1485 hδ
  have det_eq_weight_two_minor : Δ + u0 ≤ 5 / 4 * u0 := by linarith
  have h_le_6513 : 0 ≤ A * (2 * l) + δ * (u0 * M) + 1 := by
    have := mul_nonneg hA (show 0 ≤ 2 * l by linarith)
    have := mul_nonneg hδ (mul_nonneg h_lt_837.le h_lt_1269.le)
    linarith
  have mem_subfield_of_algebraic_sequence : (A * L + δ * T + 1) * (Δ + u0) ≤ (A * (2 * l) + δ * (u0 * M) + 1) * (5 / 4 * u0) :=
    mul_le_mul (by linarith) det_eq_weight_two_minor (by linarith) h_le_6513
  have triple_sub_one_mul_eq_zero : (3 * A + δ + 1) * (Δ + 2) ≤ (3 * A + δ + 1) * (9 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  have hu2 : u0 ≤ u0 ^ 2 := by
    calc u0 = u0 * 1 := (mul_one _).symm
      _ ≤ u0 * u0 := mul_le_mul_of_nonneg_left hu0 h_lt_837.le
      _ = u0 ^ 2 := (sq u0).symm
  have h_lt_548 : 1 ≤ u0 ^ 2 := by linarith
  have f1 : A * l * u0 ≤ A * l * u0 ^ 2 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA hlo_200)
  have f2 : A ≤ A * u0 := le_mul_of_one_le_right hA hu0
  have h_le_104 : u0 ^ 2 ≤ u0 ^ 2 * M := le_mul_of_one_le_right (by positivity) (by linarith)
  have h_le_7471 : 1 ≤ u0 ^ 2 * M := by linarith
  have map_ring_bifiltration_exp_mul_exp : δ ≤ δ * (u0 ^ 2 * M) := le_mul_of_one_le_right hδ h_le_7471
  have lie_bracket_matrix_intertwine : 0 ≤ A * l * u0 ^ 2 := by positivity
  have bracket_eq_zero_of_fixed : 0 ≤ δ * (u0 ^ 2 * M) := by positivity
  have bracket_map_of_fixed_vector : 0 ≤ A * u0 := by positivity
  linarith

end ExtendedRiemannHypothesis_1.IntegrableSums
