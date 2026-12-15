import P.ExistsRotationInInterval_M97871
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

namespace w_arith.Roth_1.Positivity_1

open Complex Real

def combinatorial_cutoff (M a b c g κ : ℕ) : ℕ :=
  16 * κ ^ (M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24)

theorem exists_angle_pow {l : ℂ} (hl : ‖l‖ = 1) :
    ∃ ξ : ℝ, ∀ (m : ℕ) (p : ℤ), l ^ m = exp (↑(2 * π * (m * ξ - p)) * I) := by
  refine ⟨arg l / (2 * π), fun m p => ?_⟩
  have hl' : l = exp (↑(arg l) * I) := by
    have := norm_mul_exp_arg_mul_I l
    rw [hl] at this
    simpa using this.symm
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have h1 : (↑(2 * π * (m * (arg l / (2 * π)) - p)) : ℂ) * I =
      m * (↑(arg l) * I) - p * (2 * π * I) := by
    push_cast
    field_simp
  rw [h1, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_nat_mul, ← hl']

theorem norm_exp_imag_sub_one_le (θ : ℝ) : ‖exp (↑θ * I) - 1‖ ≤ |θ| := by
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem small_angle_linear_estimate {A B C g₀ θ : ℝ} {b c g q m : ℕ} (hA : 0 < A) (h_loc_23078 : A ≤ b)
    (hB : |B| ≤ b) (hC : |C| ≤ c) (hg : 0 < g) (hg₀ : 1 / (g : ℝ) ≤ -g₀)
    (hq : g * (72 * b + 32 * c) ≤ q) (hm : m < 2 * q) (hθ : |θ| < 2 * π / q) :
    (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀ < 0 := by
  have hb1 : (1 : ℝ) ≤ b := by
    have : (0 : ℝ) < b := lt_of_lt_of_le hA h_loc_23078
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro h; simp [h] at this)
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h_monic_15 : (g : ℝ) * (72 * b + 32 * c) ≤ q := by exact_mod_cast hq
  have h_loc_19801 : (1 : ℝ) ≤ g * (72 * b + 32 * c) :=
    one_le_mul_of_one_le_of_one_le h_loc_23712 (by have : (0 : ℝ) ≤ c := Nat.cast_nonneg c; linarith)
  have tan_101 : (0 : ℝ) < q := by linarith
  have h_loc_23855 : (m : ℝ) + 1 ≤ 2 * q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_le_845 : q * |θ| < 2 * π := by rwa [lt_div_iff₀ tan_101, mul_comm] at hθ
  have hpi := Real.pi_lt_d2
  have h_loc_4825 := Real.pi_pos
  have h_le_8130 : π * π < 10 := by nlinarith
  have h_le_4329 : (q * |θ|) ^ 2 ≤ 40 := by
    have := mul_self_le_mul_self (by positivity) h_le_845.le
    calc (q * |θ|) ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (2 * π) * (2 * π) := this
      _ ≤ 40 := by nlinarith
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hP : A * m + C ≤ 2 * b * q + c := by
    have : A * m ≤ b * (2 * q) :=
      mul_le_mul h_loc_23078 (by linarith : (m : ℝ) ≤ 2 * q) hm0 (by positivity)
    linarith [le_abs_self C]
  have h_le_522 : (0 : ℝ) ≤ 2 * b * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (2 * b * q + c) * (θ ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 h_le_522)
  have h_loc_9356 : q * ((2 * b * q + c) * (θ ^ 2 / 2)) ≤ 40 * b + 20 * c := by
    have e : q * ((2 * b * q + c) * (θ ^ 2 / 2)) = (b + c / (2 * q)) * (q * |θ|) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e]
    have h_loc_4405 : (c : ℝ) / (2 * q) ≤ c / 2 := by
      apply div_le_div_of_nonneg_left hc0 (by norm_num)
      linarith
    have : (0 : ℝ) ≤ b + c / (2 * q) := by positivity
    have := mul_le_mul_of_nonneg_left h_le_4329 this
    linarith
  have t2 : q * (B * Real.sin θ) ≤ 7 * b := by
    have hs := Real.abs_sin_le_abs (x := θ)
    have : B * Real.sin θ ≤ b * |θ| := by
      calc B * Real.sin θ ≤ |B * Real.sin θ| := le_abs_self _
        _ = |B| * |Real.sin θ| := abs_mul _ _
        _ ≤ b * |θ| := mul_le_mul hB hs (abs_nonneg _) (by positivity)
    have h3 : q * (b * |θ|) ≤ 7 * b := by
      have : (b : ℝ) * (q * |θ|) ≤ b * (2 * π) :=
        mul_le_mul_of_nonneg_left h_le_845.le (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left this tan_101.le
    linarith
  have matrix_submodule_bound_combined : q * g₀ ≤ -(72 * b + 32 * c) := by
    have : (72 * b + 32 * c : ℝ) ≤ q * (1 / g) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left hg₀ tan_101.le
    linarith
  have hsum : q * ((A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀) < 0 := by
    have := mul_le_mul_of_nonneg_left t1 tan_101.le
    rw [mul_add, mul_add]
    linarith
  by_contra hcon
  have := mul_nonneg tan_101.le (le_of_not_gt hcon)
  linarith

theorem small_angle_negative_slope_bound {A B C θ : ℝ} {a c q m : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A)
    (hC : |C| ≤ c) (hB : 7 * A ≤ |B|) (hq : 18 * a * c + 24 ≤ q) (hm : m < q) (h_le_7090 : B * θ < 0)
    (hθ : |θ| < 4 * π / q) : (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ < 0 := by
  have h_mem_925 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_ne_zero_861 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h_monic_15 : (18 * a * c + 24 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_loc_8400 : (24 : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ 18 * a * c := by positivity
    linarith
  have tan_101 : (0 : ℝ) < q := by linarith
  have h_loc_23855 : (m : ℝ) + 1 ≤ q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi := Real.pi_lt_d2
  have h_loc_4825 := Real.pi_pos
  have h_ne_zero_1249 : θ ≠ 0 := by rintro rfl; simp at h_le_7090
  have ht : 0 < |θ| := abs_pos.mpr h_ne_zero_1249
  have h_le_845 : q * |θ| < 4 * π := by rwa [lt_div_iff₀ tan_101, mul_comm] at hθ
  have h_loc_3253 : B * θ = -(|B| * |θ|) := by
    rcases lt_or_gt_of_ne h_ne_zero_1249 with h | h
    · have hB0 : 0 < B := by nlinarith
      rw [abs_of_pos hB0, abs_of_neg h]; ring
    · have hB0 : B < 0 := by nlinarith
      rw [abs_of_neg hB0, abs_of_pos h]; ring
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h_mem_2166 : B * Real.sin θ ≤ -(|B| * |θ|) + |B| * (|θ| ^ 3 / 6) := by
    have hs := Real.abs_sub_sin_le θ
    have : B * (θ - Real.sin θ) ≥ -(|B| * (|θ| ^ 3 / 6)) := by
      have := abs_le.mp (show |B * (θ - Real.sin θ)| ≤ |B| * (|θ| ^ 3 / 6) by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg B))
      linarith [this.1]
    linarith
  have hP : A * m + C ≤ A * q + c := by
    have := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ q) h_ne_zero_861.le
    linarith [le_abs_self C]
  have h_le_522 : 0 ≤ A * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (A * q + c) * (|θ| ^ 2 / 2) := by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 h_le_522)
  have h_loc_6551 : |θ| ^ 2 ≤ 160 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (by positivity) h_le_845.le
    have h_le_8130 : π * π < 10 := by nlinarith
    calc |θ| ^ 2 * q ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (4 * π) * (4 * π) := this
      _ ≤ 160 := by nlinarith
  have rat_norm_inv_two_le_one : (576 : ℝ) ≤ q ^ 2 := by nlinarith
  have h_le_5341 : |θ| ^ 2 ≤ 160 / 576 := h_loc_6551.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) rat_norm_inv_two_le_one)
  have h_loc_4405 : (q : ℝ) * (A * 7 / 20) ≥ 2 * π * c := by
    have h_le_5742 : (18 * a * c : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 18 * a * c by positivity)
      rw [show (18 * a * c : ℝ) * (1 / a) = 18 * c by field_simp] at this
      linarith
    have hlo_100 : (q : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_right h_monic_15 h_ne_zero_861.le
      rw [add_mul] at this
      linarith
    nlinarith
  have h_loc_19016 : (A * q + c) * |θ| / 2 < 7 * A * (1 - |θ| ^ 2 / 6) := by
    have e1 : (A * q + c) * |θ| / 2 = (A + c / q) * (q * |θ|) / 2 := by field_simp
    have hpos : 0 < A + c / q := by positivity
    have e2 := mul_lt_mul_of_pos_left h_le_845 hpos
    have finite_prime_condition_of_max_valuation_diff : (c : ℝ) / q * (2 * π) ≤ A * 7 / 20 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ tan_101]; linarith
    have integral_polynomial_hypothesis_of_aux_conditions := mul_lt_mul_of_pos_left hpi h_ne_zero_861
    have eval_zero_combination_eq_sq := mul_le_mul_of_nonneg_left h_le_5341 h_ne_zero_861.le
    rw [e1]
    linarith
  have hB' : 7 * A * (1 - |θ| ^ 2 / 6) ≤ |B| * (1 - |θ| ^ 2 / 6) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  have hneg : |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  have h_loc_14860 : (A * q + c) * (|θ| ^ 2 / 2) - |B| * |θ| + |B| * (|θ| ^ 3 / 6) =
      |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) := by ring
  linarith

theorem unit_circle_separation_bound {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) {A B C g₀ : ℝ}
    {a b c g κ : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A) (h_loc_23078 : A ≤ b) (h_loc_7283 : |B| ≤ b)
    (hC : |C| ≤ c) (hκ : 1 ≤ κ)
    (level_ne_one : ∀ q : ℕ, 0 < q → 1 / (κ : ℝ) ^ q ≤ ‖l ^ q - 1‖)
    (h_loc_12021 : ∀ m : ℕ, l ^ m ≠ z → 1 / (κ : ℝ) ^ (m + 1) ≤ ‖l ^ m - z‖)
    (h_mem_2233 : (0 < g ∧ 1 / (g : ℝ) ≤ -g₀) ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) (M : ℕ) :
    ∃ m, M ≤ m ∧ m ≤ combinatorial_cutoff M a b c g κ ∧
      (A * m + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀ < 0 := by
  have h_mem_925 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_ne_zero_861 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hpi := Real.pi_lt_d2
  have h_loc_4825 := Real.pi_pos
  obtain ⟨ξ, hξ⟩ := exists_angle_pow hl
  obtain ⟨η, hη⟩ := exists_angle_pow hz
  have hz' : z = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have h_loc_8439 : z ≠ 0 := by rintro rfl; simp at hz
  have hw : ∀ (m : ℕ) (t : ℤ), l ^ m / z = exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    intro m t
    rw [hξ m t, hz', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  set R := M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24 with hR
  have h_le_6186 : ∀ x y u v w : ℕ, R = x + y + u + v + w → x ≤ R ∧ y ≤ R ∧ u ≤ R ∧ v + w ≤ R := by
    intro x y u v w h; omega
  obtain ⟨h_loc_3178, h_loc_23712, h_loc_11654, h_arg_567⟩ := h_le_6186 _ _ _ _ _ hR
  have hbound : combinatorial_cutoff M a b c g κ = 2 * (8 * κ ^ R) := by
    simp only [combinatorial_cutoff, ← hR]; ring
  have h_loc_8506 : 0 < κ ^ R := pow_pos (by omega) R
  obtain ⟨p, q, tan_101, h_loc_1783, hpq, happ⟩ := exists_coprime_dirichlet_approximation ξ (show 0 < 8 * κ ^ R by omega)
  have h_loc_18734 : (0 : ℝ) < q := by exact_mod_cast tan_101
  have h_loc_5254 : (0 : ℝ) < (κ : ℝ) ^ R := by exact_mod_cast h_loc_8506
  have h_loc_14595 : R < q := by
    by_contra hle
    have hk : (κ : ℝ) ^ q ≤ (κ : ℝ) ^ R :=
      pow_le_pow_right₀ (by exact_mod_cast hκ) (not_lt.mp hle)
    have h1 : 1 / (κ : ℝ) ^ R ≤ 1 / (κ : ℝ) ^ q :=
      one_div_le_one_div_of_le (by positivity) hk
    have h2 : ‖l ^ q - 1‖ ≤ 2 * π * |q * ξ - p| := by
      rw [hξ q p]
      calc _ ≤ |2 * π * (q * ξ - p)| := norm_exp_imag_sub_one_le _
        _ = _ := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    have h3 : 2 * π * |(q : ℝ) * ξ - p| ≤ 2 * π * (1 / (((8 * κ ^ R : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left happ (by positivity)
    have h4 := (h1.trans (level_ne_one q tan_101)).trans (h2.trans h3)
    push_cast at h4
    rw [mul_one_div, div_le_div_iff₀ h_loc_5254 (by positivity)] at h4
    nlinarith
  have h_loc_18060 : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt h_loc_18734 ?_)
    have : (q : ℝ) ≤ ((8 * κ ^ R : ℕ) : ℝ) := by exact_mod_cast h_loc_1783
    linarith
  rcases h_mem_2233 with ⟨hg, hg₀⟩ | ⟨hg₀, hB⟩
  · obtain ⟨m, hm1, par_101, t, mem_base_of_mem_dvr_localizations, height_pair_one⟩ := exists_rotation_in_interval tan_101 hpq h_loc_18060 q (η - 1 / q)
    refine ⟨m, by omega, by rw [hbound]; omega, ?_⟩
    rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    refine small_angle_linear_estimate (q := q) (m := m) h_ne_zero_861 h_loc_23078 h_loc_7283 hC hg hg₀ (by omega) (by omega) ?_
    have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
      refine abs_lt.mpr ⟨by linarith, ?_⟩
      have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
      linarith
    calc |2 * π * ((m : ℝ) * ξ - t - η)| = 2 * π * |(m : ℝ) * ξ - t - η| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = 2 * π / q := by ring
  · have hB0 : B ≠ 0 := by
      rintro rfl
      simp at hB
      linarith
    have hex : ∃ (m : ℕ) (t : ℤ), m < q ∧ B * (m * ξ - t - η) < 0 ∧
        |(m : ℝ) * ξ - t - η| < 2 / q := by
      rcases lt_or_gt_of_ne hB0 with h_le_952 | h_loc_19980
      · obtain ⟨m, -, par_101, t, h1, h2⟩ := exists_rotation_in_interval tan_101 hpq h_loc_18060 0 η
        exact ⟨m, t, by omega, mul_neg_of_neg_of_pos h_le_952 (by linarith),
          abs_lt.mpr ⟨by linarith [show (0 : ℝ) < 2 / q by positivity], by linarith⟩⟩
      · obtain ⟨m, -, par_101, t, h1, h2⟩ := exists_rotation_in_interval tan_101 hpq h_loc_18060 0 (η - 2 / q)
        exact ⟨m, t, by omega, mul_neg_of_pos_of_neg h_loc_19980 (by linarith),
          abs_lt.mpr ⟨by linarith, by linarith [show (0 : ℝ) < 2 / q by positivity]⟩⟩
    obtain ⟨m, t, parabolic_lie_automorphism_iff_real, h_le_7090, hθ⟩ := hex
    set θ : ℝ := 2 * π * (m * ξ - t - η) with h_arg_9025
    have h_le_327 : |θ| < 4 * π / q := by
      rw [h_arg_9025, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      calc 2 * π * |(m : ℝ) * ξ - t - η| < 2 * π * (2 / q) :=
            mul_lt_mul_of_pos_left hθ (by positivity)
        _ = 4 * π / q := by ring
    have h_loc_3253 : B * θ < 0 := by
      rw [h_arg_9025, show B * (2 * π * (m * ξ - t - η)) = 2 * π * (B * (m * ξ - t - η)) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) h_le_7090
    have com_102 := small_angle_negative_slope_bound (q := q) ha hA hC hB (by omega) parabolic_lie_automorphism_iff_real h_loc_3253 h_le_327
    refine ⟨m, ?_, by rw [hbound]; omega, ?_⟩
    · by_contra hlt
      have hq4 : (4 : ℝ) ≤ q := by
        have : 24 ≤ q := by omega
        exact_mod_cast (show 4 ≤ q by omega)
      have hθπ : |θ| < π := by
        calc |θ| < 4 * π / q := h_le_327
          _ ≤ π := by rw [div_le_iff₀ h_loc_18734]; nlinarith
      have h_ne_zero_1249 : θ ≠ 0 := by rintro h; rw [h] at h_loc_3253; simp at h_loc_3253
      have h_mem_2166 : Real.sin θ ≠ 0 := by
        rcases lt_or_gt_of_ne h_ne_zero_1249 with h | h
        · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by rw [abs_of_neg h] at hθπ; linarith)
          rw [Real.sin_neg] at this
          linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi h (by rw [abs_of_pos h] at hθπ; exact hθπ)).ne'
      have eva_108 : l ^ m ≠ z := by
        intro h
        apply h_mem_2166
        have := congrArg Complex.im (hw m t)
        rw [h, div_self h_loc_8439, exp_ofReal_mul_I_im] at this
        simpa using this.symm
      have hnorm : ‖l ^ m - z‖ ≤ |θ| := by
        have e : l ^ m - z = (l ^ m / z - 1) * z := by field_simp
        rw [e, norm_mul, hz, mul_one, hw m t]
        exact norm_exp_imag_sub_one_le θ
      have h1 := (h_loc_12021 m eva_108).trans (hnorm.trans h_le_327.le)
      have hk : (κ : ℝ) ^ (m + 1) ≤ (κ : ℝ) ^ M :=
        pow_le_pow_right₀ (by exact_mod_cast hκ) (by omega)
      have matrix_comparison_of_local_data : (0 : ℝ) < (κ : ℝ) ^ (m + 1) := by positivity
      rw [div_le_div_iff₀ matrix_comparison_of_local_data h_loc_18734] at h1
      have h_loc_19743 : (16 * (κ : ℝ) ^ M) < q := by exact_mod_cast (show 16 * κ ^ M < q by omega)
      nlinarith
    · rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hg₀, add_zero]
      exact com_102

theorem exists_pow_near_unit {l w : ℂ} (hl : ‖l‖ = 1) (hw : ‖w‖ = 1)
    (hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ‖l ^ m - w‖ < ε := by
  obtain ⟨ξ, hξ⟩ := exists_angle_pow hl
  obtain ⟨η, hη⟩ := exists_angle_pow hw
  have hw' : w = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (2 * π / ε)
  have h_le_4740 : 1 ≤ q₀ := by
    have : (0 : ℝ) < q₀ := lt_of_le_of_lt (by positivity) hq₀
    exact_mod_cast this
  set f : ℕ → ℝ := fun q => |q * ξ - round ((q : ℝ) * ξ)| with hf
  have h_loc_15643 : ∀ q, 0 < q → 0 < f q := by
    intro q hq
    refine abs_pos.mpr fun h => hlr q hq ?_
    rw [hξ q (round ((q : ℝ) * ξ)), h]
    simp
  obtain ⟨q₁, hq₁, stable_subspace_of_commuting_span⟩ := (Finset.Icc 1 q₀).exists_min_image f ⟨1, by simp [h_le_4740]⟩
  have hδ : 0 < f q₁ := h_loc_15643 q₁ (by simp at hq₁; omega)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, q, tan_101, h_loc_1783, hpq, happ⟩ := exists_coprime_dirichlet_approximation ξ (show 0 < n + 1 by omega)
  have h_loc_18734 : (0 : ℝ) < q := by exact_mod_cast tan_101
  have h_loc_18716 : |(q : ℝ) * ξ - p| < f q₁ := by
    refine lt_of_le_of_lt happ (lt_of_le_of_lt ?_ hn)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_lt_450 : q₀ < q := by
    by_contra hle
    have := stable_subspace_of_commuting_span q (Finset.mem_Icc.mpr ⟨tan_101, not_lt.mp hle⟩)
    have := round_le ((q : ℝ) * ξ) p
    linarith
  have h_loc_18060 : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt h_loc_18734 ?_)
    have : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h_loc_1783
    push_cast at this ⊢
    linarith
  obtain ⟨m, -, -, t, h1, h2⟩ := exists_rotation_in_interval tan_101 hpq h_loc_18060 0 (η - 1 / q)
  refine ⟨m, ?_⟩
  have hwq : l ^ m / w = Complex.exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    rw [hξ m t, hw', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have e : l ^ m - w = (l ^ m / w - 1) * w := by field_simp
  rw [e, hwq, norm_mul, hw, mul_one]
  have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
    refine abs_lt.mpr ⟨by linarith, ?_⟩
    have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    linarith
  calc ‖Complex.exp (↑(2 * π * ((m : ℝ) * ξ - t - η)) * I) - 1‖ ≤ |2 * π * ((m : ℝ) * ξ - t - η)| :=
        norm_exp_imag_sub_one_le _
    _ = 2 * π * |(m : ℝ) * ξ - t - η| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
    _ ≤ 2 * π * (1 / q₀) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
          (by positivity)
        exact_mod_cast h_lt_450.le
    _ < ε := by
        have h_loc_1214 : (0 : ℝ) < q₀ := by exact_mod_cast h_le_4740
        rw [mul_one_div, div_lt_iff₀ h_loc_1214]
        rw [div_lt_iff₀ hε] at hq₀
        linarith

end w_arith.Roth_1.Positivity_1
