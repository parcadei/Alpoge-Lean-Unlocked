module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import P.EventuallyRpowMulLogPowLe_M12326

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open Real Filter

noncomputable def iterate_weight_profile_1 (h₀ x : ℝ) : ℝ := Real.log x / ⌈x ^ h₀ * Real.log x⌉₊

theorem ceil_pow_mul_log_bounds {h₀ b : ℝ} (hh₀ : 0 < h₀) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ x ^ (-(h₀ + 1)) ≤ iterate_weight_profile_1 h₀ x ∧ iterate_weight_profile_1 h₀ x ≤ x ^ (-h₀) ∧ iterate_weight_profile_1 h₀ x ≤ b ∧
      1 ≤ ⌈x ^ h₀ * Real.log x⌉₊ ∧ (⌈x ^ h₀ * Real.log x⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_rpow_mul_log_pow_le 2 h₀ (h₀ + 1) 1 (by linarith),
    (tendsto_rpow_neg_atTop hh₀).eventually (gt_mem_nhds hb)] with x h1 hL h2 hb'
  have hx0 : 0 < x := by linarith
  have hxh : 1 ≤ x ^ h₀ := Real.one_le_rpow h1.le hh₀.le
  rw [pow_one] at h2
  have exists_square_parameter_configuration : iterate_weight_profile_1 h₀ x = Real.log x / ⌈x ^ h₀ * Real.log x⌉₊ := rfl
  set L := Real.log x with h_loc_21268
  set P := x ^ h₀ * L with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hn : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
  have hn' : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnpos : (0 : ℝ) < ⌈P⌉₊ := by linarith
  have height_linear_forms_le : (⌈P⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by linarith
  have hneg : x ^ (-h₀) = 1 / x ^ h₀ := by rw [Real.rpow_neg hx0.le, one_div]
  have hneg1 : x ^ (-(h₀ + 1)) = 1 / x ^ (h₀ + 1) := by rw [Real.rpow_neg hx0.le, one_div]
  have h_lt_1342 : 0 < x ^ (h₀ + 1) := Real.rpow_pos_of_pos hx0 _
  have h_lt_471 : 0 < x ^ h₀ := Real.rpow_pos_of_pos hx0 _
  have h_lt_325 : 0 ≤ L := by linarith
  have hle : iterate_weight_profile_1 h₀ x ≤ x ^ (-h₀) := by
    rw [exists_square_parameter_configuration, hneg]
    calc L / (⌈P⌉₊ : ℝ) ≤ L / P := div_le_div_of_nonneg_left h_lt_325 (by linarith) hn
      _ = 1 / x ^ h₀ := by rw [hP]; field_simp
  refine ⟨h1, ?_, hle, le_trans hle hb'.le, Nat.one_le_ceil_iff.2 (by linarith), height_linear_forms_le⟩
  rw [exists_square_parameter_configuration, hneg1]
  calc 1 / x ^ (h₀ + 1) ≤ L / x ^ (h₀ + 1) := div_le_div_of_nonneg_right hL h_lt_1342.le
    _ ≤ L / (⌈P⌉₊ : ℝ) := div_le_div_of_nonneg_left h_lt_325 hnpos height_linear_forms_le

theorem eventual_log_grid_size_bound {d β a' h₀ has_scaled_derivative_denominators c : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (h_loc_4856 : 0 ≤ has_scaled_derivative_denominators)
    (hc : 3 * |a'| + 5 ≤ c) (hh₀ : 0 < h₀) : ∀ᶠ x : ℝ in atTop, ∀ N : ℝ, 2 * x ^ (|a'| + 1) ≤ N →
      N ≤ 4 * x ^ (|a'| + 1) + 4 →
      d * (Real.log x / β + 1) ≤ x ∧ d * (Real.log x / β + 1) ≤ N ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + has_scaled_derivative_denominators) * (2 * Real.log x * x ^ a' + 1) ≤
        x ^ (3 * |a'| + h₀ + 8) ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + has_scaled_derivative_denominators) * x ^ a' ≤ x ^ c ∧
      Real.log x / x + (1 + d * (Real.log x / β + 1) * has_scaled_derivative_denominators) / Real.sqrt x ≤ 1 := by
  set a := |a'| with ha
  have ha0 : 0 ≤ a := abs_nonneg a'
  set D := d / β + d with hD
  have hD0 : 0 ≤ D := add_nonneg (div_nonneg hd hβ.le) hd
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_mul_log_le_rpow D 1 one_pos,
    eventually_rpow_mul_log_pow_le (192 * D * (1 + has_scaled_derivative_denominators)) (3 * a + 2) (3 * a + h₀ + 8) 2 (by linarith),
    eventually_rpow_mul_log_pow_le (64 * D * (1 + has_scaled_derivative_denominators)) (3 * a + 2) c 1 (by linarith),
    eventually_mul_log_le_rpow 2 1 one_pos,
    eventually_mul_log_le_rpow (2 + 2 * D * has_scaled_derivative_denominators) (1 / 2) (by norm_num)] with x h1 hL hM h3 h4 h5 abv_100
  intro N hN1 hN2
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at hM h5
  simp only [pow_one] at h4
  set L := Real.log x with h_loc_21268
  have h_lt_325 : 0 ≤ L := by linarith
  have h_le_5587 : d * (L / β + 1) ≤ D * L := by
    have e : d * (L / β + 1) = d / β * L + d := by ring
    rw [e, hD]; nlinarith [le_mul_of_one_le_right hd hL]
  have first_period_eq : 0 ≤ d * (L / β + 1) := mul_nonneg hd (by have := div_nonneg h_lt_325 hβ.le; linarith)
  have hxa : 1 ≤ x ^ a := Real.one_le_rpow h1.le ha0
  have h_le_6105 : x ≤ x ^ (a + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : (1 : ℝ) ≤ a + 1)
    rwa [Real.rpow_one] at this
  have h_loc_10778 : N ≤ 8 * x ^ (a + 1) := by linarith
  have lie_103 : 0 ≤ N := by linarith
  have h_loc_4942 : N ^ 2 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have h_loc_8140 : x ^ a' ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le h1.le (le_abs_self a')
  have h_le_8278 : 0 ≤ x ^ a' := Real.rpow_nonneg hx0.le a'
  have ten_101 : x ^ (3 * a + 2) = x ^ (a + 1) * x ^ (a + 1) * x ^ a := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have hDL : 0 ≤ D * L := mul_nonneg hD0 h_lt_325
  have h_mem_1528 : 0 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have e1 : d * (L / β + 1) * N ^ 2 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) :=
    mul_le_mul h_le_5587 h_loc_4942 (sq_nonneg N) hDL
  have h_loc_9121 : 0 ≤ 1 + has_scaled_derivative_denominators := by linarith
  have hlo_118 : 0 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + has_scaled_derivative_denominators) :=
    mul_nonneg (mul_nonneg hDL h_mem_1528) h_loc_9121
  have e2 : d * (L / β + 1) * N ^ 2 * (1 + has_scaled_derivative_denominators) ≤
      D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + has_scaled_derivative_denominators) :=
    mul_le_mul_of_nonneg_right e1 h_loc_9121
  have spe_100 : 2 * L * x ^ a' + 1 ≤ 3 * L * x ^ a := by
    nlinarith [mul_le_mul_of_nonneg_left h_loc_8140 (by linarith : (0 : ℝ) ≤ 2 * L),
      mul_le_mul hL hxa zero_le_one h_lt_325]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · calc d * (L / β + 1) * N ^ 2 * (1 + has_scaled_derivative_denominators) * (2 * L * x ^ a' + 1)
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + has_scaled_derivative_denominators) * (3 * L * x ^ a) :=
          mul_le_mul e2 spe_100 (by positivity) hlo_118
      _ = 192 * D * (1 + has_scaled_derivative_denominators) * (x ^ (3 * a + 2) * L ^ 2) := by rw [ten_101]; ring
      _ ≤ _ := h3
  · calc d * (L / β + 1) * N ^ 2 * (1 + has_scaled_derivative_denominators) * x ^ a'
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + has_scaled_derivative_denominators) * x ^ a :=
          mul_le_mul e2 h_loc_8140 h_le_8278 hlo_118
      _ = 64 * D * (1 + has_scaled_derivative_denominators) * (x ^ (3 * a + 2) * L) := by rw [ten_101]; ring
      _ ≤ _ := h4
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hA : L / x ≤ 1 / 2 := by rw [div_le_iff₀ hx0]; linarith
    have h_le_66 : d * (L / β + 1) * has_scaled_derivative_denominators ≤ D * L * has_scaled_derivative_denominators := mul_le_mul_of_nonneg_right h_le_5587 h_loc_4856
    have h_le_1179 : 0 ≤ D * has_scaled_derivative_denominators := mul_nonneg hD0 h_loc_4856
    rw [← Real.sqrt_eq_rpow] at abv_100
    have hB : (1 + d * (L / β + 1) * has_scaled_derivative_denominators) / Real.sqrt x ≤ 1 / 2 := by
      have e : (2 + 2 * D * has_scaled_derivative_denominators) * L = 2 * L + 2 * (D * L * has_scaled_derivative_denominators) := by ring
      rw [div_le_iff₀ hs]; linarith
    linarith

theorem exponential_growth_estimate_1 {A ε δ has_scaled_derivative_denominators K d c : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hδ : 0 < δ)
    (hc : |A| + 3 ≤ c) :
    ∀ᶠ x : ℝ in atTop,
      4 * Real.log x * (x ^ (-(A + 2)) + 1 / x ^ c) ≤ x ^ (-A) ∧
      K ≤ ε * Real.log x ∧ d * has_scaled_derivative_denominators * Real.log x ≤ δ / 2 * x ^ ε ∧ Real.log x ^ 2 ≤ x ^ ε ∧
      (⌈x ^ ε⌉₊ : ℝ) ≤ x ^ (0.9 : ℝ) ∧ 1 ≤ Real.log x := by
  have h_lt_1204 : ε < (0.9 : ℝ) := by norm_num; linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K / ε)),
    eventually_rpow_mul_log_pow_le 8 (-(A + 2)) (-A) 1 (by linarith),
    eventually_mul_log_le_rpow (2 * d * has_scaled_derivative_denominators / δ) ε hε,
    eventually_rpow_mul_log_pow_le 1 0 ε 2 hε,
    eventually_rpow_mul_log_pow_le 2 ε (0.9 : ℝ) 0 h_lt_1204] with x h1 hL h_loc_9582 hdc hsq h2
  have hx0 : 0 < x := by linarith
  have coefficient_norm_4 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hL
  have hLK : K / ε ≤ Real.log x := le_trans (le_max_right _ _) hL
  simp only [pow_one, pow_zero, mul_one, Real.rpow_zero, one_mul] at h_loc_9582 hsq h2
  refine ⟨?_, ?_, ?_, hsq, ?_, coefficient_norm_4⟩
  · have hc' : 1 / x ^ c ≤ x ^ (-(A + 2)) := by
      rw [one_div, ← Real.rpow_neg hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [le_abs_self A])
    have h_lt_325 : 0 ≤ 4 * Real.log x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' h_lt_325]
  · calc K = ε * (K / ε) := by field_simp
      _ ≤ ε * Real.log x := by gcongr
  · have e : d * has_scaled_derivative_denominators * Real.log x = δ / 2 * (2 * d * has_scaled_derivative_denominators / δ * Real.log x) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hdc (by positivity)
  · have hxe : 1 ≤ x ^ ε := Real.one_le_rpow h1.le hε.le
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le ε)
    linarith

theorem exists_exponent_for_log_exp_bounds {B d : ℝ} {c c' : ℕ} (hc : 3 ≤ c) (hd : 0 ≤ d) : ∀ᶠ x : ℝ in atTop,
    x ^ 2 ≤ Real.log ⌈Real.exp (x ^ 2)⌉₊ ∧ Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ 2 * x ^ 2 ∧
    d * Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ x ^ c ∧
    ∀ Y h : ℝ, Real.log Y ≤ B * Real.log x → 0 < h → h ≤ x ^ B →
      Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c' ≤ ⌈Real.exp (x ^ 2)⌉₊ ∧
      10 * d * Y ^ ⌈x⌉₊ ≤ ((x ^ c) ^ (4 * c + 4))⁻¹ * ⌈Real.exp (x ^ 2)⌉₊ := by
  set K : ℝ := |B| + (c' : ℝ) * (|B| + (c : ℝ)) + 1 + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop (max 1 (10 * d)),
    eventually_mul_log_le_rpow (2 * |B| + 2 * K) 1 one_pos, eventually_ge_atTop (2 * d)]
    with x hx h_loc_15676 h_arg_3831
  have h1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hlo_156 : 10 * d ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at h_loc_15676
  have hxL : x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
  set L := Real.log x with h_loc_21268
  have h_lt_325 : 0 ≤ L := Real.log_nonneg h1
  set E := Real.exp (x ^ 2) with hE
  set Q : ℝ := (⌈E⌉₊ : ℝ) with hQ
  have h_le_784 : E ≤ Q := Nat.le_ceil E
  have h_loc_379 : Q < E + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_loc_1940 : 0 < E := Real.exp_pos _
  have h_ne_zero_368 : 0 < Q := by linarith
  have hei_109 : x ^ 2 ≤ Real.log Q := by
    have := Real.log_le_log h_loc_1940 h_le_784; rwa [hE, Real.log_exp] at this
  have double_block_equiv_1 : 2 ≤ E := by
    have := Real.add_one_le_exp (x ^ 2); have : 1 ≤ x ^ 2 := one_le_pow₀ h1; linarith
  have height_linear_forms_le : Real.log Q ≤ 2 * x ^ 2 := by
    have h_le_3344 : Q ≤ Real.exp (2 * x ^ 2) := by
      rw [show 2 * x ^ 2 = x ^ 2 + x ^ 2 by ring, Real.exp_add, ← hE]
      have := mul_le_mul_of_nonneg_right double_block_equiv_1 h_loc_1940.le; linarith
    have := Real.log_le_log h_ne_zero_368 h_le_3344; rwa [Real.log_exp] at this
  have hx3 : x ^ 3 ≤ x ^ c := pow_le_pow_right₀ h1 hc
  have hdl : d * Real.log Q ≤ x ^ c := by
    have := mul_le_mul_of_nonneg_left height_linear_forms_le hd
    have := mul_le_mul_of_nonneg_right h_arg_3831 (sq_nonneg x)
    have e : x ^ 3 = x * x ^ 2 := by ring
    linarith
  refine ⟨hei_109, height_linear_forms_le, hdl, ?_⟩
  intro Y h hY log_height_linear_family h_loc_16671
  have h_le_404 : 0 ≤ |B| * L := mul_nonneg (abs_nonneg B) h_lt_325
  have h_le_5133 : |Y| ≤ Real.exp (|B| * L) := by
    rcases le_or_gt |Y| 1 with h_le_6454 | h_le_6454
    · exact le_trans h_le_6454 (Real.one_le_exp h_le_404)
    · have hpos : 0 < |Y| := by linarith
      rw [← Real.exp_log hpos, Real.log_abs]
      exact Real.exp_le_exp.2 (le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) h_lt_325))
  have hn1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  have hA1 : Y ^ ⌈x⌉₊ ≤ Real.exp (|B| * L * (x + 1)) := by
    calc Y ^ ⌈x⌉₊ ≤ |Y ^ ⌈x⌉₊| := le_abs_self _
      _ = |Y| ^ ⌈x⌉₊ := abs_pow Y _
      _ ≤ Real.exp (|B| * L) ^ ⌈x⌉₊ := pow_le_pow_left₀ (abs_nonneg Y) h_le_5133 _
      _ = Real.exp ((⌈x⌉₊ : ℝ) * (|B| * L)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|B| * L * (x + 1)) := by
        apply Real.exp_le_exp.2
        linarith [mul_le_mul_of_nonneg_right hn1 h_le_404]
  have hxc : x ^ c = Real.exp ((c : ℝ) * L) := by
    rw [Real.exp_nat_mul, ← hxL]
  have hhx : h * x ^ c ≤ Real.exp ((|B| + (c : ℝ)) * L) := by
    have hh' : h ≤ Real.exp (|B| * L) := by
      calc h ≤ x ^ B := h_loc_16671
        _ = Real.exp (L * B) := Real.rpow_def_of_pos hx0 B
        _ ≤ Real.exp (|B| * L) := Real.exp_le_exp.2
            (by linarith [mul_le_mul_of_nonneg_right (le_abs_self B) h_lt_325])
    rw [hxc, add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
  have h_loc_6867 : (h * x ^ c) ^ c' ≤ Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mul_pos log_height_linear_family (pow_pos hx0 c)).le hhx c'
  have antilinear_part_eq : (2 * |B| + 2 * K) * L = 2 * |B| * L + 2 * (K * L) := by ring
  have h_loc_12207 : 2 * |B| * L ≤ x := by linarith [mul_nonneg hK0 h_lt_325]
  have hKL : 2 * K * L ≤ x := by linarith [mul_nonneg hK0 h_lt_325]
  have constraint_indicator_product : 2 * |B| * L * x ≤ x * x := mul_le_mul_of_nonneg_right h_loc_12207 hx0.le
  have joint_observable_filtration : x ≤ x * x := by linarith [mul_le_mul_of_nonneg_left h1 hx0.le]
  have hc0 : (0 : ℝ) ≤ ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) := by positivity
  have h_ne_zero_1184 : (0 : ℝ) ≤ (c' : ℝ) * (|B| + (c : ℝ)) := by positivity
  have extend_with_witnesses : (|B| + (c' : ℝ) * (|B| + (c : ℝ))) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) h_lt_325
  have G2 : (1 + |B| + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ)) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) h_lt_325
  constructor
  · calc Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c'
        ≤ Real.exp (|B| * L * (x + 1)) * Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          mul_le_mul hA1 h_loc_6867 (pow_nonneg (mul_pos log_height_linear_family (pow_pos hx0 c)).le c') (Real.exp_pos _).le
      _ = Real.exp (|B| * L * (x + 1) + (c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          (Real.exp_add _ _).symm
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h_le_784
  · have hX : 0 < (x ^ c) ^ (4 * c + 4) := pow_pos (pow_pos hx0 c) _
    rw [inv_mul_eq_div, le_div_iff₀ hX]
    have hXe : (x ^ c) ^ (4 * c + 4) = Real.exp (((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
      rw [hxc, ← Real.exp_nat_mul]
    have h_le_6662 : 10 * d ≤ Real.exp L := by rw [← hxL]; exact hlo_156
    have h_le_8416 : 10 * d * Y ^ ⌈x⌉₊ ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) :=
      le_trans (mul_le_mul_of_nonneg_left hA1 (by linarith))
        (mul_le_mul_of_nonneg_right h_le_6662 (Real.exp_pos _).le)
    calc 10 * d * Y ^ ⌈x⌉₊ * (x ^ c) ^ (4 * c + 4)
        ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) * (x ^ c) ^ (4 * c + 4) :=
          mul_le_mul_of_nonneg_right h_le_8416 hX.le
      _ = Real.exp (L + |B| * L * (x + 1) + ((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
          rw [hXe, ← Real.exp_add, ← Real.exp_add]
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h_le_784

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
