module
public import Mathlib
public import P.ExistsMonotoneDyadicCover_M61037

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.LogExp_3

theorem negative_rpow_le_inv_pow {T : ℝ} (pol_110 : 1 ≤ T) {h_arg_14510 inst_normalized_inverse_data_linear h_arg_12775 : ℕ} (hd : 1 ≤ inst_normalized_inverse_data_linear) (h : h_arg_14510 * (3 * inst_normalized_inverse_data_linear) ≤ h_arg_12775) :
    T ^ (-((h_arg_12775 : ℝ) / (3 * (inst_normalized_inverse_data_linear : ℝ)))) ≤ (T ^ h_arg_14510)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le pol_110
  have h_loc_20091 : (1 : ℝ) ≤ inst_normalized_inverse_data_linear := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((h_arg_14510 * (3 * inst_normalized_inverse_data_linear) : ℕ) : ℝ) ≤ (h_arg_12775 : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem pow_le_of_scaled_bound {T C Y Λ : ℝ} {a z A : ℕ} (pol_110 : 1 ≤ T) (analytic_geometry : 0 < C) (h_le_3236 : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have adj_101 : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos adj_101 z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ pol_110 hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left h_le_3236 (pow_pos adj_101 a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ analytic_geometry]; linarith
  exact h4.trans hΛ

theorem power_product_le_threshold {T Y N : ℝ} {W m : ℕ} (pol_110 : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have h_le_4611 : 1 ≤ T ^ W := one_le_pow₀ pol_110
  have h_loc_4185 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have h_loc_15676 : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ h_loc_4185 (by omega)) hV hV0 (by positivity)) hN
  refine ⟨h_loc_15676, fun V hV0 hV => h_loc_15676 V hV0 (hV.trans (le_self_pow₀ h_le_4611 (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ h_loc_4185 (by omega)) (hV.trans (le_self_pow₀ h_le_4611 (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

theorem logarithmic_product_bound {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (height_cons_one_le_sum : 0 < v) (wed_100 : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (adj_101 : 0 < T)
    (h_loc_9582 : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) height_cons_one_le_sum
  have h_loc_20698 : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have h_le_2626 : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero h_loc_20698 (pow_pos adj_101 _).ne') hrp.ne', Real.log_mul h_loc_20698 (pow_pos adj_101 _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have exh_100 := (Real.log_le_log hpos hle).trans_eq hR
  have h_ne_zero_134 : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans h_loc_9582
  have h_loc_6340 : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem logarithmic_parameter_bound {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (int_109 : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (h_arg_3643 : Real.log (4 * Z) ≤ ℓ) (h_arg_9011 : Real.log X ≤ (2 * m + 2) * ℓ)
    (h_le_5979 : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) int_109).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have abv_100 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

theorem modulus_square_bounds {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (tangent_size_one_of_height_axioms : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) tangent_size_one_of_height_axioms
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

theorem auxiliary_power_growth_bound {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (tan_101 : 0 < q) (hq : q ≤ m ^ (2 * B))
    (pol_110 : m ^ (c + 2 * B + 3) ≤ T) (polynomial_relation_iff : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos tan_101]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem four_mul_sq_le_fourth {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem mul_sq_le_cube {m ℓ : ℝ} (h_ne_zero_134 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ h_ne_zero_134 hℓ 2
  nlinarith

theorem le_of_quartic_bound {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (int_109 : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [four_mul_sq_le_fourth hm]

theorem scaled_error_le_of_pow_le {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (h_loc_1940 : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

theorem exists_log_scale_sequence {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (pol_110 : 1 ≤ T) (tangent_size_one_of_height_axioms : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (h_loc_9582 : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (add_le_pow_add_succ : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, add_le_pow_add_succ n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < add_le_pow_add_succ n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ add_le_pow_add_succ n) ∧ ∀ n : ℕ, (add_le_pow_add_succ n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have adj_101 : 0 < T := by linarith
  have tan_101 : 0 < q := by linarith
  obtain ⟨e, h_arg_8668, he⟩ := NaturalCast.exists_monotone_dyadic_cover (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ pol_110) (Real.one_le_rpow tangent_size_one_of_height_axioms (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le tangent_size_one_of_height_axioms (by gcongr))
      (pow_pos adj_101 a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos adj_101 a)).ne'
  have h_loc_15239 : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos adj_101 a).le; linarith [one_le_pow₀ (n := a) pol_110]
  have h_loc_24966 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, h_arg_8668, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := logarithmic_product_bound h_loc_24966 (by exact_mod_cast hv1) h_loc_15239 (he n).2 tan_101 adj_101 h_loc_9582 hT
  rw [div_mul_eq_mul_div] at h
  exact h

theorem scaled_power_window_bounds {T Y h_arg_10306 : ℝ} {W differential_growth_estimate : ℕ} (hT : 2 ≤ T) (h_le_6454 : 1 ≤ Y) (hY : Y ≤ T ^ h_arg_10306)
    (hBt : h_arg_10306 ≤ differential_growth_estimate) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (differential_growth_estimate + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have pol_110 : 1 ≤ T := by linarith
  have h_loc_15266 : 1 ≤ T ^ W := one_le_pow₀ pol_110
  have h_loc_22259 : Y ≤ T ^ differential_growth_estimate := by
    have h := Real.rpow_le_rpow_of_exponent_le pol_110 hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) h_loc_15266⟩
  calc 2 * Y * T ^ W ≤ T * T ^ differential_growth_estimate * T ^ W := by gcongr
    _ = T ^ (differential_growth_estimate + 1 + W) := by ring

theorem two_mul_mul_le_of_cube_le {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

theorem log_exponential_parameter_estimate {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (int_109 : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (h_mem_91 : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (h_arg_9011 : Real.log X ≤ (2 * m + 2) * ℓ) (h_lt_1202 : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (h_le_5979 : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) h_mem_91).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) h_lt_1202) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact logarithmic_parameter_bound hN hA int_109 hX hNX h2 h_arg_9011 (by linarith) hℓ hm

end com_125.Field.Quantitative_1.LogExp_3
