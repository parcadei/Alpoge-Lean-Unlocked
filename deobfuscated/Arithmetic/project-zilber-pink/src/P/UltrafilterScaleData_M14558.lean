module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ArithmeticPlaceHypotheses_M66326
public import P.GaloisPrimeWeight_M29208
public import P.ExistsSmallExponentialStep_M96058
public import P.ExistsPrimeWindowProduct_M03419
public import P.ScaledErrorLeOfPowLe_M54493
public import P.GaloisPrimeBound_M87508
public import P.ExistsUniformUltrafilterParameters_M60906
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.LogPowEventuallyLeSelf_M92776

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure UltrafilterScaleData (w : FlatUltrafilterModel L) (c c' block_matrix_complexity_bound cH m : ℕ) (q₀ : Nat.Primes) where
  sc : RationalUltrascale
  sc₁ : RationalUltrascale
  g : FiniteSetWithZeroAndFinset
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  add_le_pow_add_succ : ℕ → ℕ
  representation_mem_of_pair : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  modulus_eq_prod : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  factor_eq_prime_prod : ∀ n, add_le_pow_add_succ n = w.m0 * N₀ * 2 ^ e n * v₁
  eq_mul_factor : representation_mem_of_pair = add_le_pow_add_succ (2 * m)
  sequence_pos : ∀ n, 0 < add_le_pow_add_succ n
  eq_ceil_pow : v₁ = ⌈sc.T ^ block_matrix_complexity_bound⌉₊
  prime_power_scale_le : ∀ n ≤ 2 * m, sc.T ^ block_matrix_complexity_bound * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  eqv_mono : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  small_degree_bound : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * block_matrix_complexity_bound + 3) * ℓ
  exponent_le : c' ≤ m
  two_le_level : 2 ≤ ℓ
  scale_bounds_1 : sc.Y ≤ 4 * sc.lo
  scale_bounds : w.ball_scale_condition c' sc g
  extension_set_le : w.extension_set_of_finset ≤ ℓ
  parameter_eq : Real.log sc.Y ≤ ℓ
  ell_le_m : ℓ ≤ m
  length_pow_le : ℓ ^ c ≤ m
  scale_eq_4 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  logarithmic_bound_2 : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  exp_growth_le : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  pow_le_scale : (m : ℝ) ^ c' ≤ sc.T
  scale_product_le_pow : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ representation_mem_of_pair
  mul_log_base_le : Real.log representation_mem_of_pair ≤ m * ℓ ^ 2
  indexed_scale_bounds : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ add_le_pow_add_succ n ∧ Real.exp (ℓ ^ c) ≤ add_le_pow_add_succ n
  block_scale_bounds : w.ball_scale_condition block_matrix_complexity_bound sc g
  log_bound_6 : sc.T⁻¹ ≤ g.η
  ideal_factor_eq_one : (q₀ : ℕ) ∈ exceptional_primes L
  modulus_le_two_mul_pow : (q₀ : ℝ) ≤ sc.T
  filtration_mono : g.K ≤ 2 * Lp
  exp_eta_le_discounted_base : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  exp_scale_bounds : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  prime_power_window_1 : ∀ Q ∈ Qs, Num_100 L Q
  mem_moduli_bounds : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  modulus_bound_pow_card_le_time : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  scale_le_prod : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (block_matrix_complexity_bound * (2 * m + 2)) ≤ N₀
  card_mul_quadratic_weight_le_time : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  le_three_mul_of_two_le_genus : (m : ℝ) ^ (c' * block_matrix_complexity_bound) ≤ g.β
  exceptional_generator_bound : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log representation_mem_of_pair +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  exp_growth_le_scale : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  scale_le_aux : sc.T ≤ T'
  inv_aux_le_error : T'⁻¹ ≤ sc.e
  admissible_aux_scale : w.finite_ball_scale_bound cH sc g T'
  beta_mul_aux_pow_le : (g.β * T') ^ cH ≤ sc.G
  tau_le_inv_pow : sc.τ ≤ (T' ^ cH)⁻¹
  inv_beta_le_tau : g.β⁻¹ ≤ sc.τ
  modified_scale_product_le_pow : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ representation_mem_of_pair
  modified_scale_le_pow : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ add_le_pow_add_succ n
  log_modulus_le_2 : Real.log q₀ ≤ Lp * g.η + 7 / m
  eta_le_inv : g.η ≤ (m : ℝ)⁻¹
  log_scale_le_2 : Real.log sc.T ≤ ℓ
  log_scale_le_1 : Real.log (g.β * sc.T) ≤ ℓ
  two_le_exp_mul_eta : 2 ≤ Real.exp (Lp * g.η)
  quadratic_size_bound : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem eventually_exceptional_prime_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : galois_number_field_condition_1 L)
    (c c' block_matrix_complexity_bound cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ exceptional_primes L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : FlatUltrafilterModel L) (P : UltrafilterScaleData w c c' block_matrix_complexity_bound cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨inst_normalized_inverse_data_linear, h_le_6417⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : 1 ≤ inst_normalized_inverse_data_linear := h_le_6417 ▸ Module.finrank_pos; obtain ⟨prime_bound_condition_1, h_loc_4851⟩ : ∃ n : ℕ, n = c' + block_matrix_complexity_bound + 1 := ⟨_, rfl⟩
  obtain ⟨h_le_4317, h_le_1006⟩ : ∃ n : ℕ, n = 4 * (prime_bound_condition_1 + 1) + prime_bound_condition_1 * cH + c' * block_matrix_complexity_bound + c' + block_matrix_complexity_bound := ⟨_, rfl⟩
  obtain ⟨W, h_loc_999⟩ : ∃ n : ℕ, n = (h_le_4317 + prime_bound_condition_1) * (c' + block_matrix_complexity_bound + cH) := ⟨_, rfl⟩
  obtain ⟨TorsionUniformization_1, hBg⟩ : ∃ n : ℕ, n = W + h_le_4317 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨h_arg_14510, h_loc_4923⟩ : ∃ n : ℕ, n = prime_bound_condition_1 * cH + prime_bound_condition_1 := ⟨_, rfl⟩
  obtain ⟨map_zeta_ratio_inv_action, coordinate_height_bound_one⟩ : ∃ n : ℕ, n = h_arg_14510 * (inst_normalized_inverse_data_linear + 1) := ⟨_, rfl⟩
  obtain ⟨unit_equation_ratio_height_le, hz3⟩ : ∃ n : ℕ, n = h_arg_14510 * (3 * inst_normalized_inverse_data_linear) := ⟨_, rfl⟩
  obtain ⟨four_tuple_coordinates, h_loc_4792⟩ : ∃ n : ℕ, n = h_arg_14510 * (4 * inst_normalized_inverse_data_linear + 1) := ⟨_, rfl⟩
  have h_le_7237 : map_zeta_ratio_inv_action ≤ four_tuple_coordinates := by rw [coordinate_height_bound_one, h_loc_4792]; exact Nat.mul_le_mul_left _ (by omega)
  have h_le_7946 : unit_equation_ratio_height_le ≤ four_tuple_coordinates := by rw [hz3, h_loc_4792]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨h_arg_12775, h_arg_360⟩ : ∃ n : ℕ, n = (TorsionUniformization_1 + prime_bound_condition_1) * 20 + four_tuple_coordinates + 1 := ⟨_, rfl⟩
  have polynomial_condition_6 : (h_le_4317 + 1) * c' ≤ W := by rw [h_loc_999]; exact Nat.mul_le_mul (by omega) (by omega)
  have polynomial_compatibility_6 : (h_le_4317 + 1) * block_matrix_complexity_bound ≤ W := by rw [h_loc_999]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_le_7011 : (h_le_4317 + prime_bound_condition_1) * cH ≤ W := by rw [h_loc_999]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ prime_bound_condition_1 := by omega
  obtain ⟨h_arg_10306, C, analytic_geometry, h_loc_5707⟩ :=
    exists_uniform_ultrafilter_parameters L (A := (h_arg_12775 : ℝ)) (by exact_mod_cast (by omega : 0 < h_arg_12775))
  obtain ⟨w, h_loc_23529⟩ := hW C; obtain ⟨differential_growth_estimate, hBt⟩ : ∃ n : ℕ, n = ⌈h_arg_10306⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, h_le_8020⟩ := exists_prime_window_product L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨derivation_pairing, h_loc_2699⟩ : ∃ n : ℕ, n = (4 * B + 5) * inst_normalized_inverse_data_linear + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = derivation_pairing * (h_le_4317 + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = derivation_pairing * (differential_growth_estimate + 1 + W) := ⟨_, rfl⟩
  obtain ⟨polynomial_ideal_point_set_condition, h_exists_127⟩ : ∃ n : ℕ, n = p1 + p2 + derivation_pairing + 4 * B + 2 * block_matrix_complexity_bound + 20 := ⟨_, rfl⟩
  refine ⟨polynomial_ideal_point_set_condition, ?_⟩
  have h_loc_18532 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ derivation_pairing) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : derivation_pairing ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_loc_18532.eventually (h_loc_5707 w h_loc_23529), log_pow_eventually_le_self (polynomial_ideal_point_set_condition : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + inst_normalized_inverse_data_linear + ⌈w.extension_set_of_finset ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.extension_set_of_finset⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit h_arg_325 h_arg_5341
  have h_le_4897 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_loc_21483 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_loc_4755 : c' ≤ m := by omega
  have hdm : (inst_normalized_inverse_data_linear : ℝ) ≤ m := by exact_mod_cast (by omega : inst_normalized_inverse_data_linear ≤ m)
  have h_le_684 : w.extension_set_of_finset ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.extension_set_of_finset ^ 10⌉₊ ≤ m))
  have mem_of_coeff_mem : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have h_le_4470 : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have h_le_6121 : Real.exp w.extension_set_of_finset ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.extension_set_of_finset⌉₊ ≤ m))
  have h_loc_17586 : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [h_le_4897]
  have hu0 : (0 : ℝ) < m := by linarith only [h_le_4897]
  have h_mem_1506 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have h_lt_89 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have h_le_2858 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have h_loc_5751 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, h_le_4897])
  have h_lt_332 : (4 : ℝ) ≤ m := by linarith only [h_le_4897]
  have h_loc_15358 : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := LogExp_3.four_mul_sq_le_fourth h_lt_332
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ derivation_pairing := ⟨_, rfl⟩
  rw [← hT] at hxm
  have pol_110 : 1 ≤ T := by rw [hT]; exact h_mem_1506 derivation_pairing
  have adj_101 : 0 < T := by linarith only [pol_110]
  have h_le_3913 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ pol_110 h
  have h_loc_18580 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos adj_101 n
  have h_loc_24860 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ pol_110
  have h_loc_1774 : ∀ n : ℕ, n ≤ derivation_pairing → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact h_le_2858 n derivation_pairing h
  have h_loc_24987 : (m : ℝ) ≤ T := by have := h_loc_1774 1 (by omega); rwa [pow_one] at this
  have h_le_7171 : 200 ≤ T := by linarith only [h_le_4897, h_loc_24987]
  have h_le_4291 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_le_3913 1 n h; rwa [pow_one] at this
  have h_loc_2293 : (m : ℝ) ^ 3 ≤ T := h_loc_1774 3 (by omega); have h_loc_21945 : (m : ℝ) ^ 4 ≤ T := h_loc_1774 4 (by omega)
  have tan_101 : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have h_loc_3901 : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have h_loc_17165 : (q₀ : ℝ) ≤ T := h_arg_5341.trans (h_loc_1774 _ (by omega))
  have h_loc_18227 : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (h_le_2858 _ _ (by omega)).trans h_arg_325
  have h_le_5005 : 0 ≤ Real.log q₀ := Real.log_nonneg h_loc_3901
  have h_le_1475 : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log tan_101 h_arg_5341; rwa [Real.log_pow] at this
  have h_loc_11653 : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (h_lt_89 (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := h_loc_1774 (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, hlt_103, h_le_900, h_le_7873, h_mem_151, h_loc_17807, h_le_5332, h_ne_zero_401, h_loc_306, h_arg_5413, h_arg_9554, h_le_8677, hKL, htop, h_le_6030,
    h_le_8329⟩ := exists_small_exponential_step c c' h_le_4897 h_loc_11653 h_loc_18227
  have h_loc_1940 : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have h_loc_5482 : Real.exp (Lp * η) ≤ q₀ :=
    h_loc_306.trans (mul_le_of_le_one_right tan_101.le (by have h := one_div_pos.2 adj_101; linarith only [h]))
  have h_le_4120 : Real.exp (Lp * η) ≤ T := h_loc_5482.trans h_loc_17165
  have double_block_equiv_1 : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [h_loc_5482, h_arg_5341, h_lt_89 (2 * B)]
  obtain ⟨h_le_6527, h_le_363⟩ := LogExp_3.auxiliary_power_growth_bound (E := Real.exp (K * η)) (K := (K : ℝ)) h_le_4897 tan_101 h_arg_5341
    (h_loc_1774 _ (by omega)) (h_loc_1774 _ (by omega)) h_le_6030 h_le_8329
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (polynomial_ideal_point_set_condition : ℝ) * Real.log m := ⟨_, rfl⟩
  have h_loc_13096 : ∀ N : ℕ, N ≤ polynomial_ideal_point_set_condition → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [h_loc_5751])
  have h_loc_22226 : ∀ N : ℕ, N ≤ polynomial_ideal_point_set_condition → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) h_loc_5751).trans (h_loc_13096 N h)
  have h_le_7047 : 2 ≤ ℓ := by have := h_loc_22226 2 (by omega); push_cast at this; linarith only [this]
  have h_le_7570 : 1 ≤ ℓ := by linarith only [h_le_7047]
  have h_ne_zero_134 : 0 ≤ ℓ := by linarith only [h_le_7570]
  have h_cont_3 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_le_3900 : ℓ ≤ ℓ ^ c := le_self_pow₀ h_le_7570 (by omega); have h_ne_zero_152 : ℓ ≤ m := h_le_3900.trans h_cont_3
  have h_mem_57 : (2 * block_matrix_complexity_bound + 11 : ℝ) ≤ ℓ := by
    have := h_loc_22226 (2 * block_matrix_complexity_bound + 11) (by omega); push_cast at this; linarith only [this]
  have h_le_8123 : Real.log m ≤ ℓ := by have := h_loc_13096 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have h_le_1294 : Real.log q₀ ≤ ℓ := h_le_1475.trans (h_loc_13096 _ (by omega))
  have h_loc_3420 : ∀ j : ℕ, derivation_pairing * j ≤ polynomial_ideal_point_set_condition → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact h_loc_13096 _ hj
  have h_loc_3903 : Real.log T ≤ ℓ := by have := h_loc_3420 1 (by omega); rwa [pow_one] at this
  have h_le_8835 : Real.log (T ^ h_le_4317 * T) ≤ ℓ := by rw [← pow_succ]; exact h_loc_3420 _ (by omega)
  have h_loc_21679 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := LogExp_3.mul_sq_le_cube h_ne_zero_134 h_ne_zero_152
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ h_arg_14510)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (h_loc_24860 h_arg_14510)
  have h_loc_24126 : T ^ (-((h_arg_12775 : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← h_le_6417]; exact LogExp_3.negative_rpow_le_inv_pow pol_110 exists_normalized_moment_derivative (by omega)
  obtain ⟨w', ω, period_representation_condition_1, h_arg_6948, h_arg_8247, h_arg_9300, h_loc_24559, h_arg_6086, h_arg_7241, h_loc_12752, hΛ⟩ := hxm ζ h_loc_24126 hζ1
  rw [Real.rpow_natCast] at h_loc_24559
  rw [← h_le_6417] at hΛ
  have hYW : T ^ W ≤ (period_representation_condition_1 : ℝ) := (h_le_3913 W h_arg_12775 (by omega)).trans h_loc_24559; have h_le_4611 : 1 ≤ T ^ W := h_loc_24860 W
  have h_loc_2484 : (1 : ℝ) ≤ period_representation_condition_1 := h_le_4611.trans hYW
  obtain ⟨h_arg_12645, h_arg_8023, h_arg_14812⟩ := LogExp_3.scaled_power_window_bounds (W := W) (differential_growth_estimate := differential_growth_estimate) (by linarith only [h_le_7171]) h_loc_2484 h_arg_6086
    (by rw [hBt]; exact Nat.le_ceil h_arg_10306)
  have h_loc_4185 : (1 : ℝ) ≤ 2 * period_representation_condition_1 := by linarith only [h_loc_2484]
  have h_loc_9204 : Real.log (2 * (period_representation_condition_1 : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log h_arg_12645 h_arg_8023).trans (h_loc_3420 _ (by omega))
  have h_loc_3706 : Real.log (2 * (period_representation_condition_1 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_loc_4185]) h_arg_14812).trans h_loc_9204
  have h_le_1610 : T ^ ((TorsionUniformization_1 + prime_bound_condition_1) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← coordinate_height_bound_one] at hΛ
    exact LogExp_3.pow_le_of_scaled_bound pol_110 analytic_geometry (mem_of_coeff_mem.trans h_loc_24987) (by omega) h_loc_24559 hΛ
  have h_loc_25213 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (period_representation_condition_1 : ℝ)) ≤ T := by
    push_cast; exact LogExp_3.two_mul_mul_le_of_cube_le (by linarith only [h_le_4897]) (h_loc_3706.trans h_ne_zero_152) h_loc_2293
  have h_le_5277 : T ^ W ≤ T ^ TorsionUniformization_1 := h_le_3913 _ _ (by omega)
  have h_le_3920 : T ^ W ≤ ω.Λ := (h_le_3913 _ _ (by omega)).trans h_le_1610
  have h_lt_1085 : w'.extension_set_of_finset ^ 10 ≤ T := by rw [h_arg_8247]; exact h_le_684.trans h_loc_24987
  rw [hζ] at h_arg_7241
  obtain ⟨sc, sc₁, g, h_arg_14006, h_loc_15877, h_loc_24336, h_le_574, h_arg_8192, h_loc_9310, h_arg_5040, h_arg_8166, h_loc_14336, h_loc_17953, h_loc_24037, h_loc_7839, h_arg_2089, h_le_5345,
    h_arg_6609, h_loc_18984, h_lt_389, h_mem_1242, h_loc_8429, h_le_1680, h_loc_2028⟩ := GaloisOrbit_4.galois_prime_bound (h_le_4317 := h_le_4317) (TorsionUniformization_1 := TorsionUniformization_1) (W := W) (h_arg_14510 := h_arg_14510) w' ω h_le_7171 hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) h_loc_12752 h_loc_25213
    (by linarith only [h_loc_3706, h_ne_zero_152, h_loc_24987]) h_le_1610 hlt_103 h_le_900 h_le_363 h_le_6527 hYW h_le_3920 h_arg_7241 h_lt_1085
  have hP1 : (T ^ h_le_4317 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_3913 _ _ polynomial_condition_6
  have hP2 : (T ^ h_le_4317 * T) ^ block_matrix_complexity_bound ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_3913 _ _ polynomial_compatibility_6
  have h_loc_4302 : (T ^ h_le_4317 * T ^ prime_bound_condition_1) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_le_3913 _ _ h_le_7011
  have h_mem_380 : T ≤ T ^ prime_bound_condition_1 := h_le_4291 prime_bound_condition_1 hA1
  have h_le_2289 : (T ^ prime_bound_condition_1) ^ cH ≤ T ^ h_le_4317 := by rw [← pow_mul]; exact h_le_3913 _ _ (by omega)
  have h_loc_22458 : w'.finite_ball_scale_bound cH sc g (T ^ prime_bound_condition_1) :=
    h_le_1680 cH (T ^ prime_bound_condition_1) h_mem_380 h_le_2289 h_loc_4302
      (by rw [← pow_mul]; exact inv_anti₀ (h_loc_18580 _) (h_le_3913 _ _ (by omega)))
  obtain ⟨Z, int_109⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨h_loc_22389, h_arg_5588⟩ := LogExp_3.modulus_square_bounds h_lt_332 h_loc_3901 h_arg_5341
  rw [← int_109] at h_loc_22389 h_arg_5588
  have h_loc_17113 : (m : ℝ) ≤ Z := by
    have := h_le_2858 1 4 (by omega); rw [pow_one] at this; exact this.trans h_loc_22389
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (period_representation_condition_1 : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_loc_4185 h_le_4611)
  have h_le_3053 : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left h_loc_9204 (by positivity)
  have h_le_8073 : Real.log X ≤ Z := LogExp_3.le_of_quartic_bound h_lt_332 h_ne_zero_152 h_le_3053 h_loc_22389
  obtain ⟨Qs, hQs, h_le_5481, hNX⟩ := h_le_8020 Z X (h_le_4470.trans h_loc_17113) hX1 h_le_8073
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at h_le_5481 hNX
  have h_lt_913 : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have h_loc_15917 : (0 : ℝ) < N₀ := by exact_mod_cast h_lt_913
  obtain ⟨h_loc_6005, h_arg_7650, h_loc_11246, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ :=
    LogExp_3.power_product_le_threshold (N := (N₀ : ℝ)) pol_110 h_loc_2484 (by rw [← hX]; exact h_le_5481)
  have h_loc_12948 : Real.exp (ℓ ^ c) ≤ N₀ := parabolic_lie_automorphism_exp_of_nilpotent_ad _ h_cont_3
  have hcard : (Fintype.card w'.D : ℝ) = inst_normalized_inverse_data_linear := by exact_mod_cast w'.card_eq_finrank_1.trans h_le_6417.symm
  have h_le_5071 : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast exists_normalized_moment_derivative
  have h_loc_24966 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.radial_contraction.initial_index_pos_1
  have h_le_4931 : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [h_loc_24966]) (by rw [h_arg_9300]; exact h_loc_17586)).trans h_le_8123
  obtain ⟨e, v₁, add_le_pow_add_succ, hv₁, hlo_100, h_arg_4247, h_loc_5603, h_arg_8668, h_le_7206, h_arg_5439, h_arg_7832⟩ :=
    LogExp_3.exists_log_scale_sequence (a := block_matrix_complexity_bound) h_le_5071 pol_110 h_loc_3901 w'.radial_contraction.initial_index_pos_1 h_lt_913 h_le_4931 h_loc_3903
  obtain ⟨representation_mem_of_pair, h_loc_18040⟩ : ∃ n : ℕ, n = add_le_pow_add_succ (2 * m) := ⟨_, rfl⟩
  have h_loc_7826 : (N₀ : ℝ) ≤ representation_mem_of_pair := by rw [h_loc_18040]; exact h_arg_5439 _
  have h_loc_24258 : (1 : ℝ) ≤ representation_mem_of_pair := (by exact_mod_cast h_lt_913 : (1 : ℝ) ≤ N₀).trans h_loc_7826
  have h_le_7836 : Real.log representation_mem_of_pair ≤ m * ℓ ^ 2 := by
    have height_cons_one_le_sum : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (h_loc_18580 block_matrix_complexity_bound)
    have h_lt_64 : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [h_loc_24966]) (by positivity)) height_cons_one_le_sum
    have h3 := h_le_7206 (2 * m)
    push_cast at h3
    rw [h_loc_18040, h_arg_7832]
    exact LogExp_3.log_exponential_parameter_estimate h_loc_15917 h_lt_64 (by linarith only [h_loc_22389, h_lt_89 4]) hX1 h_le_5071 hNX h_arg_5588
      (by rw [Real.log_pow]; exact h_loc_13096 _ (by omega)) h_le_3053 h_le_5005 h_le_1294 hu1 h3 h_mem_57
  have h_le_7963 : 0 ≤ Real.log representation_mem_of_pair := Real.log_nonneg h_loc_24258
  have h_le_8488 : Real.log representation_mem_of_pair ≤ T := (h_le_7836.trans h_loc_21679).trans h_loc_2293
  have h_loc_23701 : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm h_loc_21679 (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, h_loc_21945]
  have h_loc_4571 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← int_109, w'.card_eq_finrank_1, ← h_le_6417]
    calc (4 * Z) ^ inst_normalized_inverse_data_linear ≤ ((m : ℝ) ^ (4 * B + 5)) ^ inst_normalized_inverse_data_linear :=
          pow_le_pow_left₀ (by linarith only [h_loc_22389, h_lt_89 4]) h_arg_5588 inst_normalized_inverse_data_linear
      _ = (m : ℝ) ^ ((4 * B + 5) * inst_normalized_inverse_data_linear) := by rw [← pow_mul]
      _ ≤ T := h_loc_1774 _ (by omega)
  have h_loc_18510 : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← int_109]
    have := mul_le_mul_of_nonneg_right h_loc_21483 hu0.le
    linarith only [this, h_loc_15358, h_loc_22389]
  have h_le_6737 : w.extension_set_of_finset ≤ ℓ := by
    calc w.extension_set_of_finset = Real.log (Real.exp w.extension_set_of_finset) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) h_le_6121
      _ ≤ ℓ := h_le_8123
  have h_loc_7584 : ∀ j : ℕ, 0 ≤ (T ^ h_le_4317 * T) ^ j := fun j => (pow_pos (mul_pos (h_loc_18580 h_le_4317) adj_101) j).le
  have h_le_6693 : 0 ≤ (T ^ h_le_4317 * T ^ prime_bound_condition_1) ^ cH := (pow_pos (mul_pos (h_loc_18580 h_le_4317) (h_loc_18580 prime_bound_condition_1)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ prime_bound_condition_1, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, add_le_pow_add_succ := add_le_pow_add_succ, representation_mem_of_pair := representation_mem_of_pair,
      n_eq := h_loc_15877, n₁ := h_loc_17953, ω₁ := h_loc_14336.trans h_arg_14006.symm, T₁ := h_loc_24037.trans h_loc_24336.symm,
      e₁ := h_loc_7839.trans h_le_574.symm, τ₁ := h_arg_2089.trans h_arg_8192.symm, G₁ := h_le_5345.trans h_loc_9310.symm,
      lo₁ := h_arg_6609.trans h_arg_5040.symm, Y₁ := h_loc_18984.trans h_arg_8166.symm,
      modulus_eq_prod := hN₀, factor_eq_prime_prod := hlo_100, eq_mul_factor := h_loc_18040, sequence_pos := h_arg_4247, eq_ceil_pow := by rw [h_loc_24336]; exact hv₁,
      prime_power_scale_le := fun n _ => by rw [h_loc_24336]; exact h_loc_5603 n, eqv_mono := fun n hn => h_arg_8668 hn,
      small_degree_bound := fun n _ => h_le_7206 n, exponent_le := h_loc_4755, two_le_level := h_le_7047,
      scale_bounds_1 := by rw [h_arg_8166, h_arg_5040]; linarith only [h_loc_2484], scale_bounds := h_loc_2028 c' (by omega) hP1,
      extension_set_le := by rw [h_arg_8247]; exact h_le_6737, parameter_eq := by rw [h_arg_8166]; exact h_loc_3706, ell_le_m := h_ne_zero_152, length_pow_le := h_cont_3,
      scale_eq_4 := by rw [h_mem_1242]; exact h_le_7873, logarithmic_bound_2 := by rw [h_mem_1242]; exact h_arg_9554,
      exp_growth_le := by
        rw [h_lt_389, h_mem_1242, h_loc_8429]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ h_le_4317 * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ h_le_4317 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ h_le_4317 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_loc_18580 h_le_4317).le,
      pow_le_scale := by rw [h_loc_24336]; exact h_loc_1774 c' (by omega),
      scale_product_le_pow := by rw [h_arg_8166, h_lt_389, h_loc_24336]; exact (h_arg_7650 _ (h_loc_7584 c') hP1).trans h_loc_7826, mul_log_base_le := h_le_7836,
      indexed_scale_bounds := fun n _ => by
        rw [h_arg_8166, h_lt_389, h_loc_24336]
        exact ⟨(h_loc_11246 _ (h_loc_7584 c') hP1).trans (h_arg_5439 n), h_loc_12948.trans (h_arg_5439 n)⟩,
      block_scale_bounds := h_loc_2028 block_matrix_complexity_bound (by omega) hP2, log_bound_6 := by rw [h_loc_24336, h_mem_1242]; exact h_loc_17807, ideal_factor_eq_one := hsplit,
      modulus_le_two_mul_pow := by rw [h_loc_24336]; exact h_loc_17165, filtration_mono := by rw [h_loc_8429]; exact hKL, exp_eta_le_discounted_base := by rw [h_mem_1242, h_loc_24336]; exact h_loc_306,
      exp_scale_bounds := by rw [h_mem_1242]; exact ⟨h_le_5332, h_ne_zero_401⟩, prime_power_window_1 := fun Q hQ => (hQs Q hQ).1,
      mem_moduli_bounds := fun Q hQ => by rw [← int_109]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      modulus_bound_pow_card_le_time := by rw [h_loc_24336]; exact h_loc_4571,
      scale_le_prod := by
        rw [h_arg_8166, h_lt_389, h_loc_24336, pow_mul (T ^ h_le_4317 * T) block_matrix_complexity_bound]
        exact h_loc_6005 _ (pow_nonneg (h_loc_7584 block_matrix_complexity_bound) _) (pow_le_pow_left₀ (h_loc_7584 block_matrix_complexity_bound) hP2 _),
      card_mul_quadratic_weight_le_time := by rw [h_loc_24336]; exact h_loc_23701,
      le_three_mul_of_two_le_genus := by
        rw [h_lt_389]; exact (pow_le_pow_left₀ hu0.le h_loc_24987 _).trans (h_le_3913 _ _ (by omega)),
      exceptional_generator_bound := by
        rw [h_lt_389, h_mem_1242, h_loc_9310]
        exact (power_error_absorption hu0.le h_loc_24987 (by linarith only [h_le_7171]) h_loc_1940.le h_le_4120 h_le_7963 h_le_8488 h_ne_zero_134
          (h_cont_3.trans h_loc_24987)).trans (h_le_3913 _ TorsionUniformization_1 (by omega)),
      depth_le := by
        rw [h_lt_389, h_mem_1242, h_loc_24336]
        exact scaled_product_le_mul (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [h_loc_21483, h]) hu0 (h_loc_18580 h_le_4317).le h_loc_1940.le double_block_equiv_1 (h_loc_1774 _ (by omega)),
      exp_growth_le_scale := by
        rw [h_lt_389, h_mem_1242, h_loc_24336]
        exact LogExp_3.scaled_error_le_of_pow_le h_lt_332 (h_loc_18580 h_le_4317).le h_loc_1940.le double_block_equiv_1 (h_loc_1774 _ (by omega)),
      scale_le_aux := by rw [h_loc_24336]; exact h_mem_380, inv_aux_le_error := by rw [h_le_574], admissible_aux_scale := h_loc_22458,
      beta_mul_aux_pow_le := by rw [h_lt_389, h_loc_9310]; exact h_loc_4302.trans h_le_5277,
      tau_le_inv_pow := by rw [h_arg_8192]; exact inv_anti₀ (pow_pos (h_loc_18580 prime_bound_condition_1) cH) h_le_2289, inv_beta_le_tau := by rw [h_lt_389, h_arg_8192],
      modified_scale_product_le_pow := by rw [h_arg_8166, h_lt_389]; exact (h_arg_7650 _ h_le_6693 h_loc_4302).trans h_loc_7826,
      modified_scale_le_pow := fun n _ => by rw [h_arg_8166, h_lt_389]; exact (h_loc_11246 _ h_le_6693 h_loc_4302).trans (h_arg_5439 n),
      log_modulus_le_2 := by rw [h_mem_1242]; exact h_arg_5413, eta_le_inv := by rw [h_mem_1242]; exact h_mem_151,
      log_scale_le_2 := by rw [h_loc_24336]; exact h_loc_3903, log_scale_le_1 := by rw [h_lt_389, h_loc_24336]; exact h_le_8835,
      two_le_exp_mul_eta := by rw [h_mem_1242]; exact h_le_8677,
      quadratic_size_bound := h_loc_18510 }, hℓ.le⟩

end com_125.Field.Quantitative_1
