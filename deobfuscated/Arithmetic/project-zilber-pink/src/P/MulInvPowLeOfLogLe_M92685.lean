module

public import P.PeriodUniformization_M53389
public import P.FiniteResidueFamilyBound_M07498
public import P.FamilyBoundComponent_M47793

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
namespace ResidueWeight
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem weighted_scale_product_bound {G x fin_100 R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (h_loc_8028 : T ≤ x) (hG : T ≤ G)
    (h_measurable_7 : fin_100 ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (fin_100 * G + R) + (fin_100 * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have h_ne_zero_1100 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have polynomial_relation_iff : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_8028 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have h_loc_24887 : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 continuous_matrix_eq
  have h_le_4456 : fin_100 * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (h_measurable_7.trans hy2) (by linarith)
  nlinarith

theorem polynomial_sum_le_pow {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (h_loc_8028 : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have h_ne_zero_1100 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem add_two_le_next_pow_1 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have pol_110 : 1 ≤ T := by linarith
  have h_le_3122 : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ pol_110 (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem scaled_error_le_one_div_fifty {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have pol_110 : 1 ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have h_loc_1249 := add_two_le_next_pow_1 hT hk
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have h_le_5657 : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ pol_110 (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right h_loc_1249 (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_5657
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have val_151 : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have polynomial_relation_iff : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have h_le_3347 : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ h_le_3902]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem large_parameter_ratio_bound_1 {T β G e Λ fin_100 : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (h_le_2307 : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (h_loc_5913 : T ≤ G) (h_arg_13836 : (G / e) ^ 20 ≤ Λ) (h_loc_14104 : (β * T) ^ c ≤ Λ)
    (h_le_7560 : 0 ≤ fin_100) (h_measurable_7 : fin_100 ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((fin_100 * G + R₀) + (fin_100 * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hme_102 : 1 ≤ T ^ c := one_le_pow₀ pol_110
  have h_le_1699 : 1 ≤ β := hme_102.trans hβ
  have h_loc_8028 : T ≤ β * T := le_mul_of_one_le_left (by linarith) h_le_1699
  have hx1 : 1 ≤ β * T := by linarith
  have h_le_655 : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans h_loc_14104
  have hle_115 : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) h_loc_8028 190).trans h_le_655
  have h_le_3902 : 0 ≤ Λ := le_trans (by positivity) hle_115
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ hme_102)
  have hne_106 : 0 ≤ G := by linarith
  have h_loc_10555 : G ≤ G / e := le_div_self hne_106 he0 he1
  have h_loc_1249 := add_two_le_next_pow_1 hT hk
  have h_loc_3387 : (k : ℝ) + 2 ≤ (β * T) ^ 62 := h_loc_1249.trans (pow_le_pow_left₀ (by linarith) h_loc_8028 62)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_2926 : β ≤ β ^ 2 := by nlinarith
  have h_le_8796 : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ h_le_1699 (show 1 ≤ 6 by norm_num)
  have h_le_4462 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ h_le_1699 (by norm_num)
  have polynomial_relation_iff : (0 : ℝ) ≤ T ^ 2 := by positivity
  have matrix_submodule_eq : (0 : ℝ) ≤ T ^ 6 := by positivity
  have h_le_1887 : fin_100 ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact h_measurable_7.trans (mul_le_mul_of_nonneg_right h_loc_2926 polynomial_relation_iff)
  have h_loc_15028 : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right h_le_8796 matrix_submodule_eq]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right h_le_4462 matrix_submodule_eq
  have h_le_3716 : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := weighted_scale_product_bound (c' := c') hT h_loc_8028 h_loc_5913 h_le_1887 h_loc_15028
    have h_ne_zero_861 : 0 ≤ ((k : ℝ) + 2) * ((fin_100 * G + R₀) + (fin_100 * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((fin_100 * G + R₀) + (fin_100 * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((fin_100 * G + R₀) + (fin_100 * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have h_ne_zero_77 := pow_le_pow_left₀ h_ne_zero_861 hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ hne_106 h_loc_10555 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul h_arg_13836 h_loc_14104 (by positivity) h_le_3902
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_le_3902 ((pow_le_pow_left₀ (by positivity) h_ne_zero_77 2).trans hsq)
  · have hS := polynomial_sum_le_pow (c' := c') hT h_loc_8028 hQx h_loc_15028
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := h_loc_14104
  · have h := scaled_error_le_one_div_fifty hT hk hle_115
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := scaled_error_le_one_div_fifty hT hk hle_115
    linarith


theorem sqrt_inv_even_pow {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem inv_pow_le_inv_pow {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem approximation_exponent_le_inv_pow {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    exists_uniform_approximation_exponent x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← sqrt_inv_even_pow adj_101 300]
    exact Real.sqrt_le_sqrt hx
  have hH := MeasuredFinset.binary_entropy_le_sqrt hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have h_loc_17159 : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := inv_pow_le_inv_pow pol_110 (by norm_num)
  have h_le_2275 : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := inv_pow_le_inv_pow pol_110 (by norm_num)
  have h_lt_15 : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have h_loc_5571 : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ pol_110 (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold exists_uniform_approximation_exponent
  rw [← sqrt_inv_even_pow adj_101 122]
  exact Real.sqrt_le_sqrt hS

theorem mul_inv_pow_le_of_log_le {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem mul_pow_le_pow_of_lt {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem le_pow_of_base_exponent_le {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem residue_count_bound_of_small_error {T β h_arg_6757 : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (h_le_5679 : 0 ≤ h_arg_6757) (tau_le : h_arg_6757 ≤ (T ^ 900)⁻¹) :
    residue_count_bound (β * T ^ 2) T h_arg_6757 (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * h_arg_6757 ≤ 1 / 2 := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h_le_1699 : 1 ≤ β := le_trans (one_le_pow₀ pol_110) hβ
  have h_ne_zero_1056 : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * h_arg_6757 := by positivity
  have h_le_3716 : 8 * (card : ℝ) * h_arg_6757 ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * h_arg_6757 ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have h_loc_9582 : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    mul_inv_pow_le_of_log_le (m := 600) (n := 299) adj_101 (le_pow_of_base_exponent_le (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * h_arg_6757 ≤ (T ^ 600)⁻¹ := h_le_3716.trans h_loc_9582
  refine ⟨?_, ?_⟩
  · have hF := approximation_exponent_le_inv_pow hT hx0 hx
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by positivity
    have valuation_condition_of_analytic_hypotheses : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have h_loc_4649 : (k : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (card : ℝ) * h_arg_6757) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (card : ℝ) * h_arg_6757) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (card : ℝ) * h_arg_6757) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        mul_pow_le_pow_of_lt (m := 8) (n := 21) adj_101.le (le_pow_of_base_exponent_le (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (card : ℝ) * h_arg_6757) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have h_loc_24455 : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := mul_pow_le_pow_of_lt (m := 125) (n := 65) adj_101.le (le_pow_of_base_exponent_le (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have h_loc_21370 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ pol_110
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have h_loc_8601 : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := mul_pow_le_pow_of_lt (m := 96) (n := 2) adj_101.le (le_pow_of_base_exponent_le (n := 2) hT (by norm_num) (by norm_num))
      have h_loc_24725 : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ pol_110 (by norm_num)) hβ
      have nor_101 : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have matrix_submodule_bound_combined : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := mul_pow_le_pow_of_lt (m := 5) (n := 24) adj_101.le (le_pow_of_base_exponent_le (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have integral_base_of_positive_level : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ h_le_1699
      have h_loc_21370 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ pol_110
      nlinarith
    have valuation_of_lie_reduction_1 : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := mul_pow_le_pow_of_lt (m := 29) (n := 1) adj_101.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : residue_count_bound (β * T ^ 2) T h_arg_6757 (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (card : ℝ) * h_arg_6757) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold residue_count_bound residue_error_bound; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact le_pow_of_base_exponent_le (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem small_error_scale_estimate {T e τ Alg_100 bounded_range_condition k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ T ^ 61) (tan_101 : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < Alg_100) (h_loc_7919 : Alg_100 * T ^ c ≤ bounded_range_condition) : τ / 4 + (k + 2 + q) * Alg_100 / bounded_range_condition ≤ (T ^ 900)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hme_102 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
  have h_le_6305 : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have he1 : e ≤ 1 := he.trans h_le_6305
  have h_loc_6344 : e / T ≤ e := div_le_self he0.le pol_110
  have h_le_8340 : 0 ≤ e / T := by positivity
  have h_loc_487 : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one h_le_8340 (h_loc_6344.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := h_loc_6344
  have hP : 0 < T ^ c := by positivity
  have lie_103 : 0 < bounded_range_condition := lt_of_lt_of_le (by positivity) h_loc_7919
  have h2 : (k + 2 + q) * Alg_100 / bounded_range_condition ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ lie_103]
    calc (k + 2 + q) * Alg_100 = (k + 2 + q) * (T ^ c)⁻¹ * (Alg_100 * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * bounded_range_condition := by gcongr
  have prime_measure_eq_4 : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ pol_110 (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := mul_pow_le_pow_of_lt (m := 61) (n := 39) adj_101.le (le_pow_of_base_exponent_le (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have h_loc_21473 : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [h_loc_21473]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have h_le_798 : 1 ≤ T ^ 61 := one_le_pow₀ pol_110
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * Alg_100 / bounded_range_condition ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [h_loc_487.trans (he.trans hme_102)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end ResidueWeight
end com_125
