module
public import P.AuxiliaryParameterEqZero_M08064

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1

def approximation_cutoff (γ e : ℝ) : ℕ := integer_cutoff γ e + 2

def exponential_scale (γ e : ℝ) (i : ℕ) : ℝ := (approximation_cutoff γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def exponential_rate (γ e : ℝ) : ℝ := 1 - 1 / (2 * (approximation_cutoff γ e : ℝ) ^ 2)

namespace InjectiveCommutingContraction

theorem pos_part_sub_le {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem auxiliary_parameters_succ_1 (γ e : ℝ) (N : ℕ) : exists_uniform_auxiliary_parameters γ e (N + 1) = exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e N) :=
  Function.iterate_succ_apply' (exists_aeval_compatible_specialization γ e) N 0

theorem indexed_difference_average {γ e : ℝ} {om mem_domain_of_image_mem : ℕ → ℝ} (h : om ≤ mem_domain_of_image_mem) (i : ℕ) :
    exists_aeval_compatible_specialization γ e mem_domain_of_image_mem i - exists_aeval_compatible_specialization γ e om i ≤
      ((mem_domain_of_image_mem (i - 1) - om (i - 1)) + 2 * (mem_domain_of_image_mem i - om i) + (mem_domain_of_image_mem (i + 1) - om (i + 1))) / 4 := by
  have hp : weighted_sequence_term γ mem_domain_of_image_mem i - weighted_sequence_term γ om i = mem_domain_of_image_mem (i - 1) - om (i - 1) := by
    unfold weighted_sequence_term
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : function_adjusted_bound γ e mem_domain_of_image_mem i - function_adjusted_bound γ e om i ≤ ((mem_domain_of_image_mem (i - 1) - om (i - 1)) + (mem_domain_of_image_mem i - om i)) / 2 := by
    unfold function_adjusted_bound
    have h1 := h i
    have h2 := h (i - 1)
    have := pos_part_sub_le (a := (weighted_sequence_term γ mem_domain_of_image_mem i + mem_domain_of_image_mem i) / 2 - e) (b := (weighted_sequence_term γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : adjusted_scale_bound e mem_domain_of_image_mem i - adjusted_scale_bound e om i ≤ ((mem_domain_of_image_mem i - om i) + (mem_domain_of_image_mem (i + 1) - om (i + 1))) / 2 := by
    unfold adjusted_scale_bound
    have h1 := h i
    have h2 := h (i + 1)
    have := pos_part_sub_le (a := (mem_domain_of_image_mem i + mem_domain_of_image_mem (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold exists_aeval_compatible_specialization
  linarith

theorem coe_cutoff_eq_integer_cutoff_add_two (γ e : ℝ) : (approximation_cutoff γ e : ℝ) = integer_cutoff γ e + 2 := by
  simp only [approximation_cutoff, Nat.cast_add, Nat.cast_ofNat]

theorem exponential_scale_le_sq (γ e : ℝ) (i : ℕ) : exponential_scale γ e i ≤ (approximation_cutoff γ e : ℝ) ^ 2 := by
  simp only [exponential_scale]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem exponential_scale_nonneg {γ e : ℝ} {i : ℕ} (hi : i ≤ integer_cutoff γ e + 1) : 0 ≤ exponential_scale γ e i := by
  simp only [exponential_scale, coe_cutoff_eq_integer_cutoff_add_two]
  have hi' : (i : ℝ) ≤ integer_cutoff γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ integer_cutoff γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ integer_cutoff γ e + 2)]

theorem one_le_exponential_scale {γ e : ℝ} {i : ℕ} (hi : i ≤ integer_cutoff γ e) : 1 ≤ exponential_scale γ e i := by
  simp only [exponential_scale, coe_cutoff_eq_integer_cutoff_add_two]
  have hi' : (i : ℝ) ≤ integer_cutoff γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ integer_cutoff γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ integer_cutoff γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ integer_cutoff γ e + 1 / 2)]

theorem exponential_scale_average (γ e : ℝ) (i : ℕ) :
    (exponential_scale γ e (i - 1) + 2 * exponential_scale γ e i + exponential_scale γ e (i + 1)) / 4 =
      exponential_scale γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [exponential_scale, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [exponential_scale, Nat.add_sub_cancel]
    push_cast
    ring

theorem exponential_rate_nonneg (γ e : ℝ) : 0 ≤ exponential_rate γ e := by
  simp only [exponential_rate, coe_cutoff_eq_integer_cutoff_add_two]
  have h0 : (0 : ℝ) ≤ integer_cutoff γ e := by positivity
  have : 1 / (2 * ((integer_cutoff γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem exponential_scale_sub_half_le_rate_mul (γ e : ℝ) (i : ℕ) :
    exponential_scale γ e i - 1 / 2 ≤ exponential_rate γ e * exponential_scale γ e i := by
  have hM : 0 < (approximation_cutoff γ e : ℝ) ^ 2 := by
    rw [coe_cutoff_eq_integer_cutoff_add_two]
    positivity
  have hle := exponential_scale_le_sq γ e i
  have height_ratio_le : exponential_scale γ e i / (2 * (approximation_cutoff γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : exponential_rate γ e * exponential_scale γ e i =
      exponential_scale γ e i - exponential_scale γ e i / (2 * (approximation_cutoff γ e : ℝ) ^ 2) := by
    simp only [exponential_rate]
    ring
  linarith

theorem indexed_decay_le_of_le_cutoff_succ {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ integer_cutoff γ e + 1 →
      indexed_scale γ e i - exists_uniform_auxiliary_parameters γ e n i ≤ γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * exponential_scale γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := exponential_rate_nonneg γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : integer_cutoff γ e ≤ i
    · rw [indexed_scale_eq_zero hib, auxiliary_parameters_zero_of_cutoff hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (exponential_scale_nonneg hi)
    · push_neg at hib
      have h_loc_22908 : exists_uniform_auxiliary_parameters γ e 0 i = 0 := rfl
      rw [h_loc_22908, sub_zero, pow_zero, mul_one]
      have hsq := indexed_scale_le_sq hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have par_101 : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : indexed_scale γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (one_le_exponential_scale hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : integer_cutoff γ e ≤ i
    · rw [indexed_scale_eq_zero hib, auxiliary_parameters_zero_of_cutoff hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (exponential_scale_nonneg hi)
    · push_neg at hib
      have ht := indexed_difference_average (γ := γ) (e := e) (auxiliary_parameters_le_scale hγ he n) i
      rw [indexed_scale_fixed_point hγ he] at ht
      rw [auxiliary_parameters_succ_1]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := exponential_scale_average γ e i
      have hr := exponential_scale_sub_half_le_rate_mul γ e i
      have h_le_965 : 0 ≤ γ ^ 2 / (8 * e) * exponential_rate γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc indexed_scale γ e i - exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e n) i
          ≤ ((indexed_scale γ e (i - 1) - exists_uniform_auxiliary_parameters γ e n (i - 1)) + 2 * (indexed_scale γ e i - exists_uniform_auxiliary_parameters γ e n i) +
              (indexed_scale γ e (i + 1) - exists_uniform_auxiliary_parameters γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * exponential_scale γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * exponential_scale γ e i) +
              γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * exponential_scale γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * exponential_rate γ e ^ n *
              ((exponential_scale γ e (i - 1) + 2 * exponential_scale γ e i + exponential_scale γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * (exponential_scale γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * (exponential_rate γ e * exponential_scale γ e i) :=
            mul_le_mul_of_nonneg_left hr h_le_965
        _ = γ ^ 2 / (8 * e) * exponential_rate γ e ^ (n + 1) * exponential_scale γ e i := by ring

end InjectiveCommutingContraction

open InjectiveCommutingContraction

theorem indexed_decay_le_of_le_cutoff {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ integer_cutoff γ e) :
    indexed_scale γ e i - exists_uniform_auxiliary_parameters γ e n i ≤ γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * exponential_scale γ e i :=
  indexed_decay_le_of_le_cutoff_succ hγ he n i (by omega)

def valuation_bound_near_unity (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace InjectiveCommutingContraction

theorem exponential_rate_pow_le_inv {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_ne_zero_669 : 0 ≤ γ)
    (h_mem_1969 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : valuation_bound_near_unity B ≤ n) :
    exponential_rate γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (approximation_cutoff γ e : ℝ) with h_loc_22791
  have h_le_2509 : N = integer_cutoff γ e + 2 := coe_cutoff_eq_integer_cutoff_add_two γ e
  have hb : (integer_cutoff γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold integer_cutoff
    exact Nat.floor_le (by have := div_nonneg h_ne_zero_669 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have lie_103 : 0 < N := by rw [h_le_2509]; positivity
  have h_loc_86 : N ≤ P := by rw [h_le_2509, hP]; linarith
  have h_le_3075 : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_86 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have h_loc_7281 : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos lie_103 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos h_loc_7281
  have hρ : exponential_rate γ e = 1 - x := by simp only [exponential_rate, hx, h_loc_22791]
  have h_lt_505 : 0 ≤ 1 - x := hρ ▸ exponential_rate_nonneg γ e
  have h_le_1071 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have ten_101 : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ h_lt_505 h_le_1071 n
  rw [← Real.exp_nat_mul] at ten_101
  have h_le_3288 : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have h_lt_325 : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg h_le_3288
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (valuation_bound_near_unity B : ℝ) ≤ n := by exact_mod_cast hn
    unfold valuation_bound_near_unity at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ h_loc_7281]
    nlinarith [mul_le_mul_of_nonneg_left h_le_3075 h_lt_325]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  rw [hρ]
  exact le_trans ten_101 parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem local_log_height_sum_bound {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_ne_zero_669 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (h_mem_1969 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : valuation_bound_near_unity B ≤ n) {i : ℕ}
    (hi : i ≤ integer_cutoff γ e) :
    γ ^ 2 * exponential_rate γ e ^ n * exponential_scale γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have h_lt_117 : 0 < P := by rw [hP]; positivity
  have hR := exponential_rate_pow_le_inv hB he h_ne_zero_669 h_mem_1969 hn
  rw [← hP] at hR
  have h_le_170 : 0 ≤ exponential_scale γ e i := exponential_scale_nonneg (by omega)
  have hb : (integer_cutoff γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold integer_cutoff
    exact Nat.floor_le (by have := div_nonneg h_ne_zero_669 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have h_loc_86 : (approximation_cutoff γ e : ℝ) ≤ P := by rw [coe_cutoff_eq_integer_cutoff_add_two, hP]; linarith
  have h_loc_16527 : exponential_scale γ e i ≤ P ^ 2 :=
    le_trans (exponential_scale_le_sq γ e i) (pow_le_pow_left₀ (by positivity) h_loc_86 2)
  have s1 : γ ^ 2 * exponential_rate γ e ^ n * exponential_scale γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) h_loc_16527 h_le_170 (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have intertwine_transformed_operator : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have mul_vec_eq_zero_of_det_ne_zero : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [intertwine_transformed_operator, div_le_div_iff₀ (by positivity) (by positivity)]
    have h_loc_22332 : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have h_le_3344 : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right h_loc_22332 (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end InjectiveCommutingContraction

theorem positive_part_sq_le_of_large_index {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_ne_zero_669 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (h_mem_1969 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : valuation_bound_near_unity B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * exists_uniform_auxiliary_parameters γ e n i ∧
      8 * e * exists_uniform_auxiliary_parameters γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have h_le_8476 : 0 ≤ exists_uniform_auxiliary_parameters γ e n i := uniform_auxiliary_parameter_nonneg γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (auxiliary_parameters_le_scale h_ne_zero_669 he0 n i) (by positivity))
    (indexed_scale_le_sq h_ne_zero_669 he0 i)⟩
  have hsq := positive_part_sq_le_scale h_ne_zero_669 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ integer_cutoff γ e
    · have hr := indexed_decay_le_of_le_cutoff h_ne_zero_669 he0 n hib
      have h_le_3117 := local_log_height_sum_bound hB he h_ne_zero_669 hγ h_mem_1969 hn hib
      have h_loc_17735 : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have h_loc_9582 : 8 * e * (indexed_scale γ e i - exists_uniform_auxiliary_parameters γ e n i) ≤
          γ ^ 2 * exponential_rate γ e ^ n * exponential_scale γ e i := by
        calc 8 * e * (indexed_scale γ e i - exists_uniform_auxiliary_parameters γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * exponential_rate γ e ^ n * exponential_scale γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (exponential_rate γ e ^ n * exponential_scale γ e i) := by ring
          _ = γ ^ 2 * exponential_rate γ e ^ n * exponential_scale γ e i := by rw [h_loc_17735]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [indexed_scale_eq_zero hib.le, mul_zero] at hsq
      nlinarith

end com_125.ValuativeRankOneBounds
