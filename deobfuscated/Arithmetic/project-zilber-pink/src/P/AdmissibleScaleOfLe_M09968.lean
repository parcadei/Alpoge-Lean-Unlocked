module

public import P.LocalExponentSumSubCorrection_M52190

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.LogarithmicSums_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis
theorem card_mul_le_mul_cube {T : ℝ} (hT : 100 ≤ T) : T ≤ T ^ 3 := by
  nlinarith [mul_pos (by linarith : (0:ℝ) < T) (by linarith : (0:ℝ) < T)]

theorem double_and_cube_le_pow {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (c : ℕ) :
    2 * T ≤ (β * T) ^ (c + 3) ∧ T ^ 3 ≤ (β * T) ^ (c + 3) := by
  have h0 : (0:ℝ) ≤ T := by linarith
  have h1 : T ≤ β * T := by nlinarith
  have h3 : T ^ 3 ≤ (β * T) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : (β * T) ^ 3 ≤ (β * T) ^ (c + 3) := pow_le_pow_right₀ (by nlinarith) (by omega)
  refine ⟨?_, h3.trans h4⟩
  have h_loc_10516 : 100 * T ≤ T * T := by nlinarith
  have h5 : T ^ 3 = T * T * T := by ring
  have abv_100 : 2 * T ≤ T ^ 3 := by nlinarith
  linarith

theorem inv_pow_le_inv_cube {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) : (T ^ (3 * cS + 3))⁻¹ ≤ 1 / T ^ 3 := by
  rw [one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))

theorem inv_pow_le_fourth_power {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) :
    (T ^ (4 * (3 * cS + 30) + 4))⁻¹ ≤ ((T ^ (3 * cS + 3))⁻¹ / T ^ 3) ^ 4 := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))

theorem inverse_power_bounds_1 {T : ℝ} (hT : 100 ≤ T) (cS : ℕ) :
    (T ^ 30)⁻¹ ≤ 1 / (2 * T) ∧ (T ^ (12 * cS + 130))⁻¹ ≤ ((T ^ 30)⁻¹ / (2 * T)) ^ 4 := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have h0 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_⟩
  · rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have : 2 * T ≤ T ^ 2 := by nlinarith
    exact this.trans (pow_le_pow_right₀ h1 (by norm_num))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have h_lt_382 : (16:ℝ) ≤ T ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 6
      norm_num at this; linarith
    calc (T ^ 30 * (2 * T)) ^ 4 = 16 * T ^ 124 := by ring
      _ ≤ T ^ 6 * T ^ 124 := by gcongr
      _ = T ^ 130 := by ring
      _ ≤ T ^ (12 * cS + 130) := pow_le_pow_right₀ h1 (by omega)

theorem admissible_scale_of_le {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : AdmissibleScale c sc g sc.T) (hc : c' ≤ c) :
    AdmissibleScale c' sc g sc.T := by
  obtain ⟨hK, hE, h_loc_22088, hlo, hΛ, log_height_nat_cast_le_finrank_mul, h_loc_5707, hY⟩ := h
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨hK, hE, (pow_le_pow_right₀ pol_110 hc).trans h_loc_22088, (pow_le_pow_right₀ h_mem_2083 hc).trans hlo,
    (pow_le_pow_right₀ h_mem_2083 hc).trans hΛ, log_height_nat_cast_le_finrank_mul, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_loc_5707 P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ pol_110 hc)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem admissible_scale_cube {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : AdmissibleScale c sc g sc.T) (hc : 3 * c' ≤ c) :
    AdmissibleScale c' sc g (sc.T ^ 3) := by
  obtain ⟨hK, hE, h_loc_22088, hlo, hΛ, log_height_nat_cast_le_finrank_mul, h_loc_5707, hY⟩ := h
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have combined_bound_eq : sc.T ≤ sc.T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_14487 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
    rw [mul_pow]
    have : g.β ≤ g.β ^ 3 := le_self_pow₀ h_le_1699 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ten_101 : (g.β * sc.T ^ 3) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 3) ^ c' ≤ ((g.β * sc.T) ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h_loc_14487 _
      _ = (g.β * sc.T) ^ (3 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 hc
  have hme_102 : (sc.T ^ 3) ^ c' ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ pol_110 hc
  refine ⟨hK.trans combined_bound_eq, hE.trans combined_bound_eq, hme_102.trans h_loc_22088, ten_101.trans hlo, ten_101.trans hΛ, log_height_nat_cast_le_finrank_mul, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_loc_5707 P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c')⁻¹ := inv_anti₀ (by positivity) hme_102
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem support_inside_scale_interval {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} {T lo : ℝ} (ha : g.is_ball_bound a) (hβ : 1 ≤ g.β)
    (hK : Real.exp (g.K * g.η) ≤ T) (hlo : g.β * T < lo) : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo := by
  intro m μ eva_108
  by_cases hex : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨h1, h2⟩ := hμ
    have he0 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
    refine ⟨lt_of_le_of_lt (by nlinarith) h1, lt_of_le_of_lt (h2.trans ?_) hlo⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine (Real.exp_le_exp.2 ?_).trans hK
    have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  · simp only [not_exists, not_and] at hex
    exact absurd (ha.2 m μ hex) eva_108

theorem admissible_scale_le {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : AdmissibleScale c sc g sc.T) (hc : 1 ≤ c) : sc.T ≤ sc.Y := by
  obtain ⟨_, _, h_loc_22088, hlo, _, _, _, _⟩ := h
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have eva_108 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [hS, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P, hP⟩ := eva_108
  obtain ⟨h1, h2⟩ := sc.exists_computable_growth_exponent P hP
  calc sc.T ≤ g.β * sc.T := by nlinarith
    _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
    _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 hc
    _ ≤ sc.lo := hlo
    _ ≤ sc.Y := h1.trans h2

theorem scale_product_le_log_modulus {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : AdmissibleScale c sc g sc.T) (hc : 1 ≤ c) {q : ℕ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) : sc.n * g.K * g.η ≤ Real.log q := by
  have h_loc_12477 := admissible_scale_le h hc
  obtain ⟨_, hE, h_loc_22088, _, _, _, _, _⟩ := h
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_12435 : (g.K : ℝ) * g.η ≤ Real.log sc.T := (Real.le_log_iff_exp_le adj_101).2 hE
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_loc_13118 : 0 < sc.Y ^ sc.n := pow_pos h_mem_1528 _
  have h_loc_4191 : sc.Y ^ sc.n ≤ q := le_trans (le_mul_of_one_le_right h_loc_13118.le (one_le_pow₀ h_mem_2083)) hq
  calc (sc.n : ℝ) * g.K * g.η = sc.n * (g.K * g.η) := by ring
    _ ≤ sc.n * Real.log sc.T := mul_le_mul_of_nonneg_left h_loc_12435 (Nat.cast_nonneg _)
    _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left (Real.log_le_log adj_101 h_loc_12477) (Nat.cast_nonneg _)
    _ = Real.log (sc.Y ^ sc.n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log h_loc_13118 h_loc_4191

theorem sum_add_le_cube {σ : Type} [Fintype σ] {T : ℝ} (hT : 100 ≤ T) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (f g : σ → ℝ) (hf : ∀ α, f α ≤ T) (hg : ∀ α, g α ≤ T) : ∑ α, (f α + g α) ≤ T ^ 3 := by
  calc ∑ α, (f α + g α) ≤ ∑ _α : σ, 2 * T := Finset.sum_le_sum fun α _ => by linarith [hf α, hg α]
    _ = (Fintype.card σ : ℝ) * (2 * T) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ T * (2 * T) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ T * (T * T) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ = T ^ 3 := by ring



theorem scaled_pow_twenty_le {T β Λ : ℝ} {ch cS : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ) :
    ((β * T) ^ (2 * ch + 3 * cS + 40) / (T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ Λ := by
  have adj_101 : (0:ℝ) ≤ T := by linarith
  have h_loc_8028 : T ≤ β * T := le_mul_of_one_le_left adj_101 hβ
  have hx : 1 ≤ β * T := by linarith
  rw [div_inv_eq_mul]
  calc ((β * T) ^ (2 * ch + 3 * cS + 40) * T ^ (3 * cS + 3)) ^ 20
      ≤ ((β * T) ^ (2 * ch + 3 * cS + 40) * (β * T) ^ (3 * cS + 3)) ^ 20 := by gcongr
    _ = (β * T) ^ ((2 * ch + 3 * cS + 40 + (3 * cS + 3)) * 20) := by rw [← pow_add, ← pow_mul]
    _ ≤ (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ hx (by omega)
    _ ≤ Λ := hΛ

theorem small_error_ratio_bound {T β Λ G e : ℝ} {ch cS : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ)
    (h_loc_10555 : (G / e) ^ 20 ≤ Λ) (he0 : 0 < e) (he : e ≤ (T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000))⁻¹) (hG : 0 ≤ G) :
    (max G ((β * T) ^ (2 * ch + 3 * cS + 40)) / (T ^ 30)⁻¹) ^ 20 ≤ Λ := by
  have adj_101 : (0:ℝ) ≤ T := by linarith
  have h_loc_8028 : T ≤ β * T := le_mul_of_one_le_left adj_101 hβ
  have hx : 1 ≤ β * T := by linarith
  have h_lt_1099 : T ^ 30 ≤ e⁻¹ := by
    calc T ^ 30 ≤ T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = ((T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ e⁻¹ := inv_anti₀ he0 he
  rw [div_inv_eq_mul]
  rcases le_total G ((β * T) ^ (2 * ch + 3 * cS + 40)) with h | h
  · rw [max_eq_right h]
    calc ((β * T) ^ (2 * ch + 3 * cS + 40) * T ^ 30) ^ 20
        ≤ ((β * T) ^ (2 * ch + 3 * cS + 40) * (β * T) ^ 30) ^ 20 := by gcongr
      _ = (β * T) ^ ((2 * ch + 3 * cS + 40 + 30) * 20) := by rw [← pow_add, ← pow_mul]
      _ ≤ (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ hx (by omega)
      _ ≤ Λ := hΛ
  · rw [max_eq_left h]
    calc (G * T ^ 30) ^ 20 ≤ (G * e⁻¹) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg hG (by positivity)) (mul_le_mul_of_nonneg_left h_lt_1099 hG) 20
      _ = (G / e) ^ 20 := by rw [div_eq_mul_inv]
      _ ≤ Λ := h_loc_10555

theorem finite_scale_polynomial_bound {T β Λ : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) :
    8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
        Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * ch + 3 * cS + 40) ∧
    N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
      ≤ (β * T) ^ (2 * ch + 3 * cS + 40) := by
  have adj_101 : (0:ℝ) < T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have h_loc_8028 : T ≤ β * T := le_mul_of_one_le_left adj_101.le hβ
  have hx1 : 1 ≤ β * T := pol_110.trans h_loc_8028
  have h_le_4468 : 4 ≤ β * T := by linarith
  have h_loc_2944 : 100 ≤ β * T := by linarith
  have h_le_4924 : ∀ a : ℕ, T ^ a ≤ (β * T) ^ a := fun a => pow_le_pow_left₀ adj_101.le h_loc_8028 a
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ pol_110
  have lie_103 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h_loc_1546 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hM : (N:ℝ) * (T ^ ch + 2) ≤ 9 * T ^ (ch + 1) := by
    calc (N:ℝ) * (T ^ ch + 2) ≤ (3 * T) * (3 * T ^ ch) := by gcongr; linarith
      _ = 9 * T ^ (ch + 1) := by ring
  have first_period_eq : 0 < (N:ℝ) * (T ^ ch + 2) := by positivity
  have h_lt_325 : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have h1 : (1:ℝ) ≤ T ^ (3 * cS + 30) := one_le_pow₀ pol_110
    have h2 : (1:ℝ) ≤ 2 * (N * (T ^ ch + 2)) := by nlinarith
    nlinarith
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ 18 * T ^ (ch + 3 * cS + 31) := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    calc 2 * (N * (T ^ ch + 2)) * T ^ (3 * cS + 30) ≤ 2 * (9 * T ^ (ch + 1)) * T ^ (3 * cS + 30) := by gcongr
      _ = 18 * T ^ (ch + 3 * cS + 31) := by ring
  have hNB : (N:ℝ) * (β * T ^ ch) ≤ 3 * (β * T) ^ (2 * ch + 3 * cS + 36) := by
    calc (N:ℝ) * (β * T ^ ch) ≤ (3 * T) * (β * T ^ ch) := by gcongr
      _ = 3 * (β * T ^ (ch + 1)) := by ring
      _ ≤ 3 * (β ^ (ch + 1) * T ^ (ch + 1)) := by
          gcongr; exact le_self_pow₀ hβ (by omega)
      _ = 3 * (β * T) ^ (ch + 1) := by rw [mul_pow]
      _ ≤ 3 * (β * T) ^ (2 * ch + 3 * cS + 36) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (by norm_num)
  have contains_special_linear_2 : 2000 * (N:ℝ) * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
      ≤ (β * T) ^ (2 * ch + 3 * cS + 36) := by
    have combined_bound_eq : (972000:ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3
      norm_num at this; linarith
    calc 2000 * (N:ℝ) * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
        ≤ 2000 * (3 * T) * (9 * T ^ (ch + 1)) * (18 * T ^ (ch + 3 * cS + 31)) := by gcongr
      _ = 972000 * T ^ (2 * ch + 3 * cS + 33) := by ring
      _ ≤ T ^ 3 * T ^ (2 * ch + 3 * cS + 33) := by gcongr
      _ = T ^ (2 * ch + 3 * cS + 36) := by ring
      _ ≤ (β * T) ^ (2 * ch + 3 * cS + 36) := h_le_4924 _
  have hQ : (N:ℝ) * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
      Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * ch + 3 * cS + 37) := by
    calc _ ≤ 3 * (β * T) ^ (2 * ch + 3 * cS + 36) + (β * T) ^ (2 * ch + 3 * cS + 36) := add_le_add hNB contains_special_linear_2
      _ = 4 * (β * T) ^ (2 * ch + 3 * cS + 36) := by ring
      _ ≤ (β * T) * (β * T) ^ (2 * ch + 3 * cS + 36) := by gcongr
      _ = (β * T) ^ (2 * ch + 3 * cS + 37) := by ring
  have h_ne_zero_368 : 0 ≤ (N:ℝ) * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
      Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hden : ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 = (8 * T ^ (9 * cS + 9))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, mul_inv, div_eq_mul_inv]
      norm_num
      rw [show (3 * cS + 3) * 3 = 9 * cS + 9 by ring]; ring
    rw [hden, div_inv_eq_mul]
    have size_le_theta_pow : (N:ℝ) ^ 3 ≤ 27 * T ^ 3 := by
      calc (N:ℝ) ^ 3 ≤ (3 * T) ^ 3 := pow_le_pow_left₀ lie_103 hN 3
        _ = 27 * T ^ 3 := by ring
    have h_lt_190 : (15552:ℝ) ≤ (β * T) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) h_loc_2944 3
      norm_num at this; linarith
    calc 8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + 2000 * N * (N * (T ^ ch + 2)) *
          Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) * (8 * T ^ (9 * cS + 9))
        ≤ 8 * (9 * T ^ (ch + 1)) * (27 * T ^ 3) * (β * T) ^ (2 * ch + 3 * cS + 37) * (8 * T ^ (9 * cS + 9)) := by
          gcongr
      _ = 15552 * T ^ (ch + 9 * cS + 13) * (β * T) ^ (2 * ch + 3 * cS + 37) := by ring
      _ ≤ (β * T) ^ 3 * (β * T) ^ (ch + 9 * cS + 13) * (β * T) ^ (2 * ch + 3 * cS + 37) := by
          gcongr
      _ = (β * T) ^ (3 * ch + 12 * cS + 53) := by ring
      _ ≤ (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := hΛ
  · have h1 : (N:ℝ) * (T ^ (3 * cS + 30))⁻¹ ≤ 1 / 20 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : T * T ≤ T ^ (3 * cS + 30) := by
        rw [← pow_two]; exact pow_le_pow_right₀ pol_110 (by omega)
      nlinarith
    have h2 : (T ^ (3 * cS + 3))⁻¹ ≤ 1 / 10 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have : T ≤ T ^ (3 * cS + 3) := le_self_pow₀ pol_110 (by omega)
      norm_num; linarith
    linarith
  · have hsplit : (T ^ (3 * cS + 30))⁻¹ = (T ^ (3 * cS + 3))⁻¹ * (T ^ 27)⁻¹ := by
      rw [show 3 * cS + 30 = (3 * cS + 3) + 27 by ring, pow_add, mul_inv]
    have h_loc_20381 : 41 * (N:ℝ) * (T ^ 27)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h3 : T * T * T ≤ T ^ 27 := by
        rw [show T * T * T = T ^ 3 by ring]; exact pow_le_pow_right₀ pol_110 (by omega)
      have h_loc_10516 : 10000 ≤ T * T := by nlinarith
      nlinarith
    have hu : 0 < (T ^ (3 * cS + 3))⁻¹ := by positivity
    rw [hsplit]
    nlinarith
  · calc 2 * ((N:ℝ) * (T ^ ch + 2)) ≤ 2 * (9 * T ^ (ch + 1)) := by gcongr
      _ = 18 * T ^ (ch + 1) := by ring
      _ ≤ (β * T) * (β * T) ^ (ch + 1) := mul_le_mul (by linarith) (h_le_4924 _) (by positivity) (by positivity)
      _ = (β * T) ^ (ch + 2) := by ring
      _ ≤ (β * T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hx1 (by omega)
  · exact hQ.trans (pow_le_pow_right₀ hx1 (by omega))


end com_125.LogarithmicSums_1
