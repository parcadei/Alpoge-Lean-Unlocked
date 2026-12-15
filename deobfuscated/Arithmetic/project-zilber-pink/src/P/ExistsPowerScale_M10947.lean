module
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125
open Ari_102

theorem exists_power_scale (c₁ : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℕ, ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → ∃ sc' : RationalUltrascale,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 20 ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ FiniteMeasureScaleBounds c₁ sc' g := by
  refine ⟨900 * c₁ + 100, fun sc g hR => ?_⟩
  obtain ⟨⟨he, hτ⟩, hK, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_22088, h_le_6179, h_mem_1573, hlo, h_loc_5707, hY⟩ := hR
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ pol_110 h
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_ne_zero_1056 : (0 : ℝ) < g.β := g.beta_condition
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_11765 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ h_loc_8098 h
  have h1 : (sc.T ^ 20) ^ c₁ ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) h_loc_22088
  have h2 : (sc.T ^ 20) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) h_loc_22088
  have h3 : ((sc.T ^ 20) ^ c₁) ^ 2 ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have h_loc_24669 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul]; exact hmono (by omega)
  have h_le_6610 : g.β * sc.T ^ 40 ≤ (g.β * sc.T) ^ 40 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ h_le_1699 (by norm_num)
  have h_le_4310 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ h_le_1699 (by norm_num)
  have h4 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by gcongr
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ _ := h_loc_11765 (by omega)
  have h5 : ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 = (g.β * sc.T ^ 40) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul, ← pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ 40) ^ (20 * c₁) := by gcongr
      _ = (g.β * sc.T) ^ (40 * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := h_loc_11765 (by omega)
  have h_loc_19907 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ pol_110 (by norm_num)
  have hX1 : (1 : ℝ) ≤ (sc.T ^ 20) ^ c₁ := one_le_pow₀ (one_le_pow₀ pol_110)
  have h_loc_24386 : (0 : ℝ) < (sc.T ^ 20) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have h_loc_732 : sc.T ^ 20 ≤ (sc.T ^ 20) ^ c₁ := le_self_pow₀ (one_le_pow₀ pol_110) (by omega)
  have hne_106 : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_thirtieth_power]) sc.cubic_splitting_bound
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_loc_1420 : (0 : ℝ) < sc.T ^ (900 * c₁ + 100) := pow_pos adj_101 _
  have hinv : sc.T ^ (900 * c₁ + 100) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ h_loc_1420 he0]; exact he
  have hYX : ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (900 * c₁ + 100) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have h_le_5301 : sc.T ^ 20 ≤ max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ 20 ≤ g.β * sc.T ^ 20 := le_mul_of_one_le_left (by positivity) h_le_1699
      _ ≤ (g.β * sc.T ^ 20) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := 20) pol_110]) (by omega)
  have h_le_2088 : g.β⁻¹ ≤ (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 := by
    have : (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 = ((sc.T ^ 20) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) / ((sc.T ^ 20) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans h_mem_1573
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.bound_trans_eq
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ 20) ^ c₁ * sc.G * (sc.T ^ 20) ^ c₁ * sc.e = sc.G * (((sc.T ^ 20) ^ c₁) ^ 2 * sc.e) := by ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ 20, e := ((sc.T ^ 20) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁), lo := sc.lo, Y := sc.Y,
      exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq.trans h_loc_19907,
      hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power.trans h_loc_19907, cubic_splitting_bound := h_le_5301, ramification_index_pos := inv_pos.mpr h_loc_24386,
      linear_count_le_log_cube := by rw [one_div]; exact inv_anti₀ (by positivity) h_loc_732, tau_pos := inv_pos.mpr h_ne_zero_1056,
      tau_eq_1 := h_le_2088, bound_trans_eq := hΛ }
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, h1, h4.trans h_le_6179, h4.trans h_mem_1573, hlo, ?_, hY⟩⟩
  · show (sc.T ^ 20) ^ c₁ * sc.e ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    have h_mem_2113 : (sc.T ^ 20) ^ c₁ ≠ 0 := h_loc_24386.ne'
    calc (sc.T ^ 20) ^ c₁ * sc.e = ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e * ((sc.T ^ 20) ^ c₁)⁻¹ := by
          first | (field_simp; ring) | field_simp
      _ ≤ 1 * ((sc.T ^ 20) ^ c₁)⁻¹ := by gcongr
      _ = ((sc.T ^ 20) ^ c₁)⁻¹ := one_mul _
  · exact hK.trans h_loc_19907
  · exact parabolic_lie_automorphism_exp_of_nilpotent_ad.trans h_loc_19907
  · intro P hP
    obtain ⟨ha, hb⟩ := h_loc_5707 P hP
    refine ⟨ha, hb.trans ?_⟩
    gcongr

end com_125
