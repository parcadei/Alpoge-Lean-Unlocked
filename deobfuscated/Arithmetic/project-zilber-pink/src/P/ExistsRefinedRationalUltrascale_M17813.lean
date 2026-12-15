module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ExistsPowerScale_M10947

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 com_125

theorem exists_refined_rational_ultrascale (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ k : ℕ) (hc₁ : 1 ≤ c₁)
    (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → ∃ sc' : RationalUltrascale,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.ball_scale_condition c₁ sc' g := by
  refine ⟨45 * k * c₁ + 5 * k, fun w sc g h_loc_8440 => ?_⟩
  obtain ⟨hR, -, h_arg_7553, extension_size_le⟩ := h_loc_8440
  obtain ⟨⟨he, hτ⟩, hK, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_22088, h_le_6179, h_mem_1573, hlo, h_loc_5707, hY⟩ := hR
  have matrix_comparison_of_local_data : k ≠ 0 := by omega
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ pol_110 h
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_ne_zero_1056 : (0 : ℝ) < g.β := g.beta_condition
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_11765 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ h_loc_8098 h
  have h_cont_126 : k * c₁ ≤ 45 * k * c₁ + 5 * k := by nlinarith
  have hme_102 : (sc.T ^ k) ^ c₁ ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul]; exact hmono h_cont_126
  have h1 : (sc.T ^ k) ^ c₁ ≤ g.β := hme_102.trans h_loc_22088
  have h2 : (sc.T ^ k) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by nlinarith)) h_loc_22088
  have h4 : (g.β * sc.T ^ k) ^ c₁ ≤ (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc (g.β * sc.T ^ k) ^ c₁ ≤ ((g.β * sc.T) ^ k) ^ c₁ := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ h_le_1699 matrix_comparison_of_local_data
      _ = (g.β * sc.T) ^ (k * c₁) := by rw [← pow_mul]
      _ ≤ _ := h_loc_11765 h_cont_126
  have h5 : ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 ≤
      (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 = (g.β * sc.T ^ (2 * k)) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ (2 * k)) ^ (20 * c₁) := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ h_le_1699 (by omega)
      _ = (g.β * sc.T) ^ (2 * k * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := h_loc_11765 (by nlinarith)
  have h_mem_1604 : sc.T ≤ sc.T ^ k := le_self_pow₀ pol_110 matrix_comparison_of_local_data
  have hX1 : (1 : ℝ) ≤ (sc.T ^ k) ^ c₁ := one_le_pow₀ (one_le_pow₀ pol_110)
  have h_loc_24386 : (0 : ℝ) < (sc.T ^ k) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have h_loc_732 : sc.T ^ k ≤ (sc.T ^ k) ^ c₁ := le_self_pow₀ (one_le_pow₀ pol_110) (by omega)
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have hne_106 : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_thirtieth_power]) sc.cubic_splitting_bound
  have h_loc_1420 : (0 : ℝ) < sc.T ^ (45 * k * c₁ + 5 * k) := pow_pos adj_101 _
  have hinv : sc.T ^ (45 * k * c₁ + 5 * k) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ h_loc_1420 he0]; exact he
  have h3 : ((sc.T ^ k) ^ c₁) ^ 2 ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hYX : ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (45 * k * c₁ + 5 * k) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have h_le_5301 : sc.T ^ k ≤ max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ k ≤ g.β * sc.T ^ k := le_mul_of_one_le_left (by positivity) h_le_1699
      _ ≤ (g.β * sc.T ^ k) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := k) pol_110]) (by omega)
  have h_le_2088 : g.β⁻¹ ≤ (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 := by
    have : (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 = ((sc.T ^ k) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) / ((sc.T ^ k) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans h_mem_1573
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.bound_trans_eq
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ k) ^ c₁ * sc.G * (sc.T ^ k) ^ c₁ * sc.e = sc.G * (((sc.T ^ k) ^ c₁) ^ 2 * sc.e) := by
            ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ k, e := ((sc.T ^ k) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁), lo := sc.lo, Y := sc.Y,
      exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq.trans h_mem_1604,
      hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power.trans h_mem_1604, cubic_splitting_bound := h_le_5301, ramification_index_pos := inv_pos.mpr h_loc_24386,
      linear_count_le_log_cube := by rw [one_div]; exact inv_anti₀ (by positivity) h_loc_732, tau_pos := inv_pos.mpr h_ne_zero_1056,
      tau_eq_1 := h_le_2088, bound_trans_eq := hΛ }
  have hζ : (sc.T ^ (45 * k * c₁ + 5 * k))⁻¹ ≤ ((sc.T ^ k) ^ c₁)⁻¹ := inv_anti₀ h_loc_24386 hme_102
  have hW : AdmissibleScale c₁ sc' g sc'.T :=
    ⟨hK.trans h_mem_1604, parabolic_lie_automorphism_exp_of_nilpotent_ad.trans h_mem_1604, h1, h4.trans h_le_6179, h4.trans h_mem_1573, hlo, fun P hP => by
      obtain ⟨ha, hb⟩ := h_loc_5707 P hP
      refine ⟨ha, hb.trans ?_⟩
      gcongr, hY⟩
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, hW⟩, hW, FlatUltrafilterModel.parameter_size_condition.mono w hζ h_arg_7553, extension_size_le.trans h_mem_1604⟩
  show (sc.T ^ k) ^ c₁ * sc.e ≤ ((sc.T ^ k) ^ c₁)⁻¹
  have h_mem_2113 : (sc.T ^ k) ^ c₁ ≠ 0 := h_loc_24386.ne'
  calc (sc.T ^ k) ^ c₁ * sc.e = ((sc.T ^ k) ^ c₁) ^ 2 * sc.e * ((sc.T ^ k) ^ c₁)⁻¹ := by
        first | (field_simp; ring) | field_simp
    _ ≤ 1 * ((sc.T ^ k) ^ c₁)⁻¹ := by gcongr
    _ = ((sc.T ^ k) ^ c₁)⁻¹ := one_mul _

end com_125.Field.Quantitative_1
