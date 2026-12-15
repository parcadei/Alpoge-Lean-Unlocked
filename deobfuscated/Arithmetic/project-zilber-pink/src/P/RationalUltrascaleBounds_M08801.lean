module
public import P.LocalExponentSumSubCorrection_M52190
public import P.FiniteWeightedFiberBound_M01786
public import P.IndexedPresentationEstimate_M10356
public import P.IndexedPresentationEstimate_M11065
public import P.BalancedEstimateApply_M99927
public import P.FiniteBallConditionOfLe_M17259

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem RationalUltrascale.rational_ultrascale_bounds (sc : RationalUltrascale) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra eva_108
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [Finset.not_nonempty_iff_eq_empty.1 eva_108, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_mem P hP) (sc.exists_computable_growth_exponent P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.log_bound_eq
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem bounded_filtration_of_scale_interval {C : ℕ} (hC : ∀ (w : FlatUltrafilterModel) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : indexed_polynomial_family_parameter_condition) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.BoundedFiltration (lam ^ C) Y → ω.complex_realization_condition Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.EquivariantApproximation ω q n (bal_100 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (hW : AdmissibleScale c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (h_loc_17165 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.EquivariantApproximation sc.ω q sc.n (bal_100 (j + 1) (g.tendsto_centered_value_log i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, h_loc_12435, hβ, hlo, hΛ, -, h_loc_5707, -⟩ := hW
  obtain ⟨h7, h_loc_2689, h_le_4595⟩ := sc.rational_ultrascale_bounds
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1056 := g.beta_condition
  have hη := g.inv_sq_pos
  have h_loc_19548 : C ≤ c := by nlinarith
  have det_ne_zero_1 : k * C ≤ c := by omega
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with homogeneous_pred
  have h_le_5226 : g.β ≤ lam := le_mul_of_one_le_right h_ne_zero_1056.le (Real.one_le_exp (by positivity))
  have h_le_3911 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) h_loc_12435) h_ne_zero_1056.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
  have h_le_1244 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ pol_110 det_ne_zero_1) (le_trans hβ h_le_5226)
  have h_loc_18885 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_le_3911 C) (pow_le_pow_right₀ h_mem_2083 h_loc_19548)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.scale_eq_4])
    have h2 := g.scale_eq_4
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [homogeneous_pred, mul_assoc, ← Real.exp_add]; ring_nf
  have h_le_6593 : 0 < lam := by positivity
  have h_loc_3903 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
    nlinarith [sc.log_bound_eq]
  have J := hC w (sc.T ^ k) polynomial_relation_iff sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans h_le_4595 (le_self_pow₀ pol_110 (by omega))) j.2 h_le_1244 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_le_6593 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_loc_18885 hlo) (sc.exists_computable_growth_exponent P hP).1, (sc.exists_computable_growth_exponent P hP).2⟩)
    (fun P hP => ⟨(h_loc_5707 P hP).1, le_trans (h_loc_5707 P hP).2 (by
      have h_mem_1528 : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ h_mem_1528
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 det_ne_zero_1)
      linarith)⟩)
    (le_trans h_loc_3903 (le_self_pow₀ pol_110 (by omega)))
    (le_trans h_loc_18885 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_loc_18885 (by positivity)) hq)
    (le_trans h_loc_17165 (Real.exp_le_exp.2 (le_self_pow₀ pol_110 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J le_rfl (mul_le_mul_of_nonneg_right h_le_3911 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem cubic_radius_bounds {T X R₀ β relation_witness_compatible K n : ℝ} (hT : 100 ≤ T) (hX : relation_witness_compatible * T ^ 3 = X) (hme_102 : 1 ≤ relation_witness_compatible) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + relation_witness_compatible⁻¹ / 10 ≤ 7 / 10 * relation_witness_compatible⁻¹ ∧
    (K * n + 1) * X⁻¹ + relation_witness_compatible⁻¹ / 10 ≤ relation_witness_compatible⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have h_loc_24386 : 0 < X := by rw [← hX]; positivity
  have h_loc_15161 : X⁻¹ = relation_witness_compatible⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * relation_witness_compatible⁻¹ := by
    rw [h_loc_15161]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (relation_witness_compatible⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * relation_witness_compatible⁻¹ := by ring
      _ ≤ 1 / 50 * relation_witness_compatible⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have exh_100 : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left exh_100 (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have h_le_1057 : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have h_le_389 : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ pol_110 (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 h_le_389 (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have le_one_sub_inv_mul : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have spe_100 : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < relation_witness_compatible⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < relation_witness_compatible⁻¹ := by positivity
    nlinarith

theorem inverse_power_error_le {T relation_witness_compatible : ℝ} (hT : 100 ≤ T) (hme_102 : 1 ≤ relation_witness_compatible) :
    4 * int_to_lex_product (2 * (relation_witness_compatible ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * relation_witness_compatible⁻¹ := by
  have hy0 : 0 < relation_witness_compatible⁻¹ := by positivity
  have hy1 : relation_witness_compatible⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hme_102
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_loc_1774 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := relation_witness_compatible⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (relation_witness_compatible ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have h_le_1393 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h_lt_332 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with h_arg_10601
  have exc_101 : 0 < t := by positivity
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by
    have evr_100 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul h_le_1393 h_lt_332 (by positivity) (by positivity)
    have blm_100 : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [h_arg_10601]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge exc_101 mem_base_of_mem_dvr_localizations (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h_arg_10601]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [h_arg_10601]; ring, h_loc_1774, mul_one]
  have combine_arithmetic_bounds : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul h_le_1393 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold int_to_lex_product
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt combine_arithmetic_bounds
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem quadratic_radius_bounds {T X R₀ β relation_witness_compatible N S B : ℝ} (hT : 100 ≤ T) (hX : relation_witness_compatible * T ^ 3 = X) (hme_102 : 1 ≤ relation_witness_compatible) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (relation_witness_compatible⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_2159 : relation_witness_compatible ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ pol_110)
  have height_ratio_le : 8 * S * N ^ 3 * B / (relation_witness_compatible⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * relation_witness_compatible ^ 3) := by
    have : relation_witness_compatible ≠ 0 := by positivity
    field_simp; ring
  rw [height_ratio_le]
  have h1 : 8 * S * N ^ 3 * B * (1000 * relation_witness_compatible ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have h_loc_24386 : 0 ≤ X := by rw [← hX]; positivity
    have hlo_118 : 0 ≤ R₀ := by linarith
    have h_ne_zero_1056 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have h_loc_24386 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end com_125
