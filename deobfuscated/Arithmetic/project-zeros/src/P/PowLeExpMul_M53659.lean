module

public import P.FiniteMeasureScaleBounds_M03453
public import P.RootCertificateAffineRelations_M94009

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSpace_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_exponential_condition : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {q₁ measure_index_size q₂ : ℕ} [NeZero q₁] [NeZero measure_index_size] [NeZero q₂],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ measure_index_size → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q RationalGradedStabilizer : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < RationalGradedStabilizer ∧
      4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * measure_index_size ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      h_arg_10194 ≤ Real.log RationalGradedStabilizer ∧ Real.log RationalGradedStabilizer + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log RationalGradedStabilizer ≤ US ∧
      2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log measure_index_size ∧ h_arg_10194 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_arg_10194 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero RationalGradedStabilizer], Nonempty (∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η))

private theorem pow_le_exp_mul {T Θ : ℝ} (hT : 1 ≤ T) (h_loc_3903 : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_loc_3903 k.cast_nonneg)

private theorem ceil_exp_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem exponential_scale_lower_bound {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (h_loc_3903 : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (h_le_7198 : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (h_le_5124 : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have h_lt_325 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_le_3767 : 0 ≤ Θ := le_trans h_lt_325 h_loc_3903
  have hT' := pow_le_exp_mul hT h_loc_3903 2
  have hlo_156 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh h_le_7198
  have h_ne_zero_368 : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ h_ne_zero_368

private theorem four_pow_le_exp (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem rank_product_exp_bound {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (h_loc_3903 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (h_le_5124 : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (h_ne_zero_368 : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := four_pow_le_exp r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := pow_le_exp_mul hT h_loc_3903 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem height_product_exp_bound {T u Θ h Q : ℝ} (hT : 1 ≤ T) (h_loc_3903 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (h_le_5124 : 100 * Θ ≤ u) (h_le_7198 : h ≤ Real.exp u) (h_ne_zero_368 : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := pow_le_exp_mul hT h_loc_3903 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem exists_scales_with_product_and_log_bounds {T u Θ h τ Y z U US h_arg_10194 zc C' : ℝ} {n r' q₁ measure_index_size q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (h_le_5124 : 100 * Θ ≤ u) (h_loc_3903 : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (h_le_3691 : h_arg_10194 ≤ u) (h_loc_14488 : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (h_lt_332 : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (h_loc_10309 : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * measure_index_size ≤ q₁) (h_arg_11987 : (q₂ : ℝ) * T ^ 10 ≤ measure_index_size)
    (h_le_6920 : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (h_arg_11456 : Real.log q₁ ≤ z) :
    ∃ Q₂ Q RationalGradedStabilizer : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < RationalGradedStabilizer ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ RationalGradedStabilizer ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * measure_index_size ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      h_arg_10194 ≤ Real.log RationalGradedStabilizer ∧ Real.log RationalGradedStabilizer + Real.log h + 40 * Real.log T ≤ US ∧ Real.log RationalGradedStabilizer ≤ US ∧
      2 * Real.log RationalGradedStabilizer ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log measure_index_size ∧ h_arg_10194 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_arg_10194 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have h_lt_325 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_loc_11754 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have h_loc_8439 : 0 ≤ z := le_trans (Real.log_nonneg h_loc_11754) h_arg_11456
  have h_le_3767 : 0 ≤ Θ := le_trans h_loc_8439 hz
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have h_loc_14099 : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h_loc_13511 : (0 : ℝ) ≤ measure_index_size := Nat.cast_nonneg _
  have h_loc_19391 : (measure_index_size : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left h_loc_13511 h_loc_14099) h_loc_10309
  have h_loc_24194 : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr h_arg_11456
  have h_loc_1435 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_loc_12001 : (q₂ : ℝ) ≤ measure_index_size := le_trans (le_mul_of_one_le_right (by linarith) h_ne_zero_1243) h_arg_11987
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have h_le_7198 : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ h_loc_14488
  obtain ⟨h_loc_5132, h_lt_1235, h_loc_23761, h_arg_4021, h_arg_12405⟩ := ceil_exp_bounds (x := 3 * u) (by linarith)
  obtain ⟨h_ne_zero_368, h_loc_8283, h_le_947, h_arg_1835, h_arg_8430⟩ := ceil_exp_bounds (x := 6 * u) (by linarith)
  obtain ⟨h_ne_zero_861, h_le_700, h_loc_1866, h_arg_1101, h_arg_5707⟩ := ceil_exp_bounds (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have h_le_6981 : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, h_loc_5132, h_ne_zero_368, h_ne_zero_861, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (rank_product_exp_bound hT h_loc_3903 hu h_le_5124 hr' (Nat.cast_nonneg _) h_le_947) h_le_700
  · exact le_trans (height_product_exp_bound hT h_loc_3903 hu h_le_5124 h_le_7198 (Nat.cast_nonneg _) h_loc_23761) h_loc_8283
  · have h_lt_1099 : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (measure_index_size : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans h_loc_19391 h_loc_24194
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := h_loc_8283
  · have h_loc_5239 : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) h_loc_8283
    exact exponential_scale_lower_bound hT h_loc_3903 hY hh h_le_7198 hτ hu h_le_5124 h_loc_5239
  · exact exponential_scale_lower_bound hT h_loc_3903 hY hh h_le_7198 hτ hu h_le_5124 h_lt_1235
  · linarith
  · have h_le_8280 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← h_lt_332]
    linarith
  · exact le_trans h_le_6920 (Real.log_le_log (by linarith) h_loc_12001)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans h_loc_12001 h_loc_19391)) h_arg_11456
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ measure_index_size := h_arg_11987
      _ ≤ Real.exp z := le_trans h_loc_19391 h_loc_24194
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := h_lt_1235

theorem finite_exponential_estimate_1 : finite_exponential_condition := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc q₁ measure_index_size q₂ _ _ _ hN hR h_loc_10309 h_arg_11987 h_arg_11645 h_le_6920 h_arg_11456
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : Real.log sc.T ≤ Θ := hR.env.scaled_log_sq_le
  have h_loc_5015 : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.exists_small_power_specialization.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := le_trans h_loc_5015 h_loc_3903
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with h_arg_6372
  have h_le_4227 : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.power_le_tensor_height
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have h_le_1350 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_8536 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg h_le_3767 (sub_nonneg.mpr h_loc_7234)]
  have h_le_7587 : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_lt_332 : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hR.env.cubic_splitting_bound
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have h_loc_19548 : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have exh_100 : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.cubic_splitting_bound
    have h_lt_325 : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.log_le_log_mul_right]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.one_le_parameter; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.log_scale_1
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.hundred_le_u_of_scale_separation
  have h_le_3691 : h_arg_10194 ≤ u := le_trans hR.threshold_le_theta_sq (by linarith)
  obtain ⟨Q₂, Q, RationalGradedStabilizer, hQ₂, hQ, h_le_4957, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12, h13, h_le_3817, h_lt_190⟩ :=
    exists_scales_with_product_and_log_bounds (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') pol_110 (by linarith) (by nlinarith) h_loc_3903 hR.weight_coordinate_le_theta hR.valuation_bound_of_transcendental_ratio h_le_3691
      (le_trans hR.log_le_log_mul_right (by rw [h_arg_6372])) log_height_linear_family hR.env.prime_estimate_identity hY hC hU hR.log_margin_le h_lt_332
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) h_loc_10309 h_arg_11987 h_le_6920 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) h_arg_11456
  refine ⟨Q₂, Q, RationalGradedStabilizer, hQ₂, hQ, h_le_4957, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12, h13, h_le_3817, h_lt_190, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.exists_uniform_prime_thresholds (root_certificate_of_scale_1 (β := β) h η k₀ x)
    (root_certificate_affine_relations hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 RationalGradedStabilizer abv_100 h_loc_9582)⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSpace_1
