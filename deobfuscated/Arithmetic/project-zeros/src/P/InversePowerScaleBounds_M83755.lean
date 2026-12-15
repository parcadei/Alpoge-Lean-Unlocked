module
public import P.SeparatedScaleBounds_M23067
public import P.WeightedFiberEstimateAdd_M61051
public import P.PadicApproximationEstimate_M31082
public import P.SiegelUniformizationCoordinate_M48199
public import P.NormKroneckerEqMul_M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.configuration_space

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem finite_family_scale_bound {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    cartier_image_condition (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := com_125.siegel_uniformization_coordinate_3 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.WeightedFiberEstimate x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have exists_square_parameter_configuration : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), zero_box_add_1]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, zero_box_add_1]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, box_zero_eq_top]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have harnack_imaginary_part : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h_loc_2287 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have computability_principle_3 := hinv ((b : ℝ) - 1) (by linarith)
    have h_le_8061 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_le_7376 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_loc_13567 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_le_6021 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_loc_7283 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration.weighted_fiber_estimate_add (w := w) sc.ω hS h_loc_13567 hRb h_le_6021 h_loc_7283 hΛ hxa hyb
    refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have h_le_7632 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := relation_finset_sum (r := rel) hbase exists_square_parameter_configuration (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).toEquivariantApproximation.approx _ (h_loc_2770 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem inverse_power_scale_bounds {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (h_loc_2794 : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have h_le_889 : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_le_889
  have adj_101 : (0 : ℝ) < T := by linarith only [pol_110]
  refine ⟨h_le_889, le_trans (pow_le_pow_right₀ pol_110 (by norm_num)) h_loc_2794,
    le_trans (le_self_pow₀ pol_110 (by norm_num)) h_loc_2794, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ pol_110 (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right h_loc_2794 adj_101.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ pol_110) h1
  have h_le_7418 : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans h_le_889 (le_self_pow₀ pol_110 (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := h_le_7418

theorem small_power_scale_bounds {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := by linarith only [pol_110]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have ten_101 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := ten_101 ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have h_loc_9582 : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have hlo_156 : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [hlo_156]
    nlinarith only [h_loc_9582, h0]


theorem quadratic_growth_bounds_1 {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hle_120 : T ≤ G) (first_period_eq : 0 ≤ M) (h_loc_11725 : M ≤ T) (h_le_5827 : 1 ≤ ρ) (h_le_2761 : ρ ≤ T) (h_lt_325 : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) < T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have combined_bound_eq : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_10516 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ pol_110 (by norm_num)
  have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_1821 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_le_8742 : 163 * T ^ 2 ≤ G := by linarith
  have h_le_8854 : 2 * T ≤ G := by linarith
  have h_le_5658 : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_lt_713 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_1892 : T ≤ T * G := le_mul_of_one_le_right adj_101.le continuous_matrix_eq
  have h_le_280 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_loc_11725 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_8854 hne_106.le
    linarith
  have le_one_sub_inv_mul : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_8742 hne_106.le
    linarith
  have iterate_two_pow_le_ack : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right polynomial_relation_iff hne_106.le
  have h_le_20 : T ≤ T * G := le_mul_of_one_le_right adj_101.le continuous_matrix_eq
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this adj_101.le
    have h5 : T * T = T ^ 2 := by ring
    have abv_100 : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) continuous_matrix_eq
    linarith
  refine ⟨hM2, hM2.trans h_lt_713, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul h_le_2761 h_le_280 (by positivity) adj_101.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ adj_101.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem log_scale_constant_nonneg {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hle_120 : T ≤ G) (first_period_eq : 0 ≤ M) (h_loc_11725 : M ≤ T) (h_le_5827 : 1 ≤ ρ) (h_le_2761 : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) < T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have combined_bound_eq : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_10516 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ pol_110 (by norm_num)
  have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_1821 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_le_8742 : 163 * T ^ 2 ≤ G := by linarith
  have h_le_8854 : 2 * T ≤ G := by linarith
  have h_le_5658 : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_lt_713 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_7296 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith)
  have h_le_8261 : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have h_le_1563 : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have h_le_20 : T ≤ T * G := le_mul_of_one_le_right adj_101.le continuous_matrix_eq
  have h_le_280 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_loc_11725 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) h_le_1563
  have h_le_1590 : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h_le_8261 h_le_1563 (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have h_le_5904 : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul polynomial_relation_iff h_le_5658 (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have h_le_3765 : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_11725 (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left h_le_1590 adj_101.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have spe_100 : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_le_5887 : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h_le_5887 (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have evr_100 : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul h_le_2761 h_le_3765 (by positivity) adj_101.le
      have h2 := mul_le_mul_of_nonneg_right h_le_1821 (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have h_le_4425 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_le_6515 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
    have blm_100 : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h_le_4425 h_le_6515
        (by positivity)
    have def_100 : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have par_102 : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have auxiliary_height_bound : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have h_lt_190 : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ continuous_matrix_eq (show 6 ≠ 0 by norm_num)
      linarith
    have polynomial_matrix_data_1 : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have h_le_6587 : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [h_le_6587]
      exact mul_le_mul_of_nonneg_right auxiliary_height_bound (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem combined_scale_error_le {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hle_120 : T ≤ G) (h_loc_11725 : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) < T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have combined_bound_eq : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_10516 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ pol_110 (by norm_num)
  have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_1821 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_le_8742 : 163 * T ^ 2 ≤ G := by linarith
  have h_le_8854 : 2 * T ≤ G := by linarith
  have h_le_5658 : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_lt_713 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right h_loc_11725 he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he adj_101.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) adj_101]
    have h1 := mul_le_mul_of_nonneg_right h_loc_11725 adj_101.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) adj_101]
    linarith
  have analytic_complexity_bound : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le adj_101 (hle_120.trans h_le_5658)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end ExtendedRiemannHypothesis_1.configuration_space
