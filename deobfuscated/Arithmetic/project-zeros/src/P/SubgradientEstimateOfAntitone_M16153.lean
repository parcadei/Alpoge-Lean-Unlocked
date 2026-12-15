module
public import P.SiegelScaleEstimate_M48164

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.MatrixSeparation
open com_125

theorem subgradient_estimate_of_antitone {T G Λ δ S N c : ℝ} (hT : (1000000 : ℝ) ≤ T) (hc : 0 < c) (h_loc_6340 : c ≤ T) (hG : 1 ≤ G)
    (hδ : 0 < δ) (h_mem_2306 : 1 / δ ≤ T) (lie_103 : 0 ≤ N) (hN : N ≤ 2 * (G ^ 2 * T ^ 2)) (hS1 : G ≤ S)
    (hS2 : S ≤ 21 * (G ^ 3 * T ^ 2)) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) ≤ c⁻¹ / 2 := by
  have pol_110 : 1 ≤ T := le_trans (by norm_num) hT
  have h_lt_1189 : 0 < S := by linarith
  have h_lt_1291 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hA : G + 2000 * S * (2 * S / δ) ≤ 4001 * S ^ 2 * T := by
    have spe_100 : G ≤ S ^ 2 * T := by
      have h1 : S ≤ S ^ 2 := by nlinarith
      have h2 : S ^ 2 ≤ S ^ 2 * T := le_mul_of_one_le_right (by positivity) pol_110
      linarith
    calc G + 2000 * S * (2 * S / δ) = G + 2000 * S * (2 * S * (1 / δ)) := by ring
      _ ≤ G + 2000 * S * (2 * S * T) := by gcongr
      _ = G + 4000 * (S ^ 2 * T) := by ring
      _ ≤ S ^ 2 * T + 4000 * (S ^ 2 * T) := by linarith
      _ = 4001 * S ^ 2 * T := by ring
  have hB : 1 / δ ^ 2 ≤ T ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h_mem_2306 2
  have heq : N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) =
      (N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)) / Λ := by
    field_simp
  have h0 : 0 ≤ G + 2000 * S * (2 * S / δ) := by positivity
  have hnum : N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by
    calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)
        ≤ N * N * (4001 * S ^ 2 * T) * (8 * S) * T ^ 2 := by gcongr
      _ = 32008 * (N ^ 2 * (S ^ 3 * T ^ 3)) := by ring
      _ ≤ 32008 * ((2 * (G ^ 2 * T ^ 2)) ^ 2 * ((21 * (G ^ 3 * T ^ 2)) ^ 3 * T ^ 3)) := by gcongr
      _ = 1185704352 * (G ^ 13 * T ^ 13) := by ring
      _ ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by gcongr; norm_num
  have hfin : 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ G ^ 20 * T ^ 400 := by
    have g1 : G ^ 13 ≤ G ^ 20 := pow_le_pow_right₀ hG (by norm_num)
    have t2 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 400 := by
      have a1 : T ^ 16 ≤ T ^ 400 := pow_le_pow_right₀ pol_110 (by norm_num)
      have a2 : (4 * 10 ^ 9 : ℝ) ≤ T ^ 2 := by nlinarith
      have a3 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 2 * T ^ 14 := mul_le_mul_of_nonneg_right a2 (by positivity)
      have le_one_sub_inv_mul : T ^ 2 * T ^ 14 = T ^ 16 := by ring
      linarith
    calc 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * T) := by gcongr
      _ = G ^ 13 * (4 * 10 ^ 9 * T ^ 14) := by ring
      _ ≤ G ^ 20 * T ^ 400 := by gcongr
  rw [heq]
  calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) / Λ
      ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) / Λ := div_le_div_of_nonneg_right hnum h_lt_1291.le
    _ ≤ c⁻¹ / 2 := by
      have e : c⁻¹ / 2 * Λ = Λ / (2 * c) := by field_simp
      rw [div_le_iff₀ h_lt_1291, e, le_div_iff₀ (by positivity)]
      linarith

theorem sqrt_errors_le_inv {T G N c : ℝ} (hc : 100 ≤ c) (hT : c ^ 3 = T) (hG : 0 < G) (hN : G ^ 2 * T ^ 2 ≤ N) :
    19 * (c⁻¹ / 100) + 2 * G / Real.sqrt N + 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ := by
  subst hT
  have hc0 : 0 < c := by linarith
  have nor_101 : 10000 ≤ c ^ 2 := by nlinarith
  have h_loc_5913 : 0 < G * c ^ 3 := by positivity
  have t1 : 2 * G / Real.sqrt N ≤ c⁻¹ / 100 := by
    have hsq : G * c ^ 3 ≤ Real.sqrt N := by
      have h := Real.sqrt_le_sqrt (show (G * c ^ 3) ^ 2 ≤ N by nlinarith)
      rwa [Real.sqrt_sq h_loc_5913.le] at h
    calc 2 * G / Real.sqrt N ≤ 2 * G / (G * c ^ 3) := div_le_div_of_nonneg_left (by positivity) h_loc_5913 hsq
      _ = 2 / c ^ 3 := by field_simp
      _ ≤ c⁻¹ / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 100 * c ^ 3 = c ^ 2 / 100 := by field_simp
        rw [e]; linarith
  have t2 : 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ / 2 := by
    have hq : 0 < G * c ^ 3 / c := by positivity
    have hsq : G * c ^ 3 / c ≤ Real.sqrt (N * (c⁻¹ / 2)) := by
      have h1 : (G * c ^ 3 / c) ^ 2 ≤ N * (c⁻¹ / 2) := by
        have e1 : (G * c ^ 3 / c) ^ 2 = G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) := by field_simp
        have e2 : 1 / c ^ 2 ≤ c⁻¹ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          have : c⁻¹ * c ^ 2 = c := by field_simp
          rw [this]; linarith
        rw [e1]
        calc G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) ≤ N * (1 / c ^ 2) := by gcongr
          _ ≤ N * (c⁻¹ / 2) := mul_le_mul_of_nonneg_left e2 (le_trans (by positivity) hN)
      have h := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hq.le] at h
    calc 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ 2 * G / (G * c ^ 3 / c) := div_le_div_of_nonneg_left (by positivity) hq hsq
      _ = 2 / c ^ 2 := by field_simp
      _ ≤ c⁻¹ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 2 * c ^ 2 = c / 2 := by field_simp
        rw [e]; linarith
  have spe_100 : 19 * (c⁻¹ / 100) + c⁻¹ / 100 + c⁻¹ / 2 ≤ c⁻¹ := by
    have : 0 < c⁻¹ := inv_pos.2 hc0
    linarith
  linarith

theorem ultrascale_epsilon_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    let ε := prime_power_residue_family_condition.neg_mul_error_bound sc 1
    let δ := ε / 100
    let N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊
    let S := N * (sc.G + 8 * δ) + sc.G + 2 * δ
    0 < δ ∧ 0 < N ∧ ε / 2 + N * (N * (sc.G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * sc.ω.Λ)) ≤ ε ∧
      19 * δ + 2 * sc.G / Real.sqrt N + 2 * sc.G / Real.sqrt (N * (ε / 2)) ≤ ε := by
  intro ε δ N S
  have h_loc_25206 : ε = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  have h_loc_7233 : δ = ε / 100 := rfl
  have h_loc_1758 : N = ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ := rfl
  have hSd : S = N * (sc.G + 8 * δ) + sc.G + 2 * δ := rfl
  clear_value ε δ N S
  obtain ⟨adj_101, -, he⟩ := hT
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  have h_lt_18 : 0 < sc.e := sc.ramification_index_pos
  generalize sc.T = T at *
  generalize sc.G = G at *
  generalize sc.ω.Λ = Λ at *
  generalize sc.e = e at *
  have pol_110 : (1000000 : ℝ) ≤ T := by
    calc (1000000 : ℝ) = 10 ^ 6 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := adj_101
  clear adj_101
  have h_loc_18580 : 0 < T := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_lt_1250 : 0 < G := by linarith
  obtain ⟨c, hcpos, hc3, hε⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = T ∧ ε = c⁻¹ := by
    refine ⟨T ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos h_loc_18580 _, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
    · rw [h_loc_25206, pow_one, Real.rpow_neg h_loc_18580.le]
  clear h_loc_25206
  have h_le_7788 : 100 ≤ c := by
    by_contra h
    push Not at h
    have : c ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hcpos.le (by norm_num)
    linarith
  have nor_101 : 10000 ≤ c ^ 2 := by nlinarith
  have h_loc_6340 : c ≤ T := by rw [← hc3]; nlinarith
  have h_loc_6344 : e * T ^ 20 ≤ 1 := by
    have h_le_6587 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_loc_18580.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_le_6587] at he
    have hp : 0 < T ^ 20 := by positivity
    calc e * T ^ 20 ≤ (T ^ 20)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right he hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h_le_4697 : G ^ 20 * T ^ 400 ≤ Λ := by
    have h1 : G * T ^ 20 ≤ G / e := by
      rw [le_div_iff₀ h_lt_18]
      nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 20
    rw [mul_pow, ← pow_mul] at h2
    exact h2.trans hΛ
  have hδ : δ = 1 / (100 * c) := by rw [h_loc_7233, hε]; field_simp
  have h_lt_109 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h_mem_2306 : 1 / δ ≤ T := by rw [hδ, one_div_one_div, ← hc3]; nlinarith
  have h_le_5663 : 1 ≤ G ^ 2 * T ^ 2 := by
    have : 1 ≤ G ^ 2 := one_le_pow₀ continuous_matrix_eq
    have : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hN1 : G ^ 2 * T ^ 2 ≤ N := by rw [h_loc_1758]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * (G ^ 2 * T ^ 2) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 2 * T ^ 2 by positivity)
    rw [← h_loc_1758] at this
    linarith
  have h_le_1119 : 0 < N := by
    rw [h_loc_1758]; exact Nat.ceil_pos.2 (by positivity)
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS1 : G ≤ S := by rw [hSd]; nlinarith
  have hS2 : S ≤ 21 * (G ^ 3 * T ^ 2) := by
    have a : G + 8 * δ ≤ 9 * G := by linarith
    have b : (N : ℝ) * (G + 8 * δ) ≤ 2 * (G ^ 2 * T ^ 2) * (9 * G) :=
      mul_le_mul hN2 a (by linarith) (by positivity)
    have c' : G ≤ G ^ 3 * T ^ 2 := by
      have : G * 1 ≤ G * (G ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left h_le_5663 h_lt_1250.le
      nlinarith
    rw [hSd]; nlinarith
  refine ⟨h_lt_109, h_le_1119, ?_, ?_⟩
  · have := subgradient_estimate_of_antitone pol_110 hcpos h_loc_6340 continuous_matrix_eq h_lt_109 h_mem_2306 lie_103 hN2 hS1 hS2 h_le_4697
    rw [hε]; linarith
  · have := sqrt_errors_le_inv h_le_7788 hc3 h_lt_1250 hN1
    rw [h_loc_7233, hε]; exact this

end ExtendedRiemannHypothesis_1.MatrixSeparation
