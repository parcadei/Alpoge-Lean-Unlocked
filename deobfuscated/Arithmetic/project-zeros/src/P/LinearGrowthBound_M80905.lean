module

public import P.ScaleStepHypotheses_M34784

@[expose] public section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.BasicProperties

theorem linear_growth_bound {h N M n r r' ρ h_arg_738 C₁ C₃ E D h_arg_7768 FourierJacobiConditions AffineLieDomainMap block_submodule S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (h_loc_16348 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (h_arg_9136 : 0 ≤ h_arg_738) (hC₁ : 0 ≤ C₁) (h_loc_13037 : 0 ≤ C₃)
    (hE : 0 ≤ E) (h_lt_325 : 0 ≤ L) (coefficient_norm_4 : L ≤ 1)
    (hD : D ≤ h * h_arg_7768 * (eq * L) + h_arg_738 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (h_mem_603 : S * h_arg_7768 = FourierJacobiConditions) (h_le_2487 : AffineLieDomainMap + block_submodule = FourierJacobiConditions)
    (h_le_1566 : 0 ≤ AffineLieDomainMap) (h_loc_23711 : AffineLieDomainMap ≤ M * (r' + 1) * r) (h_le_5153 : 0 ≤ block_submodule) (hWp : block_submodule ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (lie_bracket_eq_zero_of_ne : eq - e' ≤ 3 * r' + 2 * n) (h_lt_483 : eA ≤ eq) (h_mem_1801 : eq - eA ≤ (h_arg_738 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (h_arg_738 * r + 1) + h - h * AffineLieDomainMap * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * block_submodule) * (eA * L) +
        ((6 * A + 11 + 2 * h_arg_738) + C₁ * (A + 2) * (h_arg_738 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have first_period_eq : 0 ≤ M := by linarith
  have lie_103 : 0 ≤ N := by linarith
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have h_loc_12245 : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg first_period_eq hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh first_period_eq) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB lie_103
  have h1 : S * D ≤ h * (AffineLieDomainMap + block_submodule) * (eq * L) + h_arg_738 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ h_arg_738 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg h_arg_9136 hh) first_period_eq) hF
    calc S * D ≤ S * (h * h_arg_7768 * (eq * L) + h_arg_738 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * h_arg_7768) * (eq * L) + S * (h_arg_738 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * h_arg_7768) * (eq * L) + (r' + 1) * (h_arg_738 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (AffineLieDomainMap + block_submodule) * (eq * L) + h_arg_738 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [h_mem_603, ← h_le_2487]; ring
  have h2 : h * AffineLieDomainMap * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) coefficient_norm_4
      linarith
    have a2 : AffineLieDomainMap ≤ M * (r' + 1) * n := h_loc_23711.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * AffineLieDomainMap * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) h_lt_325)
            (mul_nonneg hh (mul_nonneg hMr form_nonneg_of_mem))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * block_submodule * ((eq - eA) * L) ≤ (h_arg_738 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (h_arg_738 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) coefficient_norm_4
      linarith
    have a2 : block_submodule ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * block_submodule * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((h_arg_738 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) h_lt_325)
            (mul_nonneg hh (mul_nonneg hMr form_nonneg_of_mem))
      _ = (h_arg_738 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (h_arg_738 * r + 1) ≤
      C₁ * (A + 2) * (h_arg_738 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : h_arg_738 * r + 1 ≤ (h_arg_738 + 1) * n := by
      have : h_arg_738 * r ≤ h_arg_738 * n := mul_le_mul_of_nonneg_left hrn h_arg_9136
      linarith
    have a0 : 0 ≤ h_arg_738 * r + 1 := by have := mul_nonneg h_arg_9136 hr; linarith
    have a3 : ρ * (h_arg_738 * r + 1) ≤ (A + 2) * n * ((h_arg_738 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) form_nonneg_of_mem)
    calc C₁ * h * (M * (r' + 1)) * ρ * (h_arg_738 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (h_arg_738 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((h_arg_738 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (h_arg_738 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have abv_100 : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg h_loc_13037 hh) hMr) lie_103)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + h_arg_738) + C₁ * (A + 2) * (h_arg_738 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ h_arg_738 + 1)
    have := mul_nonneg h_loc_13037 (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_12245 hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 lie_103
  have e2 := mul_le_mul_of_nonneg_left h2 lie_103
  have spe_100 := mul_le_mul_of_nonneg_left h3 lie_103
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left h4 lie_103
  have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_left h5 lie_103
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.BasicProperties
