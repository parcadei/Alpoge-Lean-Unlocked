module
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.NaturalRealBounds

theorem analytic_parameter_estimate_1 {c n k : ℕ} {T G σ' hi AnalyticActionHypotheses η δ₁ Λ Y p : ℝ} (hc : 6 ≤ c) (hT : 100 ≤ T) (hle_120 : T ≤ G)
    (hσ : 1 ≤ σ') (hn : (n : ℝ) ≤ T) (hk : (k : ℝ) ≤ T) (hlt_200 : 0 ≤ hi) (hhi : 4 * hi ≤ k * σ')
    (h_le_452 : AnalyticActionHypotheses ≤ 10 * (σ' + hi) * T) (hη : η ≤ 5 * (σ' + hi)) (hδ₁ : δ₁ ≤ 1)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (h_le_6602 : Λ ≤ Y ^ 2) (h_mem_1528 : 0 ≤ Y) (hY : Y ≤ 2 * p) :
    16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ p ∧ 8 * √(n : ℝ) * ((k + 1) * (AnalyticActionHypotheses + η + (σ' + hi) * δ₁)) ≤ p := by
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have h_le_6533 : (0 : ℝ) ≤ σ' := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : σ' * T ^ 2 ≤ σ' * G * T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_120 adj_101) h_le_6533
    nlinarith [h]
  have hA1 : 1 ≤ σ' * T ^ 2 := by nlinarith
  have h_lt_1280 : (σ' * T ^ 2) ^ 6 ≤ Λ := by
    calc (σ' * T ^ 2) ^ 6 ≤ (σ' * G * T) ^ 6 := pow_le_pow_left₀ (by linarith) hs1 6
      _ ≤ (σ' * G * T) ^ c := pow_le_pow_right₀ (by linarith) hc
      _ ≤ Λ := hΛ
  have h_le_5584 : (σ' * T ^ 2) ^ 3 ≤ Y := by
    by_contra hlt
    push_neg at hlt
    have h_ne_zero_861 : 0 ≤ (σ' * T ^ 2) ^ 3 := by positivity
    have h2 : Y ^ 2 < ((σ' * T ^ 2) ^ 3) ^ 2 := by nlinarith
    have h3 : ((σ' * T ^ 2) ^ 3) ^ 2 = (σ' * T ^ 2) ^ 6 := by ring
    linarith
  have hp : (σ' * T ^ 2) ^ 3 / 2 ≤ p := by linarith
  have complex_derivative_eq : (σ' * T ^ 2) ^ 3 = σ' ^ 3 * T ^ 6 := by ring
  have hσ2 : 1 ≤ σ' ^ 2 := by nlinarith
  have h_mem_1640 : σ' ≤ σ' ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hσ2 h_le_6533
    have e : σ' * σ' ^ 2 = σ' ^ 3 := by ring
    linarith
  have matrix_submodule_eq : σ' * T ^ 6 ≤ σ' ^ 3 * T ^ 6 := mul_le_mul_of_nonneg_right h_mem_1640 (by positivity)
  have polynomial_relation_iff : 100 * T ≤ T ^ 2 := by nlinarith
  have h_loc_21978 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_4550 : σ' * T ^ 4 * 100 ≤ σ' * T ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_left h_loc_21978 (by positivity)
  have h_loc_24640 : σ' * T ^ 4 * T ^ 2 = σ' * T ^ 6 := by ring
  have h_loc_15676 : 50 * (σ' * T ^ 4) ≤ (σ' * T ^ 2) ^ 3 / 2 := by linarith
  have h_loc_7430 : (k : ℝ) * σ' ≤ T * σ' := mul_le_mul_of_nonneg_right hk h_le_6533
  have h_le_7013 : hi ≤ T * σ' / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hn2 : (n : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ form_nonneg_of_mem hn 2
    have e1 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) ≤ T ^ 2 * (T + 2) :=
      mul_le_mul hn2 (by linarith) (by positivity) (by positivity)
    have e2 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi ≤ T ^ 2 * (T + 2) * (T * σ' / 4) :=
      mul_le_mul e1 h_le_7013 hlt_200 (by positivity)
    have spe_100 : σ' * T ^ 3 * 2 ≤ σ' * T ^ 3 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have finite_prime_condition_of_max_valuation_diff : σ' * T ^ 3 * T = σ' * T ^ 4 := by ring
    have integral_polynomial_hypothesis_of_aux_conditions : T ^ 2 * (T + 2) * (T * σ' / 4) = (σ' * T ^ 3 * T + σ' * T ^ 3 * 2) / 4 := by ring
    have eval_zero_combination_eq_sq : 16 * (n : ℝ) ^ 2 * (k + 2) * hi = 16 * ((n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi) := by ring
    rw [eval_zero_combination_eq_sq]
    linarith
  · have hX1 : (σ' + hi) * δ₁ ≤ (σ' + hi) * 1 := mul_le_mul_of_nonneg_left hδ₁ (by linarith)
    have h_loc_732 : hi * T ≤ T * σ' / 4 * T := mul_le_mul_of_nonneg_right h_le_7013 adj_101
    have hX2 : σ' * T * 100 ≤ σ' * T * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h_le_4943 : σ' * 100 ≤ σ' * T := mul_le_mul_of_nonneg_left hT h_le_6533
    have h_le_4870 : AnalyticActionHypotheses ≤ 10 * σ' * T + 10 * (hi * T) := by nlinarith [h_le_452]
    have hX : AnalyticActionHypotheses + η + (σ' + hi) * δ₁ ≤ 3 * (σ' * T ^ 2) := by nlinarith
    have hsq : √(n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T ^ 2 := by nlinarith
      calc √(n : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt h1
        _ = T := Real.sqrt_sq adj_101
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hc1 : 8 * √(n : ℝ) * ((k : ℝ) + 1) ≤ 8 * T * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 8 * √(n : ℝ) * ((k + 1) * (AnalyticActionHypotheses + η + (σ' + hi) * δ₁))
        = (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (AnalyticActionHypotheses + η + (σ' + hi) * δ₁) := by ring
      _ ≤ (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (8 * T * (2 * T)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 48 * (σ' * T ^ 4) := by ring
      _ ≤ (σ' * T ^ 2) ^ 3 / 2 := by
        have h0 : 0 ≤ σ' * T ^ 4 := by positivity
        linarith
      _ ≤ p := hp

end ExtendedRiemannHypothesis_1.BlockNormalForm.NaturalRealBounds
