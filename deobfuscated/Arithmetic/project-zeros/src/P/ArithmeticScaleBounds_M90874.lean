module
public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.UniformPlaceEstimate_M71399
public import P.BoxIntegerShiftEstimate_M49546
public import P.UniformCoordinateEstimate_M86764
public import P.ValuationMatrixSqLeLogCard_M35476
public import P.EventuallyDistFiltrationLe_M60676
public import P.IntegralLeIntervalLengthMul_M49757
public import P.ExistsCountableCompatibleExtension_M89618
public import P.RelationOfNonmembership_M71517
public import P.SevenLeScale_M02033
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem endpoint_weight_estimate {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hT : (100 : ℝ) ≤ sc.T)
    (h_mem_2083 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_arg_11590 σ : Type} [Fintype σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : PrimeUltrascaleBounds c' sc g e st m l L q₀ N Q H) :
    PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hme_102 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_le_8613 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_2083 hcc
  refine { h with eight_le_level := fun α => ?_, hundred_le_Q := fun α => ?_, measure_family := fun α => ?_, mul_weight_bound := fun π => ?_ }
  · have h1 := h.eight_le_level α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.hundred_le_Q α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.measure_family α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.mul_weight_bound π
    have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_3
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem ari_101 {c : ℕ} (hc : 1 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (h_mem_2083 : Real.log (g.β * sc.T) ≤ Θ) (h_loc_24771 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    linarith
  have h_loc_8098 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_loc_22210, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.lower_scale_le_height
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.one_le_log_scale_1
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := le_trans pol_110 sc.cubic_splitting_bound
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha continuous_matrix_eq) pol_110
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem nat_mul_pow_le_pow {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem prime_scale_estimate {k σ S Dg exists_extension_matrix_data ny h_arg_13799 T h_arg_457 h_arg_10350 Φ h_loc_4207 M extension_set_of_finset hi ϖ h_loc_5711 h_le_2427 : ℝ}
    (val_151 : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (pol_110 : 1 ≤ T) (hM : 1 ≤ M) (h_arg_13646 : 0 ≤ h_le_2427) (h_le_2035 : h_le_2427 ≤ M) (h_le_3993 : σ ≤ h_loc_5711)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (extension_size_le : 0 ≤ extension_set_of_finset) (h_le_6772 : 0 ≤ h_arg_457) (h_loc_9685 : 0 ≤ h_arg_10350) (h_le_1350 : h_arg_457 ≤ Φ) (h_mem_228 : h_arg_10350 ≤ Φ)
    (h_le_1160 : 1 ≤ Φ) (h_cont_19 : (14 * extension_set_of_finset + 4) * Φ ≤ h_loc_4207)
    (height_linear_forms_le : exists_extension_matrix_data ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_arg_10350 * M * (hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (hei_109 : k * σ * S - Dg - (extension_set_of_finset * h_arg_457 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_le_2427) + k * σ * T⁻¹) ≤ h_arg_13799) :
    exists_extension_matrix_data + (k * σ) ^ 2 * ny - 2 * (k * σ) * h_arg_13799 ≤
      h_loc_4207 * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T) := by
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_6533 : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg matrix_comparison_of_local_data h_le_6533
  have first_period_eq : 0 ≤ M := by linarith
  have h_loc_3015 : 0 ≤ Φ := le_trans h_le_6772 h_le_1350
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have h_le_1743 : 0 ≤ h_loc_5711 := le_trans h_le_6533 h_le_3993
  have h_mem_2249 : 0 ≤ M * k ^ 2 * h_loc_5711 := by positivity
  have h_ne_zero_235 : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have h_le_675 : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = extension_set_of_finset * h_arg_457 * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_2427) := ⟨_, rfl⟩
  obtain ⟨indexed_polynomial_row, specialize_rename_eq_aeval⟩ : ∃ indexed_polynomial_row, indexed_polynomial_row = extension_set_of_finset * h_arg_457 * ((k + 1) * (σ / T ^ 2) * h_le_2427) := ⟨_, rfl⟩
  have hsplit : extension_set_of_finset * h_arg_457 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_le_2427) = E + indexed_polynomial_row := by rw [hE, specialize_rename_eq_aeval]; ring
  rw [hsplit] at hei_109
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + indexed_polynomial_row + k * σ * T⁻¹)) ≤ 2 * (k * σ) * h_arg_13799 :=
    mul_le_mul_of_nonneg_left hei_109 (by positivity)
  have h_loc_9570 : 2 * (k * σ) * (k * σ * S - Dg - (E + indexed_polynomial_row + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * indexed_polynomial_row - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← h_le_675]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have symplectic_entry_eq_dot_product : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : exists_extension_matrix_data + (k * σ) ^ 2 * ny - 2 * (k * σ) * h_arg_13799 ≤
      h_arg_10350 * M * (hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * indexed_polynomial_row := by
    linarith
  have h2b : 2 * (k * σ) * indexed_polynomial_row ≤ 4 * extension_set_of_finset * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have h_loc_21124 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg h_le_6533 hT.le) h_loc_21124
    have f1 : (k + 1) * (σ / T ^ 2) * h_le_2427 ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) h_le_2035 h_arg_13646 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have map_ring_bifiltration_exp_mul_exp : 2 * (k * σ) * indexed_polynomial_row ≤ 2 * extension_set_of_finset * h_arg_457 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * indexed_polynomial_row = 2 * extension_set_of_finset * h_arg_457 * (k * σ * ((k + 1) * (σ / T ^ 2) * h_le_2427)) := by rw [specialize_rename_eq_aeval]; ring
        _ ≤ 2 * extension_set_of_finset * h_arg_457 * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * extension_set_of_finset * h_arg_457 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left h_le_1350 (by positivity : (0 : ℝ) ≤ 4 * extension_set_of_finset * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * indexed_polynomial_row ≤ 2 * extension_set_of_finset * h_arg_457 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := map_ring_bifiltration_exp_mul_exp
      _ = (4 * extension_set_of_finset * M * (k ^ 2 * σ ^ 2 / T)) * h_arg_457 := by ring
      _ ≤ (4 * extension_set_of_finset * M * (k ^ 2 * σ ^ 2 / T)) * Φ := lie_bracket_matrix_intertwine
      _ = 4 * extension_set_of_finset * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * extension_set_of_finset * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_loc_5711) := by
    have u1 : (k + 1) * 2 * h_le_2427 ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * h_le_2427 ≤ (2 * k) * 2 * h_le_2427 :=
        mul_le_mul_of_nonneg_right (by linarith) h_arg_13646
      have a2 : 4 * k * h_le_2427 ≤ 4 * k * M := mul_le_mul_of_nonneg_left h_le_2035 (by linarith)
      linarith
    have mem_subfield_of_algebraic_sequence : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_2427) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_loc_5711) := by
      have v1 : k * σ * ((k + 1) * 2 * h_le_2427) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * h_loc_5711) := by
        have tez_100 : k ^ 2 * σ ≤ k ^ 2 * h_loc_5711 := mul_le_mul_of_nonneg_left h_le_3993 (sq_nonneg k)
        have twm_100 : k ^ 2 * h_loc_5711 ≤ M * (k ^ 2 * h_loc_5711) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans tez_100 twm_100
        have := mul_le_mul_of_nonneg_left this first_period_eq
        linarith [show M * (M * (k ^ 2 * h_loc_5711)) = M * (M * k ^ 2 * h_loc_5711) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_2427) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * h_le_2427) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have triple_sub_one_mul_eq_zero : 2 * (k * σ) * E = 2 * extension_set_of_finset * h_arg_457 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_2427)) := by
      rw [hE]; ring
    have u4 : 2 * extension_set_of_finset * h_arg_457 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_2427)) ≤
        2 * extension_set_of_finset * h_arg_457 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_loc_5711)) :=
      mul_le_mul_of_nonneg_left mem_subfield_of_algebraic_sequence (by positivity)
    have h_loc_20248 : 2 * extension_set_of_finset * h_arg_457 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_loc_5711)) ≤
        2 * extension_set_of_finset * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_loc_5711)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h_le_1350 (by positivity)
    have h_loc_7277 : 2 * extension_set_of_finset * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_loc_5711)) ≤
        10 * extension_set_of_finset * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_loc_5711) := by
      have : 0 ≤ extension_set_of_finset * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : h_arg_10350 * M * (hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : h_arg_10350 * M ≤ Φ * M := mul_le_mul_of_nonneg_right h_mem_228 first_period_eq
    calc h_arg_10350 * M * (hi ^ 2 + M * k ^ 2 * h_loc_5711 + k ^ 2 * σ ^ 2 / T) ≤ h_arg_10350 * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have h_le_2486 : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le h_le_1160 hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 h_le_2486
    linarith
  have h5 : 10 * extension_set_of_finset * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_loc_5711) ≤ 10 * extension_set_of_finset * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * h_loc_5711 ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have abv_100 := mul_le_mul_of_nonneg_right h_cont_19 (mul_nonneg first_period_eq hB0)
  have eval_zero_combination_eq_sq : h_loc_4207 * M * B = h_loc_4207 * (M * B) := by ring
  rw [eval_zero_combination_eq_sq]
  have h_le_5644 : 4 * extension_set_of_finset * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * extension_set_of_finset * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, h_le_5644, abv_100]

set_option maxHeartbeats 800000 in
theorem exact (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, valuation_neighborhood_condition ℓ D.exi_107 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.exi_107.exi_113 ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨tot_100, hC⟩ := large_scale_uniform_estimate hS 1
  obtain ⟨extension_set_of_finset, hL⟩ := exists_endpoint_approximation_threshold hS 1
  obtain ⟨coordinate_field_const, hP⟩ := uniform_place_estimate_1 hS 1
  obtain ⟨pre_100, hI⟩ := uniform_place_family_bound hS 1
  obtain ⟨cF, hF⟩ := LocalIntegration_1.uniform_coordinate_estimate hS
  obtain ⟨h_mem_1919, hO⟩ := LocalIntegration_1.relation_of_nonmembership hS
  refine ⟨tot_100 + extension_set_of_finset + coordinate_field_const + pre_100 + cF + h_mem_1919 + 100 * (extension_set_of_finset + coordinate_field_const + pre_100 + 1) + 10, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613
    lo hi hsupp h_loc_23988 hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hm hQ h_loc_24771 hH h_mem_2083 J k ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 h_ne_zero_1223 σ' hσ1 h_loc_18522 h_arg_3638 hΛ Z int_109 D h_loc_2606 h_le_487 hDz => ?_⟩
  have aev_102 := ari_101 (by omega) hR hσ1 h_mem_2083 h_loc_24771 hΛ
  obtain ⟨h_loc_22210, h_loc_8098, h_mem_1528, h_le_1350, hn, h_loc_7557⟩ := aev_102
  have h_loc_5443 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_loc_8098 hc') hG
  have h_loc_2002 : ∀ c' : ℕ, c' ≤ c → PrimeUltrascaleBounds c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    endpoint_weight_estimate hc' h_loc_22210 h_loc_8098 h_mem_1528 h_loc_4613
  have h_le_8075 : ∀ c' : ℕ, c' ≤ c → FiniteMeasureScaleBounds c' sc g := fun c' hc' => FiniteMeasureScaleBounds.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) prime_measure_eq_4)
  have h_loc_20561 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_loc_6586 (by norm_num)
  have hle_130 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_loc_6586 h_loc_18522)
  have hlt_200 : 0 ≤ hi := le_trans hle_130.le hlh
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_1160 : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have h_le_2786 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_le_2522 : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_loc_18456 : ((100 * (extension_set_of_finset + coordinate_field_const + pre_100 + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    nat_mul_pow_le_pow (by omega) h_le_1350
  have h_le_2035 : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_loc_12806 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ^ 2 ≤ stage_measure_bound sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC tot_100 le_rfl w sc g (h_le_8075 tot_100 (by omega)) (h_loc_5443 tot_100 (by omega)) e st m l L q₀ N Q H
      (h_loc_2002 tot_100 (by omega)) J u hu).2.1 Z int_109
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H h_loc_4613 lo hi hsupp h_loc_23988 hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hm hQ h_loc_24771 hH h_mem_2083
      J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 h_ne_zero_1223 σ' hσ1 h_loc_18522 h_arg_3638 hΛ Z int_109 D h_loc_2606 h_le_487 hDz
  · intro s hs h_le_951
    have hei_109 := hL extension_set_of_finset le_rfl w sc g (h_le_8075 extension_set_of_finset (by omega)) (h_loc_5443 extension_set_of_finset (by omega)) e st m l L q₀ N Q H (h_loc_2002 extension_set_of_finset (by omega))
      lo hi hsupp h_loc_23988 hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hm hQ J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3638 (h_loc_7557 extension_set_of_finset (by omega)) Z int_109 (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs h_le_951 D h_loc_2606 hDz
    rw [pow_one] at hei_109
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have height_linear_forms_le := hF cF le_rfl w sc g (h_le_8075 cF (by omega)) (h_loc_5443 cF (by omega)) e st m l L q₀ N Q H
      (h_loc_2002 cF (by omega)) lo hi hsupp h_loc_23988 hlh Θ hm hQ h_loc_24771 h_mem_2083 J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 (fun u => (h_ne_zero_1223 u).1) σ' hσ1 h_loc_18522
      h_arg_3638 (h_loc_7557 cF (by omega)) Z int_109 D h_loc_2606 h_le_487 hDz _ hp
    have hcs := h_loc_12806 s hs
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right]
    push_cast
    have hK : (14 * (extension_set_of_finset : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ h_loc_18456
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ coordinate_field_const := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ pre_100 := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (prime_scale_estimate val_151 h_loc_6586 (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) h_le_2035 h_loc_20561 hlt_200 (Real.sqrt_nonneg _)
      (Nat.cast_nonneg extension_set_of_finset) (by positivity) (by positivity) h_le_2786 h_le_2522 h_le_1160 hK height_linear_forms_le hcs hei_109)
    ring

end ExtendedRiemannHypothesis_1.BlockNormalForm
