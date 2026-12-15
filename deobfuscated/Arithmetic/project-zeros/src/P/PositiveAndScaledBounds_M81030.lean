module
public import P.FiniteListScaleEstimate_M30493
public import P.RootWeightBounds_M19812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1.FiniteMassBounds

theorem inv_one_sub_bounds {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (polynomial_differentiation : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left polynomial_differentiation hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem positive_and_scaled_bounds {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem accumulated_period_bound {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (hlo_200 : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have h_le_3767 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg hlo_200 hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have h_loc_8439 : 0 ≤ y / Θ := div_nonneg hy h_le_3767.le
  have h_loc_1487 : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [h_loc_1487] at hsum
  have h_le_1453 : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ h_le_3767]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have matrix_comparison_of_local_data : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB matrix_comparison_of_local_data).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have h_loc_7837 : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have eval2_smul_of_is_homogeneous : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have nor_101 : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * nor_101
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) h_loc_7837
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem scaled_length_estimate {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (h_mem_1607 : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (h_ne_zero_861 : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_15991 : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ h_loc_15991
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA h_ne_zero_861 (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := positive_and_scaled_bounds h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have evr_100 : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg h_le_3767 h_loc_15991)
  have blm_100 : Θ ≤ Θ * sM := le_mul_of_one_le_right h_le_3767 h_mem_1607
  nlinarith

theorem small_ratio_estimate {κ o N len definable_formula_exists_arrays s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (lie_103 : 0 ≤ N) (hN : N ≤ 2 * Θ) (hlo_200 : 0 ≤ len) (hl : len ≤ 2 * Θ) (tan_101 : 0 ≤ definable_formula_exists_arrays)
    (hq : 1000 * Θ * definable_formula_exists_arrays ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * definable_formula_exists_arrays) :
    κ * (o + N * (100 * definable_formula_exists_arrays + r) + len * (2 * definable_formula_exists_arrays)) + definable_formula_exists_arrays ≤ 2 * o + s1 := by
  have a1 : N * (100 * definable_formula_exists_arrays + r) ≤ 2 * Θ * (130 * definable_formula_exists_arrays) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * definable_formula_exists_arrays) ≤ 2 * Θ * (2 * definable_formula_exists_arrays) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * definable_formula_exists_arrays + r) := mul_nonneg lie_103 (by linarith)
  have le_one_sub_inv_mul : 0 ≤ len * (2 * definable_formula_exists_arrays) := mul_nonneg hlo_200 (by linarith)
  have hB := positive_and_scaled_bounds h0 h2 (le_refl (o + N * (100 * definable_formula_exists_arrays + r) + len * (2 * definable_formula_exists_arrays))) (by linarith)
  have iterate_two_pow_le_ack : 1 * definable_formula_exists_arrays ≤ Θ * definable_formula_exists_arrays := mul_le_mul_of_nonneg_right hΘ tan_101
  nlinarith

theorem combined_error_le_2 {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (int_109 : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := positive_and_scaled_bounds h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem iteration_loss_le_cube {U N len transcendence_basis_specialization_step ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (lie_103 : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (h_ne_zero_134 : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : transcendence_basis_specialization_step ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (transcendence_basis_specialization_step + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have a1 : N * (transcendence_basis_specialization_step + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) lie_103
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have le_one_sub_inv_mul : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ h_le_3767
  have iterate_two_pow_le_ack : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg h_le_3767 h_le_3767)
  have iterate_ack_le_higher_ack : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) h_le_3767
  nlinarith

theorem iteration_remainder_bound {κ δ N len o s1 o₁ r h_loc_3215 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (lie_103 : 0 ≤ N) (hN : N ≤ 2 * Θ) (hlo_200 : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ h_loc_3215) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_loc_3215) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + h_loc_3215) := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_loc_3215 := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_loc_3215 ≤ 100 * o + 130 * o₁ + Θ ^ 4 * h_loc_3215 := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg lie_103 hI0
  have le_one_sub_inv_mul : 0 ≤ len * o₁ := mul_nonneg hlo_200 ho₁
  have hB := positive_and_scaled_bounds h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_loc_3215) + len * o₁)) (by linarith)
  have connected_invariant_open_comparison : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have shifted_commutator_sandwich_eq_zero : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right connected_invariant_open_comparison h_le_3767
      _ = Θ ^ 6 := by ring
  have mul_106 : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero ho, mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero ho₁,
    mul_le_mul_of_nonneg_right mul_106 hη, mul_le_mul_of_nonneg_right h_le_5806 ho₁]

theorem sqrt_log_two_le {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have exc_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left exc_100.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem scaled_product_le_sq_mul {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (h_ne_zero_134 : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) h_ne_zero_134
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1.FiniteMassBounds

namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

set_option maxHeartbeats 800000 in
theorem configuration_scale_refinement (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : UltrascaleSizeConditions (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * measure_threshold_1 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (weighted_count_estimate h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) +
      L.sum * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
        (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      weighted_count_estimate h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (extension_set_of_finset + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, h_arg_5395, h_arg_4070, h_arg_10985⟩ := finite_list_scale_estimate extension_set_of_finset c₁ hc₁ c hce F
  have h_le_3776 : 1000000 ≤ c := by omega
  have h_loc_21023 : (1000000 : ℝ) ≤ c := by exact_mod_cast h_le_3776
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.hundred_le_theta
  have h_le_2271 : (1000 : ℝ) ≤ Θ := by linarith
  have h_le_1820 : (10 : ℝ) ≤ Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right h_loc_21023 h_le_5037) F.mul_log_scale_le
  have lie_103 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have h_loc_2619 : (L.sum : ℝ) ≤ 2 * Θ := F.period_index_le_exp
  have hlo_200 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.exponential_scale_bound F.period_index_le_exp
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have theta_pow_le_scale_1 : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_2271 h_le_3767.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.theta_pow_le_scale 2 (by omega)
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left pol_110 adj_101.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) := by
    refine le_trans ?_ F.two_le_order
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * extension_set_of_finset + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.theta_pow_le_scale _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have polynomial_relation_iff : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ adj_101 h_loc_10516
  have h_loc_11602 : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hθ : ((measure_threshold_1 Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have hlo_156 : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold measure_threshold_1
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_le_3767.le _), Real.rpow_neg h_le_3767.le, hlo_156]
  have field_condition_of_matrix_valuation : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_le_3767.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (measure_threshold_1 Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (measure_threshold_1 Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [field_condition_of_matrix_valuation]
  have h_loc_102 : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have h_loc_18083 : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_18083
  obtain ⟨val_151, valuation_condition_of_analytic_hypotheses, prime_measure_eq_4⟩ := FiniteMassBounds.inv_one_sub_bounds (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have h_loc_4624 : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have h_loc_8506 : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans valuation_condition_of_analytic_hypotheses (by linarith), val_151, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.linear_count_le_log_cube.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  ·
    have h_le_3447 : η ≤ 1 / 100 := by
      refine F.scale_eq_4.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have h_loc_10017 : (m : ℝ) ≤ Θ := by
      have h_loc_10182 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left h_loc_10182 (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.succ_mul_le_energy_one
    have h_loc_14190 := filtration_estimate_mono_exponents hh F.inv_sq_pos h_le_3447 H.exists_group_factorization H.valuation_eval_le_one H.linear_count_le_log_cube F.error_le H.error_nonneg H.error_le_of_box_approximation h_le_5806 h_loc_10017
    have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ h_loc_16353))
    have hle_121 : weighted_count_estimate h η m f e' (E + 1 / Θ) =
        weighted_count_estimate h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold weighted_count_estimate; ring
    rw [hle_121]
    exact FiniteMassBounds.accumulated_period_bound val_151 h_loc_4624 h_le_1820 h_loc_14190.1 (h_loc_14190.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg lie_103 hK0) hlo_200 hP0 h_arg_5395
  ·
    have first_period_eq : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have h_mem_1607 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.two_le_size])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul first_period_eq, Real.log_pow]
      push_cast
      exact FiniteMassBounds.scaled_product_le_sq_mul (Real.sqrt_nonneg _) (FiniteMassBounds.sqrt_log_two_le h_le_1820) h_le_3767.le
        h_le_5037 hℓ
    have h_ne_zero_861 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ pol_110))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ 2)
    exact FiniteMassBounds.scaled_length_estimate h_loc_8506 valuation_condition_of_analytic_hypotheses h_le_2271 h_mem_1607 H.total_degree_le h_ne_zero_861 hA h_loc_2619 hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ adj_101.ne', one_mul]
    have hr : 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact FiniteMassBounds.small_ratio_estimate h_loc_8506 valuation_condition_of_analytic_hypotheses h_le_5806 H.offset_nonneg lie_103 h_loc_2619 hlo_200 hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.epsilon_le_one_div_hundred ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add h_le_3767, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg h_le_3767.le _)
    exact FiniteMassBounds.combined_error_le_2 h_loc_8506 valuation_condition_of_analytic_hypotheses (Real.rpow_nonneg h_le_3767.le _) hε h_arg_4070 h_arg_10985
  ·
    have matrix_comparison_of_local_data : (0 : ℝ) < bounded_analytic_chart_of_prime extension_set_of_finset Θ := lt_of_lt_of_le (by positivity) F.scale_pow_le_current_index_1
    have h_mem_1543 : (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) ≤ sc.T := by
      refine le_trans F.jet_submodule_le ?_
      calc 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20) ≤ Θ * Θ ^ (4 * extension_set_of_finset + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * extension_set_of_finset + 21) := by ring
        _ ≤ sc.T := F.theta_pow_le_scale _ (by omega)
    exact FiniteMassBounds.iteration_loss_le_cube h_le_2271 lie_103 h_loc_2619 hl h_le_5037 hℓ (Real.log_le_log matrix_comparison_of_local_data h_mem_1543)
  ·
    intro δ' prime_measure_eq_3
    have h_loc_18083 : 100 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (polynomial_relation_iff.trans h_loc_11602))
        (by norm_num)
    exact FiniteMassBounds.iteration_remainder_bound h_loc_8506 valuation_condition_of_analytic_hypotheses h_le_2271 prime_measure_eq_3 H.offset_nonneg lie_103 h_loc_2619 hlo_200 hl
      (inv_nonneg.mpr adj_101.le) h_loc_11602 (by positivity) h_loc_18083 (Real.sqrt_nonneg η)

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
