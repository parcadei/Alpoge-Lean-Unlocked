module
public import P.LogWeight_M04994

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.LogarithmicSum_1
open Finset Real LogarithmicSums

def log_pair_weight (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def entropy_parameter_condition (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * log_weight (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * log_weight (θ / τ + 2 * θ) ≤ ε / 256

private theorem weighted_log_sum_le_product_sub {a s q : ℝ} (ha : 0 ≤ a) (is_unit_of_invertible_change : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le is_unit_of_invertible_change
  · have hs : 0 < s := lt_of_lt_of_le h is_unit_of_invertible_change
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem mul_log_le_mul_log_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem log_inv_sub_le_twice {q : ℝ} (tan_101 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem log_pair_weight_le_cross_entropy {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (tan_101 : 0 < q) (tangent_size_one_of_height_axioms : q < 1) :
    log_pair_weight a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := weighted_log_sum_le_product_sub ha (le_add_of_nonneg_right hb) tan_101
  have h2 := weighted_log_sum_le_product_sub hb (le_add_of_nonneg_left ha) (sub_pos.mpr tangent_size_one_of_height_axioms)
  unfold log_pair_weight
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem log_pair_weight_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ log_pair_weight a b := by
  have h1 := mul_log_le_mul_log_add ha hb
  have h2 := mul_log_le_mul_log_add hb ha
  rw [add_comm b a] at h2
  unfold log_pair_weight
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem finite_weight_pair_estimate {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (analytic_geometry : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_loc_21879 : ∀ k ∈ s, D k ≤ m) (h_ne_zero_1249 : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (projection_intertwines_matrix : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, log_pair_weight (C k) (D k) ≤ 2 * n * (log_weight (2 * θ) * (m * log_weight (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp projection_intertwines_matrix
  set q := 2 * θ * p / m with hq
  have tan_101 : 0 < q := by positivity
  have tangent_size_one_of_height_axioms : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have h_loc_3603 : Real.log (1 / (1 - q)) ≤ 2 * q := log_inv_sub_le_twice tan_101.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ tan_101]; linarith)
  have step : ∀ k ∈ s, log_pair_weight (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := log_pair_weight_le_cross_entropy (analytic_geometry k hk) (hD0 k hk) tan_101 (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left h_loc_3603 (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (h_loc_21879 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, log_pair_weight (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, log_pair_weight (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have parabolic_lie_automorphism_iff_real : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have h_loc_12726 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : log_weight (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold log_weight; ring
  have hφ2 : m * log_weight (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold log_weight
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have coefficient_norm_4 : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp projection_intertwines_matrix
    linarith
  rw [hφ1, hφ2]
  rw [parabolic_lie_automorphism_iff_real, h_loc_12726] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem finite_weight_threshold_estimate {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (h_ne_zero_861 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (h_loc_15843 : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1)
    (h_ne_zero_1249 : 0 < θ) (hθ : θ ≤ 1 / 16) (h_le_4907 : 0 < τ) (exh_100 : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (h_loc_14338 : 2 * log_weight (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (projection_intertwines_matrix : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, log_pair_weight (A k) (B k) ≤ ε / 256 * n * (m * log_weight (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp projection_intertwines_matrix
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * log_weight (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold log_weight
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp projection_intertwines_matrix
    linarith
  have h_loc_24232 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h_loc_15843 k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with h_loc_18716 | h_loc_16619
  ·
    set o := ε / 256 with ho
    have h_le_1001 : 0 < o := by positivity
    have h_le_1058 : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := log_inv_sub_le_twice h_le_1001.le h_le_1058
    have hlo_200 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, log_pair_weight (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := log_pair_weight_le_cross_entropy (h_ne_zero_861 k hk) (hB0 k hk) h_le_1001 (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, log_pair_weight (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, log_pair_weight (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact h_loc_24232 _ hlo_200
    have h_le_6863 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ h_le_4907 hp]; linarith
    have mat_106 : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (exh_100.trans (mul_le_mul_of_nonneg_left h_le_6863 h_le_1001.le)) hp.le
      linarith
    have submodule_independence := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left mat_106 hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have spe_100 : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, spe_100, submodule_independence, hsum]
  ·
    set ξ := θ / τ + 2 * θ with h_arg_10529
    have h_ne_zero_246 : 0 < ξ := by positivity
    have h_le_6166 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := log_inv_sub_le_twice h_ne_zero_246.le hξ
    have hlo_200 : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ h_ne_zero_246]; linarith)
    have step : ∀ k ∈ s, log_pair_weight (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := log_pair_weight_le_cross_entropy (h_ne_zero_861 k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left h_le_6166 (h_ne_zero_861 k hk)
      linarith
    have h_le_260 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have h_le_2276 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h_le_4907]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [h_arg_10529]; nlinarith
    have hsum : ∑ k ∈ s, log_pair_weight (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, log_pair_weight (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact h_loc_24232 _ (by positivity)
    have hφ : log_weight ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold log_weight; rw [one_div, Real.log_inv]; ring
    rw [hφ] at h_loc_14338
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left h_loc_14338 (by positivity)
    have spe_100 : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have finite_prime_condition_of_max_valuation_diff : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg integral_polynomial_hypothesis_of_aux_conditions spe_100, mul_nonneg integral_polynomial_hypothesis_of_aux_conditions finite_prime_condition_of_max_valuation_diff]

theorem four_weight_sum_bound {ε θ : ℝ} (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (hθ : entropy_parameter_condition ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (h_ne_zero_861 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (analytic_geometry : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_loc_15843 : ∀ k ∈ s, A k ≤ p) (h_loc_21879 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (projection_intertwines_matrix : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (log_pair_weight (A k) (B k) + log_pair_weight (C k) (D k)) ≤
      ε / 128 * n * (m * log_weight (p / m) + m * w) := by
  obtain ⟨h_ne_zero_1249, h_loc_5398, h_arg_3699, τ, h_le_4907, -, exh_100, hξ, h_loc_14338⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (h_loc_15843 k hk) (h_ne_zero_861 k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum analytic_geometry hk).trans hCs) (analytic_geometry k hk)
    have hz : ∑ k ∈ s, (log_pair_weight (A k) (B k) + log_pair_weight (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, log_pair_weight]
    rw [hz]
    have hm0 : 0 ≤ m := projection_intertwines_matrix
    simp only [zero_div, log_weight, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp projection_intertwines_matrix
    have hCD := finite_weight_pair_estimate s n hs C D analytic_geometry hD0 h_loc_21879 h_ne_zero_1249 h_loc_5398 hp projection_intertwines_matrix hC
    have hAB := finite_weight_threshold_estimate s n hs A B h_ne_zero_861 hB0 h_loc_15843 hε congruent_one_pow h_ne_zero_1249 h_loc_5398 h_le_4907 exh_100 hξ h_loc_14338 hp projection_intertwines_matrix hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * log_weight (p / m) := by
      have hφ2 : m * log_weight (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold log_weight
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp projection_intertwines_matrix
        linarith
      rw [hφ2]
      nlinarith
    set M := m * log_weight (p / m)
    have h_le_6398 : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right h_arg_3699 h_le_6398
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, h_le_6398, hmw]

end Corollaries_1.SumProduct_1.LogarithmicSum_1
