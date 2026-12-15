module
public import P.TowerWeightBound_M94077
public import P.IntervalIndexUnique_M90091
public import P.IndexedWeightNonneg_M08063
public import P.HomCongruenceOfTraceNondegenerate_M37907

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.NonnegativeSum_1

open com_125.ValuativeRankOneBounds com_125.FiniteMeasureConstraints
open scoped NNReal

section
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}


theorem measure_threshold_pos_1 (hm : 12 ≤ m) : 0 < measure_threshold (measure_index_bound m) := by
  unfold measure_threshold
  have h1 : (12 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) := by
    have : 12 ≤ finite_measure_bound_3 (measure_index_bound m) := by unfold finite_measure_bound_3 measure_index_bound; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < finite_measure_bound_3 (measure_index_bound m))
  linarith

theorem two_le_measure_index_bound (hm : 12 ≤ m) : 2 ≤ measure_index_bound m := by
  unfold measure_index_bound; omega

theorem measure_index_bound_spec (hm : 12 ≤ m) : finite_measure_bound_3 (measure_index_bound m) ≤ m := by
  unfold finite_measure_bound_3 measure_index_bound; omega

theorem integral_error_nonneg (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ integral_error_bound (measure_index_bound m) A a := by
  unfold integral_error_bound
  have : 0 ≤ measure_threshold (measure_index_bound m) := (measure_threshold_pos_1 hm).le
  positivity

theorem integral_error_bound_le_succ (hm : 12 ≤ m) (A a : ℕ) :
    integral_error_bound (measure_index_bound m) A a ≤ integral_error_bound (measure_index_bound m) A (a + 1) := by
  unfold integral_error_bound
  have : 0 ≤ measure_threshold (measure_index_bound m) := (measure_threshold_pos_1 hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem exists_log_interval_of_le {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.tendsto_centered_value_log i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have stable_subspace_of_commuting_span : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn stable_subspace_of_commuting_span
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (stable_subspace_of_commuting_span i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem projector_weight_zero (A b : ℕ) : conjugate_projector_intertwining A b 0 = 0 := by
  unfold conjugate_projector_intertwining
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem profile_sequence_apply (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    profile_sequence γ d μ = if d = 0 then γ μ else 0 := by
  unfold profile_sequence
  split_ifs <;> rfl

theorem projector_eq_zero_of_le {B A a : ℕ} (hA : 0 < A) (h_mem_2487 : 0 < measure_threshold B) {x : ℝ}
    (hx : x ≤ integral_error_bound B A a) : conjugate_projector_intertwining A a (x / measure_threshold B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold integral_error_bound at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / measure_threshold B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ h_mem_2487]
    linarith
  unfold conjugate_projector_intertwining
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem projector_eq_one_of_error_le {B A a : ℕ} (hA : 0 < A) (h_mem_2487 : 0 < measure_threshold B) {x : ℝ}
    (hx : integral_error_bound B A (a + 1) ≤ x) : conjugate_projector_intertwining A a (x / measure_threshold B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold integral_error_bound at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / measure_threshold B) := by
    rw [mul_div_assoc', le_div_iff₀ h_mem_2487]
    linarith
  unfold conjugate_projector_intertwining
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem lt_cutoff_iff_mass_gt {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < scale_cutoff_2 B c y ↔ c < indexed_mass_bound B y d := by
  constructor
  · intro h'
    exact lt_indexed_mass_of_lt_cutoff hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := index_lt_cutoff_of_mass_gt hB hc hy h'
    unfold hom_congruence_of_trace_nondegenerate at this
    omega

theorem lt_trace_index_iff_lt_scale_cutoff {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < hom_congruence_of_trace_nondegenerate B c y ↔ d < scale_cutoff_2 B c y := by
  unfold hom_congruence_of_trace_nondegenerate
  omega

theorem not_mem_ball_of_le_beta {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.tendsto_centered_value_log i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.inv_sq_pos.le))
  linarith [hm.1]

theorem not_mem_interval_of_upper_lt {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.tendsto_centered_value_log i := by
  intro hm
  have combine_arithmetic_bounds : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right combine_arithmetic_bounds g.inv_sq_pos.le))
      g.beta_condition.le
  linarith [hm.2]

theorem measure_profile_eq_indicator (t : Tow_100 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.tendsto_centered_value_log i₀)
    (hi : i₀ < n) : t.measure_profile n d μ = if d < t.linear_functional_bound_of_thresholds i₀ then 1 else 0 := by
  unfold Tow_100.measure_profile
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (interval_index_unique_1 h' hmem)) _
    · rfl

theorem measure_profile_eq_zero_off (t : Tow_100 g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.tendsto_centered_value_log i) :
    t.measure_profile n d μ = 0 := by
  unfold Tow_100.measure_profile
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem binary_index_le_add (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    is_term_binary_apply α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.mem_iff_sub_const_bounded α hα
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have hβ := g.beta_condition
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.inv_sq_pos.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (is_term_binary_apply α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.inv_sq_pos.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have wed_100 := hR.log_sum_identity_1
  unfold FiniteSetWithZeroAndFinset.finite_ball_bound FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound at wed_100
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have complex_derivative_eq : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem indexed_weight_eq_zero_above (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    indexed_weight m k wd (r α) μ d = 0 := by
  have hr := hT.mem_iff_sub_const_bounded α hα
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by exact_mod_cast measure_index_bound_spec hT.m_ge
  have aev_102 : (finite_measure_bound_3 (measure_index_bound m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 h_loc_18223)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_loc_18223.le
    have e2 := hT.mul_lower_le_error α hα
    calc (finite_measure_bound_3 (measure_index_bound m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (indexed_weight_nonneg _ _ _ _ _ _)
  exact (indexed_weight_le_mass_bound m k h_loc_18223 hr0 μ d).trans (indexed_mass_eq_zero_of_large aev_102 d).le

theorem threshold_bound_eq_finite_count (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : is_term_binary_apply α ≤ i + L) :
    (tower_constants_at hT α a hα).linear_functional_bound_of_thresholds i = finite_count_bound m (2 ^ h) k a := by
  show finite_ball_iteration_bound g L m (2 ^ h) k wd (r α) (is_term_binary_apply α) a i - finite_ball_iteration_bound g L m (2 ^ h) k wd (r α) (is_term_binary_apply α) a (i + L) = _
  unfold finite_ball_iteration_bound
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < is_term_binary_apply α) by omega), Nat.sub_zero]

theorem measure_error_cutoff_bound (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (h_loc_11844 : L ≤ i) (hi : i < is_term_binary_apply α) (htop : is_term_binary_apply α ≤ i + L) :
    (tower_constants_at hT α a hα).linear_functional_bound_of_thresholds i =
      hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show finite_ball_iteration_bound g L m (2 ^ h) k wd (r α) (is_term_binary_apply α) a i - finite_ball_iteration_bound g L m (2 ^ h) k wd (r α) (is_term_binary_apply α) a (i + L) = _
  unfold finite_ball_iteration_bound
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < is_term_binary_apply α) by omega), Nat.sub_zero]

end

end com_125.NonnegativeSum_1
