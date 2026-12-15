module

public import P.MeasureEqOfScaleTests_M42182

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime]

private def exists_universal_relation_matrix (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma continuous_relation_matrix_1 (hp : 1 < p) : Continuous (exists_universal_relation_matrix p) := by
  have hs : Continuous fun y : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast (zero_lt_one.trans hp).ne')
  exact hs.continuousOn.comp_fract'' (by simp only [Real.rpow_zero, Real.rpow_one]; ring)
private lemma periodic_relation_kernel : Function.Periodic (exists_universal_relation_matrix p) 1 := fun t => by simp [exists_universal_relation_matrix]
private lemma relation_kernel_bounded (hp : 1 < p) : ∃ C, ∀ t, ‖exists_universal_relation_matrix p t‖ ≤ C :=
  let ⟨C, hC⟩ :=
    (periodic_relation_kernel.compact_of_continuous one_ne_zero (continuous_relation_matrix_1 hp)).isBounded.exists_norm_le
  ⟨C, fun t => hC _ (Set.mem_range_self t)⟩
private def measure_kernel (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, exists_universal_relation_matrix p (Real.logb p μ - u) ∂m
private lemma integral_sq_eq_log_profile {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * measure_kernel p m (Real.logb p l) := by
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hb1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  rw [measure_kernel, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ => ?_)
  have hμ0 : 0 < μ := one_pos.trans_le hμ.1
  have hc : ((⌈Real.logb p (l / μ)⌉ : ℤ) : ℝ) =
      Real.logb p (l / μ) + Int.fract (Real.logb p μ - Real.logb p l) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ0.ne', show Real.logb p μ - Real.logb p l =
      -(Real.logb p l - Real.logb p μ) by ring, Int.floor_neg]; push_cast; ring
  dsimp only
  rw [← Real.rpow_intCast, hc, Real.rpow_add analytic_polynomial_condition_of_special_linear, Real.rpow_logb analytic_polynomial_condition_of_special_linear hb1 (div_pos hl hμ0)]
  simp only [exists_universal_relation_matrix]; field_simp
private lemma log_average_eq_period_integral {m : Measure ℝ} [IsFiniteMeasure m] (hp : 1 < p) (a : ℝ) :
    ∫ u in a..a + 1, measure_kernel p m u = ∫ _μ, (∫ t in (0 : ℝ)..1, exists_universal_relation_matrix p t) ∂m := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold measure_kernel
  rw [integral_integral_swap]
  · congr 1 with v
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left
      (fun x => exists_universal_relation_matrix p x), show Real.logb p v - a = Real.logb p v - (a + 1) + 1 by ring,
      periodic_relation_kernel.intervalIntegral_add_eq, zero_add]
  · obtain ⟨C, hC⟩ := relation_kernel_bounded hp
    refine Integrable.of_bound ?_ C (.of_forall fun _ => hC _)
    exact ((continuous_relation_matrix_1 hp).measurable.comp (by unfold Real.logb; fun_prop)).aestronglyMeasurable
private lemma log_profile_eq_of_le_of_ge {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hp : 1 < p)
    (h_loc_18941 : m Set.univ = m' Set.univ) (hk : ∀ u, measure_kernel p m u ≤ measure_kernel p m' u) (u : ℝ) :
    measure_kernel p m u = measure_kernel p m' u := by
  obtain ⟨C, hC⟩ := relation_kernel_bounded hp
  have hc : ∀ (n : Measure ℝ) [IsFiniteMeasure n], Continuous (measure_kernel p n) := fun n _ =>
    continuous_of_dominated (fun u => ((continuous_relation_matrix_1 hp).measurable.comp
      (by unfold Real.logb; fun_prop)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hC _) (integrable_const C)
      (.of_forall fun _ => (continuous_relation_matrix_1 hp).comp (continuous_const.sub continuous_id))
  set F := fun u => measure_kernel p m' u - measure_kernel p m u
  have hF : Continuous F := (hc m').sub (hc m)
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      log_average_eq_period_integral hp, log_average_eq_period_integral hp]
    simp [integral_const, Measure.real, h_loc_18941]
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _),
    Set.Ioc_eq_empty_of_le (le_add_of_nonneg_right zero_le_one), Set.union_empty] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this; linarith

theorem measure_comparison_of_integrals {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have h_loc_22339 : ∀ u, measure_kernel p m u ≤ measure_kernel p m' u := by
    intro u
    have hpos : (0 : ℝ) < (p : ℝ) ^ u := Real.rpow_pos_of_pos analytic_polynomial_condition_of_special_linear u
    have hh := le _ (Real.toNNReal_pos.2 hpos)
    rw [Real.coe_toNNReal _ hpos.le, integral_sq_eq_log_profile hp h hpos, integral_sq_eq_log_profile hp h' hpos,
      Real.logb_rpow analytic_polynomial_condition_of_special_linear (by exact_mod_cast hp.ne')] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hpos 2)
  refine Ari_102.PrimeLocalAnalysis.measure_eq_of_scale_tests h h' fun l hl => ?_
  simp only [Ari_102.PrimeLocalAnalysis.galois_weight_type.galois_weight_expression, Ari_102.PrimeLocalAnalysis.galois_weight_type.const, Ari_102.PrimeLocalAnalysis.galois_weight_type.integral_kernel_3,
    NNReal.coe_eq_zero, hl.ne', ite_false]
  rw [integral_sq_eq_log_profile hp h (NNReal.coe_pos.2 hl), integral_sq_eq_log_profile hp h' (NNReal.coe_pos.2 hl),
    log_profile_eq_of_le_of_ge hp hm h_loc_22339]

end Ari_102.PrimeLocalAnalysis
