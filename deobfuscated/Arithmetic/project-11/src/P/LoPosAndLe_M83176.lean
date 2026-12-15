module

public import P.DistTranslateScaledSum_M08575

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {η l : ℝ}

theorem window_indicator_eq_one_of_mem {μ : ℝ} (hμ : μ ∈ exists_group_factorization η l) : window_indicator η l μ = 1 := Set.indicator_of_mem hμ _
theorem window_indicator_eq_zero_of_not_mem {μ : ℝ} (hμ : μ ∉ exists_group_factorization η l) : window_indicator η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem lo_pos_and_le (h : HomogeneousEliminationData p η l) : 0 < lo η l := mul_pos (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_lt_quarter])
omit [Fact p.Prime] in
theorem specialization_eq_lo_mul_exp (h : HomogeneousEliminationData p η l) : specialize_at_vanishing_parameter η l = lo η l * Real.exp (det_scaled_evaluations_eq_smul η) := by
  have : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  rw [det_scaled_evaluations_eq_smul, Real.exp_log (div_pos (by linarith [h.eta_pos]) this), specialize_at_vanishing_parameter, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : NormalizedActionData p M) (hm : B.m = rea_101 p) (h : HomogeneousEliminationData p η l) {d : finite_coordinate_space p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : measurable_bounded_on_fundamental_interval p a) (ha' : measurable_bounded_on_fundamental_interval p a')
private theorem aeval_mem_adjoin_of_coeff_mem : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_compl_ico_eq_zero
private theorem integrable_abs_pow (n : ℕ) : Integrable (fun μ => μ ^ n * (window_indicator η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (window_indicator_measurable_bounded_1 (p := p) η l).1))) ?_
  filter_upwards [aeval_mem_adjoin_of_coeff_mem B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ exists_group_factorization η l
  · simpa [window_indicator_eq_one_of_mem hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [window_indicator_eq_zero_of_not_mem hw]
include hm h hd ha ha'
theorem quadratic_interval_expansion (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * window_indicator η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * det_scaled_evaluations_eq_smul η + 2 * A * b * (specialize_at_vanishing_parameter η l - lo η l) + b ^ 2 * ((specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.window_indicator_moments
  have n₀ : Integrable (fun μ => (window_indicator η l μ : ℝ)) B.m := by simpa using integrable_abs_pow (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (window_indicator η l μ : ℝ)) B.m := by simpa using integrable_abs_pow (η := η) (l := l) B 1
  rw [dist_sq_eq_integral_sub_sq B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_abs_pow B 2).const_mul _))
  filter_upwards [aeval_mem_adjoin_of_coeff_mem B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ exists_group_factorization η l
  · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one]
    ring
  · simp [window_indicator_eq_zero_of_not_mem hw]
omit ha' in
theorem quadratic_interval_formula (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * window_indicator η l μ) :
    isi_100 (B.F a d) ^ 2 = A ^ 2 * det_scaled_evaluations_eq_smul η + 2 * A * b * (specialize_at_vanishing_parameter η l - lo η l) + b ^ 2 * ((specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [isi_100, ← map_eq_zero_of_condition B hd]
  exact quadratic_interval_expansion B hm h hd ha measurable_bounded_zero A b fun μ hμ => by simpa using e μ hμ
theorem dist_le_sqrt_inf_gaps {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * window_indicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(det_scaled_evaluations_eq_smul η) := by
  have n₀ : Integrable (fun μ => (window_indicator η l μ : ℝ)) B.m := by simpa using integrable_abs_pow (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_integral_sub_sq B ha ha' hd, ← h.window_indicator_moments.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [aeval_mem_adjoin_of_coeff_mem B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ exists_group_factorization η l
  · simp [window_indicator_eq_one_of_mem hw]
  · simp [window_indicator_eq_zero_of_not_mem hw]
end Dist

def complex_expansion_criterion (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def galois_character_induction (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem expansion_fundamental_interval_bound (hγ : measurable_bounded_on_fundamental_interval p γ) (k : ℕ) : measurable_bounded_on_fundamental_interval p (complex_expansion_criterion k γ) := (hγ.smul k).fg_adjoin_and_is_transcendence_basis measurable_real_toNNReal
theorem character_fundamental_interval_bound (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (galois_character_induction γ) :=
  measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 (hγ.1 (measurableSet_singleton 0).compl)
theorem both_expansions_zero_of_action_zero (h : γ μ = 0) : complex_expansion_criterion k γ μ = 0 ∧ galois_character_induction γ μ = 0 := by simp [complex_expansion_criterion, galois_character_induction, h]
theorem weight_differences_eq (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (complex_expansion_criterion k γ μ : ℝ) = k * γ μ - μ ∧ (galois_character_induction γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [complex_expansion_criterion, NNReal.coe_sub le, galois_character_induction, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
