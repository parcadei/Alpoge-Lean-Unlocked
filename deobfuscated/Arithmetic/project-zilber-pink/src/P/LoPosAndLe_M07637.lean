module

public import P.DistTranslateScaledSum_M24241

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {η l : ℝ}

theorem window_indicator_eq_one_of_mem {μ : ℝ} (hμ : μ ∈ exists_group_factorization η l) : window_indicator η l μ = 1 := by simp [window_indicator, hμ]

theorem window_indicator_eq_zero_of_not_mem {μ : ℝ} (hμ : μ ∉ exists_group_factorization η l) : window_indicator η l μ = 0 := by simp [window_indicator, hμ]

omit [Fact p.Prime] in
theorem lo_pos_and_le (h : HomogeneousEliminationData p η l) : 0 < lo η l := mul_pos (by linarith [h.exists_quartic_decomposition]) (by linarith [h.eta_lt_quarter])

omit [Fact p.Prime] in
theorem specialization_eq_lo_mul_exp (h : HomogeneousEliminationData p η l) : specialize_at_vanishing_parameter η l = lo η l * Real.exp (det_scaled_evaluations_eq_smul η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  rw [det_scaled_evaluations_eq_smul, Real.exp_log (div_pos (by linarith [h.eta_pos]) h1), lo, specialize_at_vanishing_parameter, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : NormalizedActionData p M) (hm : B.m = rea_101 p) (h : HomogeneousEliminationData p η l) {d : finite_coordinate_space p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : measurable_bounded_on_fundamental_interval p a) (ha' : measurable_bounded_on_fundamental_interval p a')
private theorem aeval_mem_adjoin_of_coeff_mem : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_compl_ico_eq_zero

private theorem window_indicator_sq (μ : ℝ) : (window_indicator η l μ : ℝ) ^ 2 = window_indicator η l μ := by
  by_cases w : μ ∈ exists_group_factorization η l <;> simp [window_indicator, w]

private theorem integrable_abs_pow (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (window_indicator η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : exists_group_factorization η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (exists_group_factorization η l))) using 1
  · funext μ; by_cases w : μ ∈ exists_group_factorization η l <;> simp_all [window_indicator, exists_group_factorization]
  · infer_instance

include hm h in
private theorem interval_integral_formula (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * window_indicator η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * det_scaled_evaluations_eq_smul η + 2 * A * b * (specialize_at_vanishing_parameter η l - lo η l) + b ^ 2 * ((specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.window_indicator_moments
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (window_indicator η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * window_indicator η l μ) + b ^ 2 * (μ ^ 2 * window_indicator η l μ) ∂B.m :=
    integral_congr_ae ((aeval_mem_adjoin_of_coeff_mem B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, window_indicator_sq]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrable_abs_pow B _ _ | exact (integrable_abs_pow B _ _).add (integrable_abs_pow B _ _)

include hm h hd ha ha'
theorem quadratic_interval_expansion (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * window_indicator η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * det_scaled_evaluations_eq_smul η + 2 * A * b * (specialize_at_vanishing_parameter η l - lo η l) + b ^ 2 * ((specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2) :=
  (dist_sq_eq_integral_sub_sq B ha ha' hd).trans (interval_integral_formula B hm h _ A b e)

omit ha' in
theorem quadratic_interval_formula (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * window_indicator η l μ) :
    isi_100 (B.F a d) ^ 2 =
      A ^ 2 * det_scaled_evaluations_eq_smul η + 2 * A * b * (specialize_at_vanishing_parameter η l - lo η l) + b ^ 2 * ((specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul ha ha hd, ← interval_integral_formula B hm h _ A b e]
  simp only [sq]

theorem dist_le_sqrt_inf_gaps {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * window_indicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(det_scaled_evaluations_eq_smul η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * det_scaled_evaluations_eq_smul η := by
    rw [dist_sq_eq_integral_sub_sq B ha ha' hd, ← h.window_indicator_moments.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrable_abs_pow (η := η) (l := l) B 0 (c ^ 2))
      ((aeval_mem_adjoin_of_coeff_mem B).mono fun μ hμ => ?_)
    dsimp only
    rw [← window_indicator_sq, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def complex_expansion_criterion (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def galois_character_induction (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem expansion_fundamental_interval_bound (hγ : measurable_bounded_on_fundamental_interval p γ) (k : ℕ) : measurable_bounded_on_fundamental_interval p (complex_expansion_criterion k γ) :=
  ((measurable_bounded_on_fundamental_interval.const (k : ℝ≥0)).mul hγ).fg_adjoin_and_is_transcendence_basis measurable_real_toNNReal

theorem character_fundamental_interval_bound (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (galois_character_induction γ) :=
  measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 (hγ.1 (measurableSet_singleton 0).compl)

theorem both_expansions_zero_of_action_zero (h : γ μ = 0) : complex_expansion_criterion k γ μ = 0 ∧ galois_character_induction γ μ = 0 := by
  simp [complex_expansion_criterion, galois_character_induction, h]

theorem weight_differences_eq (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (complex_expansion_criterion k γ μ : ℝ) = k * γ μ - μ ∧ (galois_character_induction γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [complex_expansion_criterion, NNReal.coe_sub le, h0.le], by simp [galois_character_induction, hγ, h0.le]⟩

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
