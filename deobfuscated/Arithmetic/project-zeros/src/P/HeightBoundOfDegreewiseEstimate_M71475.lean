module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem RationalMatrixAlgebraConditions.mono {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : RationalMatrixAlgebraConditions c sc g) (hc : c' ≤ c) : RationalMatrixAlgebraConditions c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.log_terms_le_fractional_powers.2.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.cubic_splitting_bound
  exact ⟨FiniteMeasureScaleBounds.mono hc h.log_terms_le_fractional_powers, le_trans (pow_le_pow_right₀ h_mem_2083 hc) h.exi_138,
    le_trans (pow_le_pow_right₀ hG hc) h.bound_trans_eq, h.exists_small_power_specialization⟩

theorem scale_product_mono {C C' c c' r : ℕ} {ε : ℝ} (sc : RationalUltrascale) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_12429 : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 h_loc_12429 r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans h_loc_12429) r)

theorem weight_mul_pow_mono (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem scale_pow_mono_1 (sc : RationalUltrascale) {valuation_range : ℝ} (hR : 0 ≤ valuation_range) {a b : ℕ} (hab : a ≤ b) :
    valuation_range * sc.T ^ a ≤ valuation_range * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_thirtieth_power]) hab) hR

theorem CommonModulusApproximation_1.mono {C c C' c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl linear_approximation_filter : ℕ} (h : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (hC : C' ≤ C) (hc : c' ≤ c) :
    CommonModulusApproximation_1 C' c' sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.hundred_le_theta]
  refine { h with size_const_le_iterate := ?_, theta_pow_le_scale := ?_, eight_le_level := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.size_const_le_iterate
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.theta_pow_le_scale
  · exact le_trans (scale_product_mono sc h.ε_pos hC hc) h.eight_le_level

theorem error_bound_nonneg (sc : RationalUltrascale) (k : ℕ) : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k :=
  Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _

theorem neg_mul_error_bound_le_one (sc : RationalUltrascale) (k : ℕ) : prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.hundred_le_thirtieth_power]) (by linarith)

theorem neg_mul_error_bound_mono_1 (sc : RationalUltrascale) (k : ℕ) : prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ prime_power_residue_family_condition.neg_mul_error_bound sc (k + 1) := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_thirtieth_power])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : com_125.FlatUltrafilterModel} in
theorem Le.hei_100 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_le_5470 => (h.2 A X h_le_5470).trans hδ⟩

theorem RationalMatrixAlgebraConditions.one_le_beta_mul_scale {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : RationalMatrixAlgebraConditions c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.log_terms_le_fractional_powers.2.2.2.1) hT

theorem denominator_growth_condition.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : denominator_growth_condition K Q) (hK : K' ≤ K) :
    denominator_growth_condition K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem valuation_range_pow_le_of_le (sc : RationalUltrascale) {valuation_range q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : valuation_range * sc.T ^ b ≤ q) : valuation_range * sc.T ^ a ≤ q := by
  rcases le_total 0 valuation_range with hR | hR
  · exact le_trans (scale_pow_mono_1 sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.hundred_le_thirtieth_power]) a
    nlinarith

end ExtendedRiemannHypothesis_1.Filter
