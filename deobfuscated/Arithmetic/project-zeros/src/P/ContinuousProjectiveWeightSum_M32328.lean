module
public import P.FiltrationEstimateOfIndep_M47892

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime]

def projective_weight_sum_3 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem continuous_projective_weight_sum (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => (projective_weight_sum_2 N ω : ℝ) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  refine ⟨ε / (N.card + 1), by positivity, fun ω' h => ?_⟩
  rw [Real.dist_eq]
  have hc : (0 : ℝ) ≤ N.card := by positivity
  calc |(projective_weight_sum_2 N ω' : ℝ) - projective_weight_sum_2 N ω| ≤ ∑ v ∈ N, |(ω' v : ℝ) - ω v| := abs_weight_sum_sub_le N ω' ω
    _ ≤ ∑ _v ∈ N, ε / (N.card + 1) := Finset.sum_le_sum fun v _ => by
        have h' := (dist_le_pi_dist ω' ω v).trans_lt h
        rw [NNReal.dist_eq] at h'
        exact h'.le
    _ = N.card * (ε / (N.card + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem measurable_projective_weight_sum (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (projective_weight_sum_3 N d c) := by
  have hq : Measurable fun μ : ℝ => fun v => d v μ / μ.toNNReal :=
    Measurable.of_eval fun v => by exact (hd v).div measurable_real_toNNReal
  have hs : Measurable fun μ : ℝ => (projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) : ℝ) :=
    (continuous_projective_weight_sum N).measurable.comp hq
  have hsum : Measurable fun μ : ℝ => ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) :=
    Finset.measurable_sum _ fun v _ =>
      ((hd v).coe_nnreal_real.div_const 2).add (hc v).coe_nnreal_real
  unfold projective_weight_sum_3
  push_cast
  exact (measurable_const.mul (hsum.pow_const 2)).add
    (((measurable_real_toNNReal.coe_nnreal_real.mul hs).pow_const 2).div_const 2)

theorem projective_weight_sum_nonneg (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (μ : ℝ) : 0 ≤ projective_weight_sum_3 N d c μ := by
  unfold projective_weight_sum_3
  positivity

theorem projective_weight_sum_le {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    {D C μ : ℝ} (hμ : μ ∈ Set.Ico 1 (p : ℝ)) (hD : ∀ v ∈ N, (d v μ : ℝ) ≤ D)
    (hC : ∀ v ∈ N, (c v μ : ℝ) ≤ C) :
    projective_weight_sum_3 N d c μ ≤ 2 * (N.card * (D / 2 + C)) ^ 2 + (N.card * D) ^ 2 / 2 := by
  have hμ0 : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith [hμ.1]
  have h1 : ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) ≤ N.card * (D / 2 + C) := by
    have := Finset.sum_le_sum fun v wed_100 => add_le_add (div_le_div_of_nonneg_right (hD v wed_100) (by norm_num : (0:ℝ) ≤ 2)) (hC v wed_100)
    simpa [mul_add] using this
  have h2 : ((μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ N.card * D := by
    have h3 : μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) ≤ ∑ v ∈ N, d v μ := by
      calc μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal)
          ≤ μ.toNNReal * ∑ v ∈ N, d v μ / μ.toNNReal := by gcongr; exact projective_weight_sum_le_sum_1 N _
        _ = ∑ v ∈ N, d v μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hμ0
    calc ((μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ ∑ v ∈ N, (d v μ : ℝ) := by
          exact_mod_cast h3
      _ ≤ ∑ _v ∈ N, D := Finset.sum_le_sum hD
      _ = N.card * D := by simp
  unfold projective_weight_sum_3
  have h0 : 0 ≤ ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) := by positivity
  have h4 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 2
  linarith

theorem integrable_projective_weight_sum_1 {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (N : Finset (OnePoint (ZMod p)))
    {d c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hd : ∀ v, measurable_bounded_on_fundamental_interval p (d v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v)) :
    Integrable (projective_weight_sum_3 N d c) B.m := by
  choose DomainScaleBound h_le_2598 using fun v => (hd v).2
  choose has_scaled_derivative_denominators h_loc_4856 using fun v => (hc v).2
  refine Integrable.of_bound (measurable_projective_weight_sum N (fun v => (hd v).1) fun v => (hc v).1).aestronglyMeasurable
    (2 * (N.card * ((∑ v ∈ N, (DomainScaleBound v : ℝ)) / 2 + ∑ v ∈ N, (has_scaled_derivative_denominators v : ℝ))) ^ 2 +
      (N.card * ∑ v ∈ N, (DomainScaleBound v : ℝ)) ^ 2 / 2) ?_
  filter_upwards [aeval_mem_adjoin_of_coeff_mem B.measure_compl_ico_eq_zero] with μ hμ
  rw [Real.norm_of_nonneg (projective_weight_sum_nonneg N d c μ)]
  refine projective_weight_sum_le hμ (fun v wed_100 => ?_) (fun v wed_100 => ?_)
  · calc (d v μ : ℝ) ≤ DomainScaleBound v := by exact_mod_cast h_le_2598 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (DomainScaleBound v : ℝ) := Finset.single_le_sum (f := fun v => (DomainScaleBound v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) wed_100
  · calc (c v μ : ℝ) ≤ has_scaled_derivative_denominators v := by exact_mod_cast h_loc_4856 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (has_scaled_derivative_denominators v : ℝ) := Finset.single_le_sum (f := fun v => (has_scaled_derivative_denominators v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) wed_100

theorem weight_disjoint_support (N : Finset (OnePoint (ZMod p))) {γ : ℝ → ℝ≥0} {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω β : OnePoint (ZMod p) → ℝ≥0) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v μ, γ μ * d v μ = 0) (hc : ∀ v μ, γ μ * c v μ = 0) (μ : ℝ) :
    projective_weight_sum_3 N (fun v => ω v • γ + d v) (fun v => β v • γ + c v) μ =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (projective_weight_sum_2 N ω : ℝ) ^ 2 / 2) *
        (γ μ * γ μ : ℝ) + projective_weight_sum_3 N d c μ := by
  by_cases h : γ μ = 0
  · simp [projective_weight_sum_3, h]
  · have has_matrix_derivative_at_ratio : ∀ v, d v μ = 0 := fun v => (mul_eq_zero.1 (hd v μ)).resolve_left h
    have hc0 : ∀ v, c v μ = 0 := fun v => (mul_eq_zero.1 (hc v μ)).resolve_left h
    have h_loc_12657 : γ μ = μ.toNNReal := by
      rw [hI] at h ⊢
      by_cases hm : μ ∈ I
      · exact Set.indicator_of_mem hm _
      · exact absurd (Set.indicator_of_notMem hm _) h
    have hμ0 : μ.toNNReal ≠ 0 := h_loc_12657 ▸ h
    have e1 : (fun v => (ω v • γ + d v) μ / μ.toNNReal) = ω := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, has_matrix_derivative_at_ratio, add_zero, h_loc_12657]
      exact mul_div_cancel_right₀ _ hμ0
    have e2 : (fun v => d v μ / μ.toNNReal) = fun _ => 0 := by
      funext v
      simp [has_matrix_derivative_at_ratio]
    unfold projective_weight_sum_3
    rw [e1, e2, projective_weight_sum_zero_1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, has_matrix_derivative_at_ratio, hc0, add_zero, ← h_loc_12657]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring

end com_125.Cone.ContinuousPrimeMeasures
