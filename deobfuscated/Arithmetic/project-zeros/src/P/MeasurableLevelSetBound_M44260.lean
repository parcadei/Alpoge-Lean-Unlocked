module

public import P.EvalValuationSubringCompatibility_M82553

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

theorem measurable_level_set_bound {norm_kronecker_eq_mul : ℝ≥0} (h_loc_9611 : 0 < norm_kronecker_eq_mul) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (h_loc_11555 : U ⊆ Set.Ioc b (norm_kronecker_eq_mul : ℝ)) (h_arg_4356 : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / norm_kronecker_eq_mul) = e ∧ 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (lie_bracket_eq_zero_of_ne : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P bounded_range_condition : ℝ) (h_le_7275 : 0 ≤ bounded_range_condition) :
    (norm_kronecker_eq_mul : ℝ) * P * (∫ μ in U, 1 / μ) + bounded_range_condition * norm_kronecker_eq_mul * (∫ μ in U, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ) ≤
      (∑ v, ((P + bounded_range_condition) / 2 * (∫ μ in U, (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - bounded_range_condition) / 2 * (∫ μ in U, (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (bounded_range_condition * (∫ μ in U, μ / μ)) := by
  classical
  have h_lt_325 : (0 : ℝ) < norm_kronecker_eq_mul := by exact_mod_cast h_loc_9611
  have dependent_of_height_axioms : ∀ v, 0 ≤ exists_bounded_projective_scaling v := fun v => by fin_cases v <;> norm_num [exists_bounded_projective_scaling, A]
  have h_loc_15410 : ∑ v, exists_bounded_projective_scaling v = 2 := by norm_num [exists_bounded_projective_scaling, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (h_loc_11555 hμ).1
  have hUI : U ⊆ Set.Icc b (norm_kronecker_eq_mul : ℝ) := fun μ hμ => ⟨(h_loc_11555 hμ).1.le, (h_loc_11555 hμ).2⟩
  have eva_108 : ∀ x ∈ Set.Icc b (norm_kronecker_eq_mul : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (norm_kronecker_eq_mul : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [localized_weight, Set.indicator_of_mem (h_arg_4356 hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (dependent_of_height_axioms v), Real.coe_toNNReal _ hk]
  have h_mem_588 : ∀ v, Set.EqOn (fun μ => (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [interval_weight, Set.indicator_of_mem (h_arg_4356 hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (dependent_of_height_axioms v), Real.coe_toNNReal _ hk]
  have h_loc_2606 : Set.EqOn (fun μ => ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ)
      (fun μ => (μ - ∑ v, |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ|) / norm_kronecker_eq_mul / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (norm_kronecker_eq_mul : ℝ) * (μ / norm_kronecker_eq_mul) = μ := by field_simp
    have hx : μ / norm_kronecker_eq_mul - ∑ v, |exists_bounded_projective_scaling v - (e v : ℝ) * (μ / norm_kronecker_eq_mul)| = (μ - ∑ v, |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ|) / norm_kronecker_eq_mul := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ = norm_kronecker_eq_mul * (exists_bounded_projective_scaling v - (e v : ℝ) * (μ / norm_kronecker_eq_mul)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos h_lt_325, eq_div_iff h_lt_325.ne']
      ring
    have ht : 0 < μ / norm_kronecker_eq_mul - ∑ v, |exists_bounded_projective_scaling v - (e v : ℝ) * (μ / norm_kronecker_eq_mul)| := by
      unfold ideal_tuple_condition at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ = (μ - ∑ v, |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ|) / norm_kronecker_eq_mul / 2 / μ
    unfold ideal_tuple_condition
    rw [h1, max_eq_right ht.le, hx]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ ∈ U, μ - ∑ v, |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) - max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ| ≤
        min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) - max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast lie_bracket_eq_zero_of_ne v) hμ0.le
      rcases le_total ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = norm_kronecker_eq_mul * exists_bounded_projective_scaling v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_mem_588 v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) + max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0 = norm_kronecker_eq_mul * exists_bounded_projective_scaling v := by
        rcases le_total ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) / μ + max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0 / μ = norm_kronecker_eq_mul * exists_bounded_projective_scaling v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact eva_108))
    · exact hint _ (by fun_prop (disch := exact eva_108))
  have h_loc_16862 : ∑ v, ((∫ μ in U, (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * norm_kronecker_eq_mul * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, h_loc_15410]
    ring
  have wed_100 : ∀ v, (∫ μ in U, (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) / μ - max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (h_mem_588 v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact eva_108))) (hint _ (by fun_prop (disch := exact eva_108)))).symm
  have hR : ∑ v, ((∫ μ in U, (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) - max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => wed_100 v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) / μ - max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v) ((e' v : ℝ) * μ) - max ((norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact eva_108))
  have hB : 2 * (norm_kronecker_eq_mul : ℝ) * (∫ μ in U, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (localized_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (interval_weight (norm_kronecker_eq_mul * (exists_bounded_projective_scaling v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU h_loc_2606, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact eva_108))) (hint _ (by fun_prop (disch := exact eva_108))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have h_ne_zero_465 : μ ≠ 0 := hμ0.ne'
      have h_loc_11483 : (norm_kronecker_eq_mul : ℝ) ≠ 0 := h_lt_325.ne'
      have heq : 2 * (norm_kronecker_eq_mul : ℝ) * ((μ - ∑ v, |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ|) / norm_kronecker_eq_mul / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (exists_ad_nilpotent_eigenvector_of_row_pairings μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact eva_108))
    · exact hint _ (by fun_prop (disch := exact eva_108))
  have alg : ∀ (sublattice_degree_inequalities field_absolute_value chart_minor_condition : ℝ) (action_mem_iff polynomial_level_ideal : Fin 3 → ℝ), ∑ v, (action_mem_iff v + polynomial_level_ideal v) = 2 * norm_kronecker_eq_mul * sublattice_degree_inequalities →
      2 * (norm_kronecker_eq_mul : ℝ) * chart_minor_condition + 2 * (δ : ℝ) * field_absolute_value ≤ ∑ v, (action_mem_iff v - polynomial_level_ideal v) →
      (norm_kronecker_eq_mul : ℝ) * P * sublattice_degree_inequalities + bounded_range_condition * norm_kronecker_eq_mul * chart_minor_condition ≤
        (∑ v, ((P + bounded_range_condition) / 2 * action_mem_iff v + (P - bounded_range_condition) / 2 * polynomial_level_ideal v)) - δ * (bounded_range_condition * field_absolute_value) := by
    intro sublattice_degree_inequalities field_absolute_value chart_minor_condition action_mem_iff polynomial_level_ideal h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_le_7275
    have h4 : P * ∑ v, (action_mem_iff v + polynomial_level_ideal v) = P * (2 * norm_kronecker_eq_mul * sublattice_degree_inequalities) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ h_loc_16862 hB


end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments
