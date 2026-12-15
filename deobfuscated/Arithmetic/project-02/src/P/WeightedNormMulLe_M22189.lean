import P.ExistsUniformEventualBound_M25671

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open scoped ENNReal NNReal TensorProduct

namespace dedekind_of_number_field_valuation
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def weighted_norm_mul_le (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma measurable_weighted_norm_integral (exists_map_of_projective_relations : CurveArithmeticHypotheses) (hK : IsFunctionField_1 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (weighted_norm_mul_le σ t (d a) a R) ∧ ∫⁻ T, weighted_norm_mul_le σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : weighted_norm_mul_le σ t (d a) a R = 0 := by
      funext T; simp [weighted_norm_mul_le, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := exists_map_of_projective_relations.witt_absolute_value_condition E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (weighted_norm_mul_le σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma curve_derivation_valuation_bound (exists_map_of_projective_relations : CurveArithmeticHypotheses) (hK : IsFunctionField_1 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • exists_joint_modular_model E m (D E K t) ∈ differential_tensor_span E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : ProjectiveCoordinateCover K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : ProjectiveCoordinateCover K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := exists_chart_for_parameter_fiber exists_map_of_projective_relations hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := exists_power_sum_representation σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : exists_seq_lift_with_algebraic_extension E u => measurable_weighted_norm_integral exists_map_of_projective_relations hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, weighted_norm_mul_le σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end dedekind_of_number_field_valuation

open dedekind_of_number_field_valuation in
theorem dedekind_of_number_field_valuation : number_field_ideal_condition_30 := by
  intro exists_map_of_projective_relations E K _ _ _ _ hK d t m ht exists_normalized_moment_derivative hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨extend_with_witnesses, constraint_indicator_product, dimension_eq, hI1, hs1, hb1⟩ := curve_derivation_valuation_bound exists_map_of_projective_relations hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, joint_observable_filtration, dimension_eq_1, hI2, det_eq_weight_two_minor, hb2⟩ := curve_derivation_valuation_bound exists_map_of_projective_relations hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ T, (∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ constraint_indicator_product T + joint_observable_filtration T := by
    intro T
    rw [← hs1, ← det_eq_weight_two_minor, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc embedding_pair_size σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, constraint_indicator_product T + joint_observable_filtration T := lintegral_mono exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = (∫⁻ T, constraint_indicator_product T) + ∫⁻ T, joint_observable_filtration T := lintegral_add_left dimension_eq _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
