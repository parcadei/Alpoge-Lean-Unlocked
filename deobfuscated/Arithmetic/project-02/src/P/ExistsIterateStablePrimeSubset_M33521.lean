import P.ExistsGeometricBoundOfGenerators_M46347

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem exists_iterate_stable_prime_subset (k : NormalLevelSubgroup) (no : finite_support_field_condition) (exists_integral_regular_representation : translated_coordinate_eq_neg_trace_term) (lc : trace_linear_form_bound) (fb : lower_bound_of_linear_form_bounds) (ce : prime_power_window_absolute_value_bound) (exists_rational_intertwiner_of_weight_vanishing : wronskian_bound_nonneg_and_le_iff)
    (ta : Tangent_1) (norm_sq_mul_pow_le_sum_of_squares : local_height_bound_1) (exists_witness_of_auxiliary_minor : valued_extension_condition_1) : TranslatedThresholdFamily := by
  intro S Ω F _ _ _ _ D hD L _ _ t J n' p hB hn htan hs
  have hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F := hD.prime_matrix_condition_of_siegel_geometry ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := exists_integral_regular_representation Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := norm_sq_mul_pow_le_sum_of_squares L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.mem_level_three_of_related ≤ mul_volume_ball_le_lintegral_of_circle_average fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.height_constant J (measure_estimate_of_continuous_graph β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : exi_114 D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * exi_114 D.X D.b (D.u a) η := by
        simp only [exi_114, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system (measure_estimate_of_continuous_graph β.1) D.exists_exponential_counting_parameters.b D.exists_exponential_counting_parameters.u S.r) (⨅ ν, D.exists_exponential_counting_parameters.exponent_coordinate_weight J (measure_estimate_of_continuous_graph β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.prime_matrix_condition_of_siegel_geometry] at this
        rw [FiniteScaleParameters.height_constant, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨⟨ν, κ⟩, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.exists_exponential_counting_parameters.exponent_coordinate_weight J (measure_estimate_of_continuous_graph β.1) ν)
        have := hB.char
        have hu : measure_estimate_of_continuous_graph β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [coe_real_valuation, this]
        obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := ce S Ω F D hD (measure_estimate_of_continuous_graph β.1) (valuation_absolute_value_nonarchimedean _) hu ν κ.ν
        obtain ⟨t1, t2⟩ := exists_rational_intertwiner_of_weight_vanishing S Ω F D hD (measure_estimate_of_continuous_graph β.1) ν κ.ν κ.m
        rw [FiniteScaleParameters.height_constant, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.prime_matrix_condition_of_siegel_geometry S.r J κ D.u ξ (D.G ν) (D.q ν) _ _
          (add_nonneg c1 t1) c2 hξ (curve_point_vanishing_of_fiber_hypotheses _ (le_add_of_nonneg_right t1))
          ((t2 _ (add_nonneg c1 t1)).mp (le_add_of_nonneg_left c1))
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := exists_witness_of_auxiliary_minor L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.exists_integral_tuple_of_valuation_bound.2.1) (hC ▸ hD.eq_zero_of_grid_vanishing.2.1) (hC ▸ hD.basis.1) (k.reindex_witness_function L Ω F t hB hg C _ hm).1
    (fun β => D.exists_exponential_counting_parameters.compact_chart_density_gluing (measure_estimate_of_continuous_graph β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := no L Ω F t hB hg C
  obtain ⟨tez_100, twm_100⟩ := exists_witness_of_auxiliary_minor L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.exists_integral_tuple_of_valuation_bound.2.2) (hC ▸ hD.eq_zero_of_grid_vanishing.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.exists_exponential_counting_parameters.coefficient_bound_1 (measure_estimate_of_continuous_graph β.1)) fun β => by rw [hC]; rfl
  have mu := (k.intermediate_valuation_condition_26 L Ω F t hB hg C).2.2 _ hm
  have scaled_det_eq_of_mem_span := k.valuation_group_data.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : Isn_100 (x • fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.height_constant J (measure_estimate_of_continuous_graph β.1)) := scaled_det_eq_of_mem_span.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : Isn_100 ((-1 : ℝ) • fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.coefficient_bound_1 (measure_estimate_of_continuous_graph β.1)) :=
    scaled_det_eq_of_mem_span.map₂ (fun a _ => -1 * a) _ _ (by simp) tez_100 tez_100
  have mul_vec_eq_zero_of_det_ne_zero : Isn_100 ((x • fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.height_constant J (measure_estimate_of_continuous_graph β.1)) + fun β => D.exists_exponential_counting_parameters.compact_chart_density_gluing (measure_estimate_of_continuous_graph β.1)) :=
    scaled_det_eq_of_mem_span.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.absolute_height_constant J (measure_estimate_of_continuous_graph β.1)) = ((x • fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.height_constant J (measure_estimate_of_continuous_graph β.1)) +
      fun β => D.exists_exponential_counting_parameters.compact_chart_density_gluing (measure_estimate_of_continuous_graph β.1)) + (-1 : ℝ) • fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.coefficient_bound_1 (measure_estimate_of_continuous_graph β.1) := by
    funext β
    simp only [FiniteScaleParameters.absolute_height_constant, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, scaled_det_eq_of_mem_span.valuation_extension_condition_77.add _ _ mul_vec_eq_zero_of_det_ne_zero s2, scaled_det_eq_of_mem_span.valuation_extension_condition_77.add _ _ s1 v1, scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul _ _ hs, scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul _ _ tez_100, v2, twm_100, mu,
    Nat.cast_one, power_growth_estimate_of_le_pow]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
