import P.PowMulMemOfSpanMulLe_M04593
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem matrix_valuation_transfer : valuation_extension_comparison_1 := by
  intro ad h_arg_14089 cartan_sum_bracket_generators chart_linear_comp_eq_transition L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ transcendence_basis_scaled_option hA ψ hψ
  have scaled_det_eq_of_mem_span := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (transcendence_basis_scaled_option.2 ▸ hA) transcendence_basis_scaled_option.1
  have key : ψ = (-1 : ℝ) • fun β : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← PeriodPairCorrespondence.linear_independent_smul_generator hon he, ← transcendence_basis_scaled_option.2, finrank_span_eq_card transcendence_basis_scaled_option.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ Dua_100.pow_mul_mem_of_span_mul_le transcendence_basis_scaled_option i)
    have := hB.char
    have hu : measure_estimate_of_continuous_graph β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [coe_real_valuation, this]
    obtain ⟨-, p2, projection_eq_of_bracket_eq_zero⟩ := chart_linear_comp_eq_transition Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := projection_eq_of_bracket_eq_zero (measure_estimate_of_continuous_graph β.1)
    have h1 : valuation_constant (measure_estimate_of_continuous_graph β.1) (derivation_bound_of_polynomial_system Q e) (wt (measure_estimate_of_continuous_graph β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((cartan_sum_bracket_generators.local_derivation_defect Ω _ r' (measure_estimate_of_continuous_graph β.1) _ _ (valuation_absolute_value_nonarchimedean _) fun j => (projection_eq_of_bracket_eq_zero j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← transpose_mul_form_eq_form_mul (valuation_absolute_value_nonarchimedean _) hu a, coe_real_valuation, h_arg_14089 L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [witt_homogeneous_certificate.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((cartan_sum_bracket_generators.exists_complementary_rank_minor Ω _ r' (derivation_bound_of_polynomial_system Q e)).2 (measure_estimate_of_continuous_graph β.1) (wt (measure_estimate_of_continuous_graph β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := projection_eq_of_bracket_eq_zero j
      rw [hc]
      exact (measure_estimate_of_continuous_graph β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).log_derivative_eq_derivative_mul_inv_prod _ r' e _ hon]
    simp [eta_100, coe_real_valuation]
  rw [key, scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul _ _ d1, ← d2, transcendence_basis_scaled_option.2]
  exact ⟨scaled_det_eq_of_mem_span.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end w_arith.ValuedFieldExtensions_5.Data_1
