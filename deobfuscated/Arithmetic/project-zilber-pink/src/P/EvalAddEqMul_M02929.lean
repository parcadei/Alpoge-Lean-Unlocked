import Mathlib
import P.AdjointRelationOfLocalCoordinates_M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.GL.AnalyticContinuity_1

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

theorem eval_add_eq_mul (a b : ℂ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := by
  unfold eval_product_coeff_relation
  rw [mul_add, Complex.exp_add]

theorem product_coefficient_zero : eval_product_coeff_relation 0 = 1 := by
  simp [eval_product_coeff_relation]

theorem norm_q_param_1 (w : ℂ) : ‖eval_product_coeff_relation w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold eval_product_coeff_relation
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem analytic_at_linear_third_projection {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (wei_121 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) wei_121 := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt wei_121
  exact h

theorem linear_coeff_relation {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (wei_121 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => eval_product_coeff_relation (L w.2.2)) wei_121 := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) wei_121
  exact (analyticAt_const.mul (analytic_at_linear_third_projection L wei_121)).cexp'

theorem analytic_first_coordinate {r p N : ℕ} (i : Fin r)
    (wei_121 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) wei_121 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt wei_121
  exact h

theorem analytic_coordinate_projection {r p N : ℕ} (i : Fin p)
    (wei_121 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) wei_121 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt wei_121
  exact h

theorem finite_product_perturbation_bound (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def elimination_data_of_rationals {ℓ : ℕ} (h_loc_1633 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : HomogeneousEliminationData ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => eval_product_coeff_relation (h_loc_1633 m)
  κ := fun _ => κ'
  map_c_four_cube_ne_c_six_sq := fun _ _ => Complex.exp_ne_zero _
  tendsto_lambda_at_top := tendsto_const_nhds

def elimination_data_of_tendsto {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 IrreducibleChartCriterion (𝓝 qs)) : HomogeneousEliminationData ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  map_c_four_cube_ne_c_six_sq := fun _ _ => one_ne_zero
  tendsto_lambda_at_top := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem analytic_specialization_of_power_series {N ℓ : ℕ} (T : ℕ → ℝ) (hT : cross_ratios_in_subfield T) (S : UltrafilterSpecialization N ℓ) (hB : Base T S)
    (h_loc_1633 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : power_series_evaluation_condition S (fun m x => RationalMatrixFamilyBounds T m < (h_loc_1633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    specialization_growth_condition_2 T S (fun m x => φ (eval_product_coeff_relation (h_loc_1633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨elimination_data_of_rationals h_loc_1633 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * eval_product_coeff_relation (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, h_arg_3574⟩ := hB
    have exh_100 : Tendsto (fun m => Real.log (T m)) IrreducibleChartCriterion atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_arg_3574, hI,
      exh_100.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m weight_le hIm h_loc_4295
    intro x hx
    have pol_110 : 1 ≤ T m := hT.2 m
    have h_loc_18580 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_loc_18580.le _)]
    intro j
    simp only [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, elimination_data_of_rationals]
    rw [← eval_add_eq_mul, norm_q_param_1, Real.rpow_def_of_pos h_loc_18580, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (weight_le x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by linarith))
    have h_le_7039 : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_loc_23475 := hIm x hx
    rw [Complex.add_im, Complex.add_im] at h_loc_23475
    unfold RationalMatrixFamilyBounds at h_loc_23475
    exact finite_product_perturbation_bound _ _ _ _ _ _ (norm_nonneg _) h_le_7039 h_loc_4295 h_loc_23475
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * eval_product_coeff_relation (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((analytic_coordinate_projection 0 0).mul (linear_coeff_relation L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [HomogeneousEliminationData.arg, HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, elimination_data_of_rationals, one_mul]
      rw [eval_add_eq_mul, eval_add_eq_mul]
      ring_nf

theorem specialization_growth_of_norm_le_half {N ℓ : ℕ} (T : ℕ → ℝ) (hT : cross_ratios_in_subfield T) (S : UltrafilterSpecialization N ℓ)
    (h_loc_1633 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in IrreducibleChartCriterion, ‖eval_product_coeff_relation (h_loc_1633 m)‖ ≤ 1 / 2) :
    specialization_growth_condition_2 T S (fun m x => φ (eval_product_coeff_relation (h_loc_1633 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have exi_115 : ∀ᶠ m in IrreducibleChartCriterion, eval_product_coeff_relation (h_loc_1633 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => eval_product_coeff_relation (h_loc_1633 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr exi_115))
  have ht : Tendsto (fun m => eval_product_coeff_relation (h_loc_1633 m)) IrreducibleChartCriterion (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have h_mem_615 : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨elimination_data_of_tendsto (fun m => eval_product_coeff_relation (h_loc_1633 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * eval_product_coeff_relation (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h_loc_18580 : 0 < T m := by linarith [hT.2 m]
    show ‖(elimination_data_of_tendsto (fun m => eval_product_coeff_relation (h_loc_1633 m)) qs ht).exists_fixed_tripotent_of_idempotent m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_loc_18580.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * eval_product_coeff_relation (L w.2.2)) 0 = qs := by simp [product_coefficient_zero]
      exact AnalyticAt.comp_of_eq (hφ qs h_mem_615)
        ((analyticAt_const.add (analytic_first_coordinate 0 0)).mul (linear_coeff_relation L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [HomogeneousEliminationData.arg, elimination_data_of_tendsto, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [eval_add_eq_mul]

end

end AnalyticFieldExtensions_1.GL.AnalyticContinuity_1

namespace AnalyticFieldExtensions_1.GL

open AnalyticFieldExtensions_1.F

theorem analytic_metric_property : AnalyticFieldExtensions_1.GL.specialization_growth_of_cross_ratios := by
  intro N ℓ T hT S hB h_loc_1633 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact AnalyticContinuity_1.specialization_growth_of_norm_le_half T hT S h_loc_1633 L φ hφ hq
  · exact AnalyticContinuity_1.analytic_specialization_of_power_series T hT S hB h_loc_1633 L κ' φ hφ hI

end AnalyticFieldExtensions_1.GL
