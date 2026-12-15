import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ContDiffAtStar_M69410
import P.ExistsAnalyticInverseAdd_M67022
import P.HyperbolicBoundNonneg_M86756
import P.ConjugateDualListCriterion_M02172

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace w_arith.Hyperbolic_1

private theorem continuous_on_directional_eval {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => exists_real_invertible_intertwiner f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold exists_real_invertible_intertwiner
  fun_prop

private theorem continuous_on_directional_derivative_1 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => directional_derivative f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold directional_derivative
  fun_prop

private theorem continuous_on_weight_pairing {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => mem_weight_subgroup_of_block_diagonal f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold mem_weight_subgroup_of_block_diagonal
  fun_prop

private theorem analytic_on_nhd_of_real {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem integrable_on_unit_ball_1 {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem continuous_on_radical_certificate {N : ℕ} {X : ℂ → Space_1 N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => exists_bounded_radical_certificate (X z)) s := by
  unfold exists_bounded_radical_certificate
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem radical_bound_pos_of_unit {N : ℕ} {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  unfold exists_bounded_radical_certificate
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem continuous_on_fiber_integral_sum {N : ℕ} {X V : ℂ → Space_1 N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (h_loc_24386 : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => measurable_fiber_integral_sum (X z) (V z)) s := by
  have h1 := continuous_on_radical_certificate hX
  have h2 := continuous_on_radical_certificate hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold measurable_fiber_integral_sum
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < exists_bounded_radical_certificate (X z) := by
    unfold exists_bounded_radical_certificate
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h_loc_24386 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem uniform_analytic_comparison : uniform_comparison_condition_1 := by
  intro hL hG hR h_loc_3728 N T
  obtain ⟨C, hC⟩ := uniform_comparison_condition_1.AnalyticDifferential_2.normalized_pairing_energy_bound N T
  refine ⟨4 * C, ?_⟩
  intro X V A h_le_6741 h_le_2148 h_loc_732 hS
  have hX := h_le_6741.1
  have hV := h_le_2148.1
  have h_loc_24386 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := h_loc_732 z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t) with h_loc_20177
  obtain ⟨h_arg_11540, h_mem_281, h_analytic_51⟩ := uniform_comparison_condition_1.AnalyticDifferential_2.normalized_pairing_real_analytic hX hV h_loc_24386
  obtain ⟨a, b, ha, hb, hab⟩ := h_loc_3728 P (fun z hz => h_arg_11540 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (h_arg_11540 z hz).contDiffAt
  have hB := uniform_comparison_condition_1.AnalyticDerivatives_4.analytic_boundary_decomposition hG P a b hPc ha hb hab
  obtain ⟨integral_finset, finite_group_eq⟩ := hC X V h_le_6741 h_le_2148 h_loc_732
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have h_loc_1223 := continuous_on_directional_eval h_arg_11540
  have h_loc_963 := continuous_on_directional_derivative_1 h_arg_11540
  have ist_101 : IntegrableOn (fun z => ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    integrable_on_unit_ball_1 (by fun_prop)
  have ite_102 : IntegrableOn (fun z => ‖directional_derivative P z 1‖ ^ 2) (ball (0 : ℂ) 1) := integrable_on_unit_ball_1 (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖exists_real_invertible_intertwiner P z 1‖ ^ 2 + 2 * ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (integrable_on_unit_ball_1 (by fun_prop)) (integrable_on_unit_ball_1 (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (exists_real_invertible_intertwiner P z 1) (exists_real_invertible_intertwiner P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (exists_real_invertible_intertwiner P z 1),
            norm_nonneg (exists_real_invertible_intertwiner P z 1 - deriv a z), sq_nonneg (‖exists_real_invertible_intertwiner P z 1‖ - ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((integrable_on_unit_ball_1 (by fun_prop)).const_mul 2) (ist_101.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner P z 1‖ ^ 2 ≤ C := integral_finset
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖directional_derivative P z 1‖ ^ 2 ≤ C := finite_group_eq
          linarith
  · set F : ℂ → ℝ := fun t => measurable_fiber_integral_sum (X t) (V t) with h_loc_13165
    set e : ℂ → ℝ := fun z => measurable_fiber_integral_sum (X z) (deriv X z) with h_arg_11472
    have h_loc_8274 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have h_cont_87 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := continuous_on_fiber_integral_sum h_loc_8274 h_cont_87 h_loc_24386
    have cF : ContinuousOn F (closedBall 0 1) := continuous_on_fiber_integral_sum h_loc_8274 hV.continuousOn h_loc_24386
    have ite_101 : IntegrableOn (fun z => mem_weight_subgroup_of_block_diagonal F z 1) (ball (0 : ℂ) 1) := integrable_on_unit_ball_1 (continuous_on_weight_pairing h_mem_281)
    have integer_ring_criterion_of_saturation := continuous_on_directional_eval (analytic_on_nhd_of_real h_mem_281)
    have curve_point_bound_of_auxiliary_bounds := continuous_on_directional_derivative_1 (analytic_on_nhd_of_real h_analytic_51)
    have fou_104 : IntegrableOn (fun z => 2 * (exists_real_invertible_intertwiner (fun t => (F t : ℂ)) z 1 *
        directional_derivative (fun t => (Real.log (exists_bounded_radical_certificate (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      integrable_on_unit_ball_1 (by fun_prop)
    have key : variation_norm X V a = ∫ z in ball (0 : ℂ) 1, (‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2 + mem_weight_subgroup_of_block_diagonal F z 1 +
        ‖directional_derivative P z 1‖ ^ 2 + 2 * (exists_real_invertible_intertwiner (fun t => (F t : ℂ)) z 1 *
          directional_derivative (fun t => (Real.log (exists_bounded_radical_certificate (X t)) : ℂ)) z 1).re) := by
      unfold variation_norm
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact uniform_comparison_condition_1.ComplexFrechetDerivatives.fiber_integral_derivative X V a z (hX z hz') (hV z hz') (h_loc_24386 z hz')
    have s1 := integral_add ((ist_101.add ite_101).add ite_102) fou_104
    have s2 := integral_add (ist_101.add ite_101) ite_102
    have mul_vec_eq_zero_of_det_ne_zero := integral_add ist_101 ite_101
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖directional_derivative P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on ite_102 (integrable_on_unit_ball_1 (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (uniform_comparison_condition_1.ComplexFrechetDerivatives.fiber_integral_product_identity X V z (hX z hz') (hV z hz') (h_loc_24386 z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (exists_real_invertible_intertwiner (fun t => (F t : ℂ)) z 1 *
        directional_derivative (fun t => (Real.log (exists_bounded_radical_certificate (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      uniform_comparison_condition_1.AnalyticFrechetDerivative.analytic_disk_boundary_estimate hL hG hR X V A hX hV h_loc_24386 hS
    have h_loc_6630 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (h_loc_24386 1 (sphere_subset_closedBall h_loc_6630))).2 (V 1)).2.1
      (hS 1 h_loc_6630).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ lattice_weight_sum X := by
      refine setIntegral_mono_on (integrable_on_unit_ball_1 ce) (integrable_on_unit_ball_1 (ContinuousOn.div (continuous_on_radical_certificate h_cont_87) (continuous_on_radical_certificate h_loc_8274)
        fun z hz => (radical_bound_pos_of_unit (h_loc_24386 z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (h_loc_24386 z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have h_loc_3018 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end w_arith.Hyperbolic_1
