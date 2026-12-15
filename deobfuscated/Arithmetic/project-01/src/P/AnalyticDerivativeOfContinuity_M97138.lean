import P.IsIntegralOfPrimeLocalTests_M62199
import P.ExistsRescaledParameterBounds_M27255

noncomputable section
open Filter Topology Complex MeasureTheory
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_derivative_of_continuity_1 : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws → continuous_derivative_condition_3 → analytic_derivative_condition_3 := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := d1 n Z
  obtain ⟨-, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, polynomial_bound_of_joint_filtration, -⟩ := l.G2 n V G
  have sσ := integral_base_of_positive_level (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.period_function_space n).2.1 _ (Z.pos x)
  have symmetric_shear_conjugation : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have aeval_eq_zero_iff_of_prime_relation : ∀ (u v : Z.M → V) (c : AnalyticLocalSection n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => polynomial_bound_of_joint_filtration _ _ _
  have continuous_dbar_norm_sq_sum : ∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (integer_ring_criterion_of_saturation c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (local_section_transform_3 Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((matrix_submodule_bound_combined c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have evr_100 : ContinuousAt (fun z => (trdeg_of_independent_coordinate_polynomials c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have blm_100 : ContinuousAt (fun z => (local_section_transform_3 Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (evr_100.mul blm_100).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z map_zeta_ratio_inv_action determinant_product_equations_of_fintype
    have e := (integer_ring_criterion_of_saturation c c' s (c1 c' h).1 _ ⟨c.map_target map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩).2.2.1
    rw [c.right_inv map_zeta_ratio_inv_action] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (trdeg_of_independent_coordinate_polynomials c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (trdeg_of_independent_coordinate_polynomials c c' z).det * (pull _ _).det.re = _
    rw [(((l.period_function_space n).1 _ ((c1 c' h).2 _ (c'.map_source determinant_product_equations_of_fintype)).1).2.2.2.2.2 _).2.2.1, c'.left_inv determinant_product_equations_of_fintype, re_ofReal_mul, e']
    ring
  refine ⟨fun u v exists_injective_matrix_extension sum_mul_map_sub_sum => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := exists_injective_matrix_extension x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u exists_injective_matrix_extension).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v sum_mul_map_sub_sum).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (continuous_dbar_norm_sq_sum c s _ m')) (ofReal_ne_zero.2 (mul_pos (curve_point_vanishing_of_fiber_hypotheses c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z map_zeta_ratio_inv_action
      rw [Function.comp_apply, aeval_eq_zero_iff_of_prime_relation, c.left_inv map_zeta_ratio_inv_action, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (curve_point_vanishing_of_fiber_hypotheses c s _ (c.map_source map_zeta_ratio_inv_action)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [aeval_eq_zero_iff_of_prime_relation, mul_assoc, mul_div_cancel₀ _ (symmetric_shear_conjugation _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.section_operator_1 (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, aeval_eq_zero_iff_of_prime_relation, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := NormContinuity_2.power_series_map_of_derivations G.q k (S := G.section_operator_1 (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (continuous_dbar_norm_sq_sum c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (curve_point_vanishing_of_fiber_hypotheses c s y (sub m)).2.2 (gp _).1) fun y m r tendsto_inv_pow_at_top_zero => by
      have a : G.rep (fun _ : Z.M => G.Γ (section_linearization c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (section_linearization c y)) r = r
        rw [← g2, (curve_point_vanishing_of_fiber_hypotheses c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (section_linearization c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (curve_point_vanishing_of_fiber_hypotheses c s y (sub m)).2.2 ((l.bounded_integral_relation_of_rational n V G _ (Z.pos _)).2.2.1 _ fun z => tendsto_inv_pow_at_top_zero (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (curve_point_vanishing_of_fiber_hypotheses c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end ProjectiveVarieties_1.centralizes_rational_vector
