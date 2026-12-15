import P.TranslatedThresholdFamily_M90764
import P.TendstoGramDetRe_M11816

set_option autoImplicit false
namespace ProjectiveVarieties_1.exponential_coordinate_list
open Filter Topology SmoothHypersurfaces_1 Matrix

theorem valuation_eval_degree_bound {Ψ W : ℂ → ℝ} {h : ℂ → ℂ} {κ κ' : ℝ} (s : local_growth_condition Ψ 0 κ) (a : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0)
    (e : ∀ᶠ t in 𝓝 0, Ψ t = ‖h t‖ ^ 2 * W t) (l : κ' ≤ κ) : local_growth_condition W 0 κ' := by
  obtain ⟨g, C, integral_projection_criterion, symmetric_shear_conjugation, hg⟩ := s
  have q : ∀ t, h t ≠ 0 → ∀ x, ‖h t‖ ^ 2 * Real.exp ((g t - 2 * (Complex.log (h t / h 0) + Real.log ‖h 0‖)).re + x) = Real.exp ((g t).re + x) := fun t n x => by
    rw [← Real.exp_log (norm_pos_iff.2 n), ← Real.exp_nat_mul, ← Real.exp_add, two_mul, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.log_re,
      Complex.ofReal_re, norm_div, Real.log_div (norm_ne_zero_iff.2 n) (norm_ne_zero_iff.2 h0)]
    congr 1
    push_cast
    ring
  refine ⟨fun t => g t - 2 * (Complex.log (h t / h 0) + Real.log ‖h 0‖), C, integral_projection_criterion.sub (analyticAt_const.mul ((a.div_const.clog (by
    rw [div_self h0]; exact Complex.one_mem_slitPlane)).add analyticAt_const)), ?_, ?_⟩
  · have := q 0 h0 0
    rw [add_zero, add_zero, symmetric_shear_conjugation, e.self_of_nhds] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) this
  · filter_upwards [hg, e, a.continuousAt.eventually_ne h0] with t h1 h2 h3
    refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 h3) 2)
    rw [add_sub_assoc, q t h3, ← h2]
    exact (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖t - 0‖])).trans h1

theorem localized_indicator_weight_sub_eq (gb : vector_family_size_laws_and_bound) (definable_of_prime_presentations : evaluation_derivative_linear_combination) : point_family_bound := by
  intro s N n d a b p c θ k A _ _ _ _ τ δ F m hF hτ li
  refine ⟨fun φ => (gb p _ _).2.1 (li φ), fun U Φ V o ana_103 hV => ?_⟩
  obtain ⟨pro_100, definable_eq⟩ := definable_of_prime_presentations s N n d a b p k A F U Φ hF o ana_103
  have t1 : ∀ y ∈ U, ∀ v, exists_rational_intertwiner_of_weight_vanishing d θ (fun y => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ y : A →+* ℂ) (exists_ratio_generators d F)) y v = ∑ i, (v ᵥ* V y) i • derivation_parameter d θ F (Φ y) (δ i) := fun y hy v => by
    rw [exists_rational_intertwiner_of_weight_vanishing, definable_eq p δ (v ᵥ* V y) y v fun x => ?_, map_sum]
    · exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    · conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, (hV y hy).2, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  generalize (fun y => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ y : A →+* ℂ) (exists_ratio_generators d F)) = G at pro_100 t1
  have t2 : ∀ y ∈ U, ∀ v, ∑ j, v j • exists_rational_intertwiner_of_weight_vanishing d θ G y (Pi.single j 1) = exists_rational_intertwiner_of_weight_vanishing d θ G y v := fun y hy v => by
    simp only [t1 y hy, single_one_vecMul, Finset.smul_sum, smul_smul]
    simp only [vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨h, ha, he⟩ : ∃ h : (Fin p → ℂ) → ℂ, AnalyticOnNhd ℂ h U ∧ ∀ y ∈ U, (V y).det = h y := by
    refine ⟨fun y => (of fun j i => fderiv ℂ (fun y' => Φ y' (τ i)) y (Pi.single j 1)).det, fun y hy => ?_, fun y hy => congrArg det (Matrix.ext fun j i => ?_)⟩
    · simp only [det_apply']
      exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (σ i) (1 : ℂ) : Fin p → ℂ)).analyticAt _).comp (ana_103 (τ i) y hy).fderiv)
    · simp [(hV y hy).2, hτ, apply_ite (Φ y)]
  have h0 : ∀ y ∈ U, h y ≠ 0 := fun y hy => he y hy ▸ (hV y hy).1
  have exists_witness_of_auxiliary_minor : ∀ y ∈ U, compact_chart_density_gluing d θ G y = ‖h y‖ ^ 2 * exists_bounded_degree_map d θ δ F (Φ y) := fun y hy => by
    rw [← he y hy, exists_bounded_degree_map, ← (gb p _ _).2.2.1, compact_chart_density_gluing]
    simp only [t1 y hy, single_one_vecMul]
    rfl
  have matrix_reduction_of_auxiliary_bounds := fun y hy i j => (m.cont p U G pro_100 (Pi.single i 1) (Pi.single j 1)).continuousAt (o.mem_nhds (x := y) hy)
  refine ⟨ContinuousOn.congr (f := fun y => compact_chart_density_gluing d θ G y / ‖h y‖ ^ 2) (fun y hy => ContinuousAt.continuousWithinAt (ContinuousAt.div (period_coordinate_list.tendsto_gram_det_re (matrix_reduction_of_auxiliary_bounds y hy))
    ((ha y hy).continuousAt.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y hy))))) fun y hy => ?_, fun y hy => ?_⟩
  · simp only [exists_witness_of_auxiliary_minor y hy, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y hy)))]
  obtain ⟨c', c0, hc⟩ := period_coordinate_list.low (matrix_reduction_of_auxiliary_bounds y hy) (Fintype.linearIndependent_iff.2 fun v e => congrFun (eq_zero_of_vecMul_eq_zero (hV y hy).1
    (funext (Fintype.linearIndependent_iff.1 (li (Φ y)) _ ((t1 y hy v).symm.trans ((t2 y hy v).symm.trans e))))))
  refine ⟨c * c', mul_pos m.pos c0, ?_⟩
  filter_upwards [hc, o.mem_nhds hy] with z h1 hz v
  have l : AnalyticAt ℂ (fun t : ℂ => z + t • v) 0 := by fun_prop
  have z0 : z + (0 : ℂ) • v ∈ U := by rwa [zero_smul, add_zero]
  refine valuation_eval_degree_bound (m.support p U G pro_100 z hz (by
    rw [exists_witness_of_auxiliary_minor z hz]; exact mul_pos (pow_pos (norm_pos_iff.2 (h0 z hz)) 2) ((gb p _ _).2.1 (li _))) v) (h := fun t => h (z + t • v))
    (AnalyticAt.comp (f := fun t : ℂ => z + t • v) (ha _ z0) l) (h0 _ z0) ((l.continuousAt.eventually (o.mem_nhds z0)).mono fun t ht => exists_witness_of_auxiliary_minor _ ht) ?_
  rw [mul_assoc, ← t2 z hz]
  exact mul_le_mul_of_nonneg_left (h1 v) m.pos.le

end ProjectiveVarieties_1.exponential_coordinate_list
