import P.ModelLiftingPrinciples_M40020
import P.ExistsSmoothFormOnDisjointBalls_M82981
import P.FormComponentEqCircleIntegral_M48475

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.PolynomialLinearAlgebra_1.Order

private theorem integral_punctured_ball {f : ℂ → ℝ} (S : Finset ℂ) (r : ℂ → ℝ) {R : ℝ}
    (hf : IntegrableOn f (ball 0 R)) (hsub : ∀ b ∈ S, ball b (r b) ⊆ ball 0 R)
    (hdisj : ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → Disjoint (ball b (r b)) (ball b' (r b'))) :
    ∫ t in ball 0 R, f t = (∫ t in ball 0 R \ ⋃ b ∈ S, ball b (r b), f t) + ∑ b ∈ S, ∫ t in ball b (r b), f t := by
  have hU : (⋃ b ∈ S, ball b (r b)) ⊆ ball 0 R := iUnion₂_subset hsub
  have h_loc_6669 : MeasurableSet (⋃ b ∈ S, ball b (r b)) := Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball
  conv_lhs => rw [← sdiff_union_of_subset hU]
  rw [setIntegral_union disjoint_sdiff_left h_loc_6669 (hf.mono_set sdiff_subset) (hf.mono_set hU),
    integral_biUnion_finset S (fun _ _ => measurableSet_ball)
      (fun b hb b' hb' eva_108 => hdisj b hb b' hb' (Ne.symm eva_108)) (fun b hb => hf.mono_set (hsub b hb))]

private theorem circle_integral_inversion (a : ℂ → ℂ →L[ℝ] ℝ) (r : ℝ) :
    window_bound_of_iterated_jump (fun t => a t) none r =
      -∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap 0 r⁻¹ θ) (deriv (circleMap 0 r⁻¹) θ) := by
  have h_loc_3526 : circle_phase_recursion none r = fun θ => circleMap 0 r⁻¹ (-θ) := by
    funext θ
    simp only [circle_phase_recursion, Option.elim, circleMap, zero_add, ofReal_inv, ofReal_neg, neg_mul, Complex.exp_neg, mul_inv]
  have hper : Function.Periodic (fun θ => a (circleMap 0 r⁻¹ θ) (deriv (circleMap 0 r⁻¹) θ)) (2 * Real.pi) := by
    intro θ
    simp only [deriv_circleMap, periodic_circleMap 0 r⁻¹ θ]
  unfold window_bound_of_iterated_jump
  rw [h_loc_3526]
  simp only [deriv_comp_neg, map_neg]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun θ => a (circleMap 0 r⁻¹ θ) (deriv (circleMap 0 r⁻¹) θ))]
  congr 1
  have h := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add, neg_zero] at h ⊢
  exact h

theorem continuous_measure_property_1 : growth_condition_9 := by
  intro exists_bihomogeneous_coordinates S a r ha hr hS
  set R := (r none)⁻¹ with hR
  have hlo_118 : 0 < R := inv_pos.2 (hr none)
  obtain ⟨a', ha', heq⟩ := FinsetFilter_1.exists_smooth_form_on_disjoint_balls S a (fun b => r (some b)) ha (fun b _ => hr b)
    (fun b hb b' hb' eva_108 => (hS b hb).2 b' hb' eva_108)
  set D := ball (0 : ℂ) R \ ⋃ b ∈ S, ball b (r b)
  have hout : ∀ t ∈ D, ∀ b ∈ S, r b ≤ ‖t - b‖ := by
    intro t ht b hb
    have := ht.2
    simp only [mem_iUnion, not_exists, mem_ball, dist_eq_norm] at this
    exact not_lt.1 (this b hb)
  have h_loc_17973 : ∀ t ∈ D, form_component a' t = form_component a t := by
    intro t ht
    simp only [form_component, (heq t (hout t ht)).fderiv_eq]
  have hcont : Continuous (form_component a') := by
    have h := ha'.continuous_fderiv one_ne_zero
    unfold form_component
    fun_prop
  have hint' : IntegrableOn (form_component a') (ball 0 R) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h_loc_21879 : MeasurableSet D := measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have h_integrable_61 : IntegrableOn (form_component a) D :=
    (hint'.mono_set sdiff_subset).congr_fun (fun t ht => h_loc_17973 t ht) h_loc_21879
  refine ⟨h_integrable_61, ?_⟩
  have hsub : ∀ b ∈ S, ball b (r b) ⊆ ball 0 R := by
    intro b hb t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [sub_zero]
    calc ‖t‖ = ‖(t - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖t - b‖ + ‖b‖ := norm_add_le _ _
      _ < r b + ‖b‖ := by linarith
      _ < R := by linarith [(hS b hb).1]
  have hdisj : ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → Disjoint (ball b (r b)) (ball b' (r b')) := by
    intro b hb b' hb' eva_108
    refine ball_disjoint_ball ?_
    rw [dist_comm, dist_eq_norm]
    exact ((hS b hb).2 b' hb' eva_108).le
  have hsplit := integral_punctured_ball (f := form_component a') S (fun b => r b) hint' hsub hdisj
  rw [SmoothComplexMap.form_component_eq_circle_integral exists_bihomogeneous_coordinates.bound_index.green ha' 0 hlo_118] at hsplit
  have hball : ∀ b ∈ S, ∫ t in ball b (r b), form_component a' t =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap b (r b) θ) (deriv (circleMap b (r b)) θ) := by
    intro b hb
    rw [SmoothComplexMap.form_component_eq_circle_integral exists_bihomogeneous_coordinates.bound_index.green ha' b (hr b)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := (heq (circleMap b (r b) θ) ?_).eq_of_nhds
    · rw [h]
    intro b' hb'
    have hn : ‖circleMap b (r b) θ - b‖ = r b := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (hr b)]
    by_cases h_ne_zero_1195 : b' = b
    · subst h_ne_zero_1195; exact hn.ge
    · have h1 := (hS b hb).2 b' hb' h_ne_zero_1195
      have h2 : ‖b' - b‖ ≤ ‖circleMap b (r b) θ - b'‖ + ‖circleMap b (r b) θ - b‖ := by
        calc ‖b' - b‖ = ‖(circleMap b (r b) θ - b) - (circleMap b (r b) θ - b')‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
      linarith
  have h_loc_7467 : ∫ θ in (0 : ℝ)..2 * Real.pi, a' (circleMap 0 R θ) (deriv (circleMap 0 R) θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap 0 R θ) (deriv (circleMap 0 R) θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := (heq (circleMap 0 R θ) ?_).eq_of_nhds
    · rw [h]
    intro b hb
    have hn : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hlo_118]
    have h2 : ‖circleMap 0 R θ‖ ≤ ‖circleMap 0 R θ - b‖ + ‖b‖ := by
      calc ‖circleMap 0 R θ‖ = ‖(circleMap 0 R θ - b) + b‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [(hS b hb).1]
  rw [Finset.sum_congr rfl hball, h_loc_7467] at hsplit
  rw [Finset.sum_insertNone, circle_integral_inversion, neg_add, neg_neg, ← hR]
  rw [setIntegral_congr_fun h_loc_21879 (fun t ht => (h_loc_17973 t ht).symm)]
  have hsome : ∀ b ∈ S, window_bound_of_iterated_jump (fun t => a t) (some b) (r (some b)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap b (r b) θ) (deriv (circleMap b (r b)) θ) := fun b _ => rfl
  rw [Finset.sum_congr rfl hsome]
  change _ = (∫ t in D, form_component a' t) + _ at hsplit
  linarith

end w_arith.PolynomialLinearAlgebra_1.Order
