import P.Space_M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousMeasure_5

open w_arith.Hyperbolic_1

theorem measure_preserving_circle_smul (n : ℕ) (a : Circle) :
    MeasurePreserving (fun u : Space_1 n => (a : ℂ) • u) volume volume := by
  have := measurePreserving_pi (fun _ : Fin n => (volume : Measure ℂ)) (fun _ => volume)
    (f := fun _ => rotation a) (fun _ => (rotation a).measurePreserving)
  rw [volume_pi]
  convert this using 1
  funext u i
  simp [rotation_apply]

theorem integral_ball_rotate_translate {n : ℕ} (W : Space_1 n → ℝ) (y : Space_1 n) (r : ℝ) (a : Circle) :
    ∫ u in ball (0 : Space_1 n) r, W (y + (a : ℂ) • u) = ∫ z in ball y r, W z := by
  have ha : (a : ℂ) ≠ 0 := Circle.coe_ne_zero a
  let T : Space_1 n ≃ₜ Space_1 n := (Homeomorph.smulOfNeZero (a : ℂ) ha).trans (Homeomorph.addLeft y)
  have hT : (T : Space_1 n → Space_1 n) = fun u => y + (a : ℂ) • u := by
    funext u; simp [T]
  have hmp : MeasurePreserving (fun u : Space_1 n => y + (a : ℂ) • u) volume volume :=
    (measurePreserving_add_left volume y).comp (measure_preserving_circle_smul n a)
  have h_loc_6245 : MeasurableEmbedding (fun u : Space_1 n => y + (a : ℂ) • u) := by
    rw [← hT]; exact T.measurableEmbedding
  have hpre : (fun u : Space_1 n => y + (a : ℂ) • u) ⁻¹' ball y r = ball (0 : Space_1 n) r := by
    ext u
    simp [dist_eq_norm, norm_smul]
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb h_loc_6245 W (ball y r)

theorem ball_submean_inequality {n : ℕ} {Ω : Set (Space_1 n)} {W : Space_1 n → ℝ} {y : Space_1 n} {r : ℝ}
    (hr : 0 < r) (hW : admissible_weight_1 Ω W) (hc : ContinuousOn W (closedBall y r)) (h_mem_2487 : closedBall y r ⊆ Ω) :
    W y * volume.real (ball (0 : Space_1 n) r) ≤ ∫ z in ball y r, W z := by
  set B := ball (0 : Space_1 n) r with hB
  set I := ∫ z in ball y r, W z with hI
  obtain ⟨M, hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hc
  let F : Space_1 n × ℝ → ℝ := fun p => W (y + circleMap 0 1 p.2 • p.1)
  have hmem : ∀ u ∈ closedBall (0 : Space_1 n) r, ∀ θ : ℝ, y + circleMap 0 1 θ • u ∈ closedBall y r := by
    intro u hu θ
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul] at hu ⊢
    simpa [norm_circleMap_zero] using hu
  have hFc : ContinuousOn F (closedBall (0 : Space_1 n) r ×ˢ univ) := by
    refine hc.comp ?_ ?_
    · fun_prop
    · rintro ⟨u, θ⟩ ⟨hu, -⟩
      exact hmem u hu θ
  have h_ne_zero_193 : ∀ p ∈ closedBall (0 : Space_1 n) r ×ˢ (univ : Set ℝ), ‖F p‖ ≤ M :=
    fun p hp => hM _ (hmem p.1 hp.1 p.2)
  have h_measurable_18 : MeasurableSet B := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have h_mem_1399 : Integrable F ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    refine Integrable.of_bound ?_ M ?_
    · rw [Measure.prod_restrict]
      refine (hFc.mono ?_).aestronglyMeasurable (h_measurable_18.prod measurableSet_Ioc)
      exact prod_mono ball_subset_closedBall (subset_univ _)
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (h_measurable_18.prod measurableSet_Ioc)).2 (Eventually.of_forall ?_)
      rintro ⟨u, θ⟩ ⟨hu, -⟩
      exact h_ne_zero_193 _ ⟨ball_subset_closedBall hu, mem_univ _⟩
  have hinner : ∀ θ : ℝ, ∫ u in B, F (u, θ) = I := by
    intro θ
    have : circleMap 0 1 θ = ((Circle.exp θ : Circle) : ℂ) := by simp [circleMap, Circle.coe_exp]
    simp only [F, this]
    exact integral_ball_rotate_translate W y r _
  have h_loc_3284 : ∀ u, Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (u, θ) := by
    intro u
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  have h_mem_879 : Integrable (fun u => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (u, θ)) (volume.restrict B) :=
    h_mem_1399.integral_prod_left
  have hswap : ∫ u in B, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (u, θ) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫ u in B, F (u, θ) :=
    integral_integral_swap (f := fun u θ => F (u, θ)) h_mem_1399
  have h_loc_3471 : ∫ u in B, Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 = I := by
    simp_rw [h_loc_3284]
    rw [integral_const_mul, hswap]
    simp_rw [hinner]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul]
    field_simp
    ring
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ B, W y ≤ Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 := by
    intro u hu
    refine hW.2 y u fun ζ hζ => h_mem_2487 ?_
    rw [hB, mem_ball, dist_zero_right] at hu
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, sub_zero] at hζ ⊢
    nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hle : ∫ u in B, W y ≤ ∫ u in B, Real.circleAverage (fun ζ => W (y + ζ • u)) 0 1 := by
    refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) ?_ h_measurable_18 exists_ad_nilpotent_eigenvector_of_row_pairings
    simp_rw [h_loc_3284]
    exact h_mem_879.const_mul _
  rw [h_loc_3471, setIntegral_const, smul_eq_mul] at hle
  linarith

end w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousMeasure_5
