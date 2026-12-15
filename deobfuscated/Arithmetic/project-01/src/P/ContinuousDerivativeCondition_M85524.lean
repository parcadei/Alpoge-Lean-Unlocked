import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.LintegralFinCons_M50921
import P.AnalyticSliceOnBall_M15255
import P.ExistsBranchedFibersAndPullback_M79275
import P.ContDiffRadicalCertificate_M05146

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

open MeasureTopology HolomorphicSlices DifferentiableContinuityOn AnalyticCoordinateMaps

variable {n : ℕ}

private lemma vector_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma torsion_criterion_pos (Z : SeparatingFormFamily n) (a : ℕ) {ξ : Space_1 n} (h : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0) :
    0 < Z.field_tower_derivation_property_of_uniformity a ξ := by
  have h2 : 0 < 2 + exists_bounded_radical_certificate ξ := by have := vector_bound_nonneg ξ; linarith
  exact pow_pos (div_pos (norm_pos_iff.mpr h) (pow_pos h2 a)) a

private lemma exists_pos_lower_bound_on_compact (Z : SeparatingFormFamily n) (a : ℕ) {K : Set (Space_1 n)} (hK : IsCompact K)
    (hd : ∀ ξ ∈ K, MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0) : ∃ γ > 0, ∀ ξ ∈ K, γ ≤ Z.field_tower_derivation_property_of_uniformity a ξ := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · exact ⟨1, one_pos, by simp⟩
  have h2 : Continuous fun ξ : Space_1 n => 2 + exists_bounded_radical_certificate ξ := by unfold exists_bounded_radical_certificate; fun_prop
  have hc : ContinuousOn (Z.field_tower_derivation_property_of_uniformity a) K := by
    refine Continuous.continuousOn ?_
    unfold SeparatingFormFamily.field_tower_derivation_property_of_uniformity
    refine Continuous.pow (Continuous.div (MvPolynomial.continuous_eval _).norm (h2.pow a) fun ξ => ?_) a
    exact pow_ne_zero _ (by have := vector_bound_nonneg ξ; linarith)
  obtain ⟨x, hx, stable_subspace_of_commuting_span⟩ := hK.exists_isMinOn eva_108 hc
  exact ⟨Z.field_tower_derivation_property_of_uniformity a x, torsion_criterion_pos Z a (hd x hx), fun ξ hξ => stable_subspace_of_commuting_span hξ⟩

private lemma exists_lower_bound_of_locally_bounded {f : Space_1 n → ℝ} {K U : Set (Space_1 n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ f z) : ∃ b, ∀ y ∈ K, b ≤ f y := by
  refine hK.induction_on (p := fun s => ∃ b, ∀ y ∈ s, b ≤ f y) ⟨0, by simp⟩
    (fun s u finite_family_of_valuation_bound ⟨b, hb⟩ => ⟨b, fun y hy => hb y (finite_family_of_valuation_bound hy)⟩)
    (fun s u ⟨b, hb⟩ ⟨c, hc⟩ => ⟨min b c, fun y hy => hy.elim (fun h => (min_le_left _ _).trans (hb y h))
      (fun h => (min_le_right _ _).trans (hc y h))⟩) (fun y hy => ?_)
  obtain ⟨b, hb⟩ := hf y (hKU hy)
  exact ⟨{z | b ≤ f z}, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩

private lemma directional_derivative_sum_zero {g : Space_1 n → ℂ} {ξ : Space_1 n} (hξ : ξ ∉ tsupport g) :
    (exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j)) = 0 := by
  have h0 : fderiv ℝ g ξ = 0 := by
    by_contra h
    exact hξ (support_fderiv_subset ℝ h)
  simp [exists_bounded_radical_certificate, directional_derivative, h0]

private lemma analytic_slice_on_ball_1 (hHL : analytic_map_measure_condition) {Ω : Set (Space_1 (n + 1))} (h_mem_2487 : IsOpen Ω) {K : Space_1 (n + 1) → ℂ}
    (hK : DifferentiableOn ℂ K Ω) (ξ : Space_1 n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : Space_1 (n + 1)) ∈ Ω) (Φ : Space_1 (n + 1) → ENNReal) {e : ℝ}
    (hΦ : ∀ s ∈ ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) ≤ Φ (Fin.cons s ξ)) :
    ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi ≤ ∫⁻ s, Φ (Fin.cons s ξ) := by
  calc ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi
      = ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2) * NNReal.pi * ENNReal.ofReal e := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ (∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2)) * ENNReal.ofReal e := by
        gcongr; exact analytic_slice_on_ball hHL h_mem_2487 hK ξ c hρ hsub
    _ = ∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext s; rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ s in ball c ρ, Φ (Fin.cons s ξ) := setLIntegral_mono' measurableSet_ball hΦ
    _ ≤ ∫⁻ s, Φ (Fin.cons s ξ) := setLIntegral_le_lintegral _ _

private lemma lintegral_le_two_mul_add {α : Type} [MeasurableSpace α] {μ : Measure α} {f f₁ f₂ : α → ENNReal}
    (h : ∀ x, f x ≤ 2 * f₁ x + 2 * f₂ x) (hf₁ : AEMeasurable f₁ μ) :
    ∫⁻ x, f x ∂μ ≤ 2 * ∫⁻ x, f₁ x ∂μ + 2 * ∫⁻ x, f₂ x ∂μ := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (2 * f₁ x + 2 * f₂ x) ∂μ := lintegral_mono h
    _ = ∫⁻ x, 2 * f₁ x ∂μ + ∫⁻ x, 2 * f₂ x ∂μ := lintegral_add_left' (hf₁.const_mul 2) _
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

theorem continuous_derivative_condition_9 : extension_hypothesis_2 := by
  intro hL hHL hP h_arg_3740 hS hT n Z
  obtain ⟨Ω, root, a, h_arg_9978, scaled_root_bound, h_arg_426, hdisc⟩ := hT n Z
  have h_mem_2487 : IsOpen Ω := h_arg_9978.1
  have h_mem_1423 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.homogeneous_system_of_integral_extension := fun q hq => (h_arg_426 q hq).1
  have weight_difference_bound : ∀ p ∈ Z.homogeneous_system_of_integral_extension, 0 < Z.field_tower_derivation_property_of_uniformity a p.1 := fun p hp => torsion_criterion_pos Z a hp.2
  have hsq : ∀ p ∈ Z.homogeneous_system_of_integral_extension, Real.sqrt (Z.field_tower_derivation_property_of_uniformity a p.1) ^ 2 = Z.field_tower_derivation_property_of_uniformity a p.1 := fun p hp =>
    Real.sq_sqrt (weight_difference_bound p hp).le
  have h_le_2929 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ s ∈ ball p.2 (Real.sqrt (Z.field_tower_derivation_property_of_uniformity a p.1)),
      (Fin.cons s p.1 : Space_1 (n + 1)) ∈ Ω ∧ root (Fin.cons s p.1) = p.2 := by
    intro p hp s hs
    refine hdisc p hp s ?_
    rw [mem_ball, dist_eq_norm] at hs
    rw [← hsq p hp]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  refine ⟨a, fun U t y₀ r ht hU => ?_⟩
  have h_mem_1293 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.homogeneous_system_of_integral_extension := ht.2.2
  obtain ⟨γ, hγ, h_le_1296⟩ := exists_pos_lower_bound_on_compact Z a (isCompact_closedBall y₀ r) fun ξ hξ => (h_mem_1293 ξ (hU hξ)).2
  obtain ⟨M₀, h_loc_3537⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ : Space_1 n => (1 + exists_bounded_radical_certificate ξ) ^ 2) (by unfold exists_bounded_radical_certificate; fun_prop)
  set M := max M₀ 0
  have hM : ∀ ξ ∈ closedBall y₀ r, (1 + exists_bounded_radical_certificate ξ) ^ 2 ≤ M := fun ξ hξ =>
    (le_abs_self _).trans ((h_loc_3537 ξ hξ).trans (le_max_left _ _))
  have first_period_eq : 0 ≤ M := le_max_right _ _
  refine ⟨Real.toNNReal (2 * M / γ), fun w l g hw hl hg => ?_⟩
  set S : Set (Space_1 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_arg_6805
  set G : Space_1 (n + 1) → ℂ := S.indicator fun q => g (Fin.tail q) with h_arg_8043
  set F : Space_1 (n + 1) → ℝ := S.indicator fun q =>
    (1 + exists_bounded_radical_certificate (Fin.tail q)) ^ 2 / l * exists_bounded_radical_certificate fun j => directional_derivative g (Fin.tail q) (drop_nonpos_of_zero_direction j) with h_arg_6082
  set φ : Space_1 (n + 1) → ℝ := fun q => l * Real.log (1 + exists_bounded_radical_certificate (Fin.tail q)) with h_arg_10443
  set W : Space_1 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_arg_5154
  have heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') :=
    fun q hq h1 h2 => evaluation_chart_apply Z hS h_mem_2487 scaled_root_bound h_mem_1423 ht hq h1 h2
  have h_loc_9006 : admissible_weight_1 Ω W := admissible_weight_fiber Z hS hL hP h_mem_2487 scaled_root_bound h_mem_1423 hw
  have hD : valuation_compatible_subalgebra Ω G F φ :=
    continuous_root_branch_relation hL h_mem_2487 scaled_root_bound.continuousOn ht.1 ht.2.1.continuousOn heq hU hg hl
  obtain ⟨H, hH, hest⟩ := h_arg_3740 (n + 1) Ω G F φ W h_arg_9978 h_loc_9006 hD

  have h_loc_16538 : Continuous fun v : Space_1 n => exists_bounded_radical_certificate v := by unfold exists_bounded_radical_certificate; fun_prop
  have htail : Continuous fun q : Space_1 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply _
  have h_le_1307 : ∀ q, 0 ≤ φ q := fun q =>
    mul_nonneg hl.le (Real.log_nonneg (by have := vector_bound_nonneg (Fin.tail q); linarith))
  have hφc : Continuous φ := continuous_const.mul (Continuous.log (continuous_const.add (h_loc_16538.comp htail))
    fun q => ne_of_gt (by have := vector_bound_nonneg (Fin.tail q); show (0 : ℝ) < 1 + exists_bounded_radical_certificate (Fin.tail q); linarith))
  have h_loc_8737 : UpperSemicontinuousOn (fun q => W q + φ q) Ω :=
    h_loc_9006.1.1.add hφc.continuousOn.upperSemicontinuousOn
  have h_loc_18941 : ∀ f : Space_1 (n + 1) → ℝ, paired_integrals_eq_diagonal Ω f (W + φ) =
      ∫⁻ q, Ω.indicator (fun q => ENNReal.ofReal (f q * Real.exp (-(W q + φ q)))) q := fun f => by
    rw [paired_integrals_eq_diagonal, lintegral_indicator h_mem_2487.measurableSet]; rfl
  have h_loc_9904 : ∀ K : Space_1 (n + 1) → ℝ, ContinuousOn K Ω →
      AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-(W q + φ q)))) :=
    fun K hK => weighted_indicator_ae_measurable h_mem_2487 hK h_loc_8737
  have hco_100 : ContinuousOn G Ω := hD.1.continuousOn
  have h_loc_1738 : ContinuousOn H Ω := hH.continuousOn
  have hFc : ContinuousOn F Ω := hD.2.2.1
  obtain ⟨b, hb⟩ := exists_lower_bound_of_locally_bounded (f := fun ξ => w (ξ, t ξ)) hg.2.1.isCompact
    (hg.2.2.trans (ball_subset_closedBall.trans hU)) fun y hy => (hw U t ht).1.2 y hy
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ ξ ∈ tsupport g, Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ))) ≤ Real.exp (-b) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    have h2 : 0 ≤ l * Real.log (1 + exists_bounded_radical_certificate ξ) :=
      mul_nonneg hl.le (Real.log_nonneg (by have := vector_bound_nonneg ξ; linarith))
    exact Real.exp_le_exp.mpr (by linarith)
  have hfd : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have h_cont_113 : Continuous fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j) := by
    unfold exists_bounded_radical_certificate directional_derivative
    exact continuous_finsetSum _ fun j _ => ((((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const))).div_const 2).norm.pow 2)
  obtain ⟨h_arg_4674, h_arg_14406⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn h_cont_113.continuousOn
  obtain ⟨h_arg_4756, h_arg_8280⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ => ‖g ξ‖ ^ 2) (hg.1.continuous.norm.pow 2).continuousOn
  have h_le_2598 : ∀ ξ ∈ closedBall y₀ r, (exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j)) ≤ max h_arg_4674 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_arg_14406 ξ hξ).trans (le_max_left _ _))
  have h_loc_2606 : ∀ ξ ∈ closedBall y₀ r, ‖g ξ‖ ^ 2 ≤ max h_arg_4756 0 := fun ξ hξ =>
    (le_abs_self _).trans ((h_arg_8280 ξ hξ).trans (le_max_left _ _))
  have h_loc_9449 : paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      (g := fun _ => ENNReal.ofReal (max h_arg_4674 0 * Real.exp (-b))) fun ξ hξ => ?_) ?_
    · apply ENNReal.ofReal_le_ofReal
      beta_reduce
      by_cases h_mem_1175 : ξ ∈ tsupport g
      · exact mul_le_mul (h_le_2598 ξ (ball_subset_closedBall hξ)) (parabolic_lie_automorphism_exp_of_nilpotent_ad ξ h_mem_1175) (Real.exp_pos _).le
          (le_max_right _ _)
      · rw [directional_derivative_sum_zero h_mem_1175, zero_mul]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have h_le_7651 : paired_integrals_eq_diagonal Ω F (W + φ) ≤ NNReal.pi * (ENNReal.ofReal (M / l) *
      paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j))
        (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ))) := by
    rw [h_loc_18941]
    refine (lintegral_le_pi_mul_of_support (h_loc_9904 F hFc) t ((ball y₀ r).indicator fun ξ => ENNReal.ofReal (M / l) *
      ENNReal.ofReal ((exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j)) * Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)))))
      fun q tan_101 => ?_).trans_eq ?_
    · have h_mem_1223 : q ∈ Ω := by
        by_contra h; exact tan_101 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_mem_1223] at tan_101 ⊢
      have h_mem_1460 : q ∈ S := by
        by_contra h; apply tan_101; simp [h_arg_6082, Set.indicator_of_notMem h]
      have h_mem_2319 : Fin.tail q ∈ U := h_mem_1460.1
      have hqt : root q = t (Fin.tail q) := h_mem_1460.2
      have h_mem_1175 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply tan_101; simp [h_arg_6082, Set.indicator_of_mem h_mem_1460, directional_derivative_sum_zero h]
      have h_mem_1352 : Fin.tail q ∈ ball y₀ r := hg.2.2 h_mem_1175
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_arg_426 q h_mem_1223).2
      · rw [Set.indicator_of_mem h_mem_1352, ← ENNReal.ofReal_mul (div_nonneg first_period_eq hl.le)]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_arg_6082, Set.indicator_of_mem h_mem_1460, h_arg_5154, h_arg_10443, hqt]
        have h1 := hM _ (ball_subset_closedBall h_mem_1352)
        have h2 := vector_bound_nonneg (fun j => directional_derivative g (Fin.tail q) (drop_nonpos_of_zero_direction j))
        have h3 := Real.exp_pos (-(w (Fin.tail q, t (Fin.tail q)) + l * Real.log (1 + exists_bounded_radical_certificate (Fin.tail q))))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hl.le) (mul_nonneg h2 h3.le)
    · rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have h_ne_140 : paired_integrals_eq_diagonal Ω (fun q => ‖G q‖ ^ 2) (W + φ) < ⊤ := by
    rw [h_loc_18941]
    refine lt_of_le_of_lt (lintegral_le_pi_mul_of_support (h_loc_9904 (fun q => ‖G q‖ ^ 2) (hco_100.norm.pow 2)) t
      ((ball y₀ r).indicator fun _ => ENNReal.ofReal (max h_arg_4756 0 * Real.exp (-b))) fun q tan_101 => ?_) ?_
    · have h_mem_1223 : q ∈ Ω := by
        by_contra h; exact tan_101 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem h_mem_1223] at tan_101 ⊢
      have h_mem_1460 : q ∈ S := by
        by_contra h; apply tan_101; simp [h_arg_8043, Set.indicator_of_notMem h]
      have hqt : root q = t (Fin.tail q) := h_mem_1460.2
      have h_mem_1175 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply tan_101
        simp [h_arg_8043, Set.indicator_of_mem h_mem_1460, image_eq_zero_of_notMem_tsupport h]
      have h_mem_1352 : Fin.tail q ∈ ball y₀ r := hg.2.2 h_mem_1175
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (h_arg_426 q h_mem_1223).2
      · rw [Set.indicator_of_mem h_mem_1352]
        apply ENNReal.ofReal_le_ofReal
        simp only [h_arg_8043, Set.indicator_of_mem h_mem_1460, h_arg_5154, h_arg_10443, hqt]
        exact mul_le_mul (h_loc_2606 _ (ball_subset_closedBall h_mem_1352)) (parabolic_lie_automorphism_exp_of_nilpotent_ad _ h_mem_1175) (Real.exp_pos _).le
          (le_max_right _ _)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have h_loc_10473 : paired_integrals_eq_diagonal Ω (fun q => ‖H q‖ ^ 2) (W + φ) < ⊤ := by
    have h2 : paired_integrals_eq_diagonal Ω (fun q => ‖H q‖ ^ 2) (W + φ) ≤
        2 * paired_integrals_eq_diagonal Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) + 2 * paired_integrals_eq_diagonal Ω (fun q => ‖G q‖ ^ 2) (W + φ) := by
      rw [h_loc_18941, h_loc_18941, h_loc_18941]
      refine lintegral_le_two_mul_add (fun q => ?_) (h_loc_9904 (fun q => ‖G q - H q‖ ^ 2) ((hco_100.sub h_loc_1738).norm.pow 2))
      by_cases hq : q ∈ Ω
      · simp only [Set.indicator_of_mem hq]
        have e0 := Real.exp_pos (-(W q + φ q))
        have hn : ‖H q‖ ≤ ‖G q‖ + ‖G q - H q‖ := by
          calc ‖H q‖ = ‖G q - (G q - H q)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h_le_7863 : ‖H q‖ ^ 2 ≤ 2 * ‖G q - H q‖ ^ 2 + 2 * ‖G q‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖G q‖ - ‖G q - H q‖)]
        calc ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q)))
            ≤ ENNReal.ofReal (2 * (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))) +
                2 * (‖G q‖ ^ 2 * Real.exp (-(W q + φ q)))) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_right h_le_7863 e0.le
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num)]
              simp
      · simp [Set.indicator_of_notMem hq]
    refine lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) h_ne_140⟩)
    refine lt_of_le_of_lt (hest.trans (mul_le_mul_of_nonneg_left h_le_7651 (by simp))) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_loc_9449))
  have hon : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ s ∈ ball p.2 (Real.sqrt (Z.field_tower_derivation_property_of_uniformity a p.1)),
      W (Fin.cons s p.1) + φ (Fin.cons s p.1) = w (p.1, p.2) + l * Real.log (1 + exists_bounded_radical_certificate p.1) := by
    intro p hp s hs
    simp only [h_arg_5154, h_arg_10443, Fin.tail_cons, (h_le_2929 p hp s hs).2]
  refine ⟨fun p => H (Fin.cons p.2 p.1), ?_, ?_, ?_⟩
  · intro U' t' ht'
    have is_unit_of_matrix_base_change : DifferentiableOn ℂ (fun ξ : Space_1 n => (Fin.cons (t' ξ) ξ : Space_1 (n + 1))) U' := by
      intro ξ hξ
      refine differentiableWithinAt_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht'.2.1 ξ hξ
      · simp only [Fin.cons_succ]
        fun_prop
    refine hH.comp is_unit_of_matrix_base_change fun ξ hξ => ?_
    have hp := ht'.2.2 ξ hξ
    exact (h_le_2929 _ hp (t' ξ) (mem_ball_self (Real.sqrt_pos.mpr (weight_difference_bound _ hp)))).1
  · refine ⟨(paired_integrals_eq_diagonal Ω (fun q => ‖H q‖ ^ 2) (W + φ)).toNNReal, fun U' t' ht' => ?_⟩
    rw [ENNReal.coe_toNNReal h_loc_10473.ne]
    show paired_integrals_eq_diagonal U' (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ * ‖H (Fin.cons (t' ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t' ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)) ≤ _
    rw [h_loc_18941, lintegral_fin_cons (h_loc_9904 (fun q => ‖H q‖ ^ 2) (h_loc_1738.norm.pow 2))]
    refine (setLIntegral_mono' ht'.1.measurableSet fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
    have hp := ht'.2.2 ξ hξ
    have hρ := Real.sqrt_pos.mpr (weight_difference_bound _ hp)
    have key := analytic_slice_on_ball_1 hHL h_mem_2487 hH ξ (t' ξ) hρ (fun s hs => (h_le_2929 _ hp s hs).1)
      (Ω.indicator fun q => ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q))))
      (e := Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)))) fun s hs => by
        rw [Set.indicator_of_mem (h_le_2929 _ hp s hs).1, hon _ hp s hs]
    rw [hsq _ hp] at key
    refine le_trans ?_ key
    refine le_mul_of_one_le_right (by simp) ?_
    exact ENNReal.one_le_coe_iff.mpr (by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.pi_gt_three])
  · show ENNReal.ofReal l * paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)) ≤ ENNReal.ofReal (2 * M / γ) * _
    set X := paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ))
    set Y := paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ))
    have hX : ENNReal.ofReal γ * NNReal.pi * X ≤ paired_integrals_eq_diagonal Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) := by
      rw [h_loc_18941, lintegral_fin_cons (h_loc_9904 (fun q => ‖G q - H q‖ ^ 2) ((hco_100.sub h_loc_1738).norm.pow 2))]
      simp only [X, paired_integrals_eq_diagonal]
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
      refine (setLIntegral_mono' measurableSet_ball fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
      have h_mem_729 : ξ ∈ U := hU (ball_subset_closedBall hξ)
      have hp := h_mem_1293 ξ h_mem_729
      have hρ := Real.sqrt_pos.mpr (weight_difference_bound _ hp)
      have key := analytic_slice_on_ball_1 hHL h_mem_2487 ((differentiableOn_const (g ξ)).sub hH) ξ (t ξ) hρ
        (fun s hs => (h_le_2929 _ hp s hs).1)
        (Ω.indicator fun q => ENNReal.ofReal (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))))
        (e := Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)))) fun s hs => by
          have hm := h_le_2929 _ hp s hs
          have hS' : (Fin.cons s ξ : Space_1 (n + 1)) ∈ S := ⟨by simpa using h_mem_729, by simpa using hm.2⟩
          rw [Set.indicator_of_mem hm.1, hon _ hp s hs]
          simp only [h_arg_8043, Set.indicator_of_mem hS', Fin.tail_cons]
          rfl
      rw [hsq _ hp] at key
      have wed_100 : ‖((fun _ : Space_1 (n + 1) => g ξ) - H) (Fin.cons (t ξ) ξ)‖ = ‖g ξ - H (Fin.cons (t ξ) ξ)‖ := rfl
      rw [wed_100] at key
      refine le_trans (le_of_eq ?_) (le_trans (?_ : ENNReal.ofReal (γ * (‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2 *
        Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ))))) * NNReal.pi ≤ _) key)
      · rw [ENNReal.ofReal_mul hγ.le]; ring
      · gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (h_le_1296 ξ (ball_subset_closedBall hξ)) (by positivity)
    have h0 : ENNReal.ofReal γ * NNReal.pi ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' (ENNReal.coe_pos.mpr NNReal.pi_pos).ne'
    have htop : ENNReal.ofReal γ * NNReal.pi ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have e1 : ENNReal.ofReal l * ENNReal.ofReal (M / l) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hl.le]; congr 1; field_simp
    have e2 : ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ) = 2 * ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hγ.le, show γ * (2 * M / γ) = 2 * M by field_simp,
        ENNReal.ofReal_mul (by norm_num)]
      simp
    have key : (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X) ≤
        (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal (2 * M / γ) * Y) := by
      calc (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X)
          = ENNReal.ofReal l * (ENNReal.ofReal γ * NNReal.pi * X) := by ring
        _ ≤ ENNReal.ofReal l * (2 * (NNReal.pi * (ENNReal.ofReal (M / l) * Y))) := by
          exact mul_le_mul_of_nonneg_left (hX.trans (hest.trans (mul_le_mul_of_nonneg_left h_le_7651 (by simp))))
            (by simp)
        _ = 2 * NNReal.pi * (ENNReal.ofReal l * ENNReal.ofReal (M / l)) * Y := by ring
        _ = NNReal.pi * (ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ)) * Y := by rw [e1, e2]; ring
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right h0 htop).mp key

end w_arith.Hyperbolic_1
