import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private theorem differentiable_det_linear_columns {m : ℕ} (M : Space_1 N →ₗ[ℂ] Space_1 m) :
    Differentiable ℂ fun B : Fin m → Space_1 N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → Space_1 N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have height_bound_prod : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → Space_1 N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (height_bound_prod σ Finset.univ).const_smul _

private theorem linear_independent_iff_det_ne_zero {m : ℕ} (M : Space_1 N →ₗ[ℂ] Space_1 m)
    {J B : Fin m → Space_1 N} (blo_104 : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → Space_1 N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have h_loc_11055 := (key J).2 blo_104
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v wed_100 h_loc_24619
  have h_le_771 : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) wed_100
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_le_771
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using h_loc_24619
  have hw := Fintype.linearIndependent_iff.1 h_loc_11055 w hsum
  simp [hw]

private theorem eventually_mem_iff_ne_zero (h_loc_18719 : analytic_section_differentiability_condition) (h_loc_6447 : analytic_derivative_condition_3) (C : Pair N n)
    {y₀ : Space_1 N} (hy₀ : y₀ ∈ C.homogeneous_system_of_integral_extension) :
    ∃ G : Space_1 N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.homogeneous_system_of_integral_extension] y₀, (y ∈ C.paired_bounds_of_parity_reduction ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := h_loc_18719 N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, h_loc_84, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, h_loc_16021, blo_104⟩ := h_loc_84 V hV
  have h_le_4882 : χ 0 = y₀ := by simpa [first_jet_vectors] using congrFun h_loc_16021 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := h_loc_6447 N n C y₀ hy₀
  have h_loc_11055 : LinearIndependent ℂ (first_jet_vectors χ 0) := h_loc_16021 ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (first_jet_vectors χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 h_loc_11055 w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → Space_1 N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have h_cont_57 : Differentiable ℂ Φ := differentiable_det_linear_columns M
  have h_loc_3015 : Φ (first_jet_vectors χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (first_jet_vectors χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have h_mem_999 : ContinuousAt (first_jet_vectors χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [first_jet_vectors] using hχ.continuousAt
    · simp only [first_jet_vectors, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : Space_1 n), Φ (first_jet_vectors χ t) ≠ 0 ∧ C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) :=
    ((h_cont_57.continuous.continuousAt.comp h_mem_999).eventually_ne h_loc_3015).and blo_104
  have h_loc_19040 := hcover χ 0 hχ h_le_4882 blo_104 _ hW
  set F : Space_1 N → Fin (n + 1) → Space_1 N := fun y => Fin.cons y fun j => coordinate_representation_binop C.field y (c₀ j) with hF
  have exists_mvpolynomial_of_bivariate : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : Space_1 N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have h_diff_80 : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (exists_mvpolynomial_of_bivariate _)
  have h_ne_126 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.specialization_at_marked_point y c₀) := by
    have hcont : Continuous fun y => C.specialization_at_marked_point y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.specialization_at_marked_point, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.specialization_at_marked_point, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), h_cont_57.comp h_diff_80, ?_⟩
  filter_upwards [h_loc_19040, nhdsWithin_le_nhds h_ne_126, self_mem_nhdsWithin] with y ⟨t, ⟨h_loc_9617, h_loc_6618⟩, c, hyc⟩ hli hy
  have hlo_133 := C.fibre y hy
  have htan : ∀ b, C.HomogeneousOppositeMap y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := hlo_133.2.2.2.1
      have h := hlo_133.1 c'
      rw [hc'] at h
      exact h
    · exact hlo_133.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have hlo_136 : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (first_jet_vectors χ t)) := fun b => by
    have h1 : C.HomogeneousOppositeMap (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) h_loc_6618.1).2.2.1 _ h_loc_6618 _ h1
  rw [((h_loc_6447 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.IntegralDifferentialBasis y (F y) ↔ Φ (F y) ≠ 0
  rw [← linear_independent_iff_det_ne_zero M h_loc_9617 hlo_136]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem sphere_lower_bound_limit_condition {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, eva_108, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv eva_108
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (eva_108 z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem locally_uniform_analytic_limit_condition (h_loc_18719 : analytic_section_differentiability_condition) (h_loc_6447 : analytic_derivative_condition_3)
    (C : Pair N n) {X : ℕ → ℂ → Space_1 N} {Y : ℂ → Space_1 N} (hX : ∀ i, C.local_series_growth (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (h_le_8416 : DifferentiableOn ℂ Y (ball 0 1))
    (h_mem_2190 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.homogeneous_system_of_integral_extension) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.paired_bounds_of_parity_reduction) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.paired_bounds_of_parity_reduction := by
  obtain ⟨G, hG, h_arg_1986⟩ := eventually_mem_iff_ne_zero h_loc_18719 h_loc_6447 C (h_mem_2190 z₀ hz₀)
  obtain ⟨ε, hε, h_loc_2496⟩ := Metric.mem_nhdsWithin_iff.1 h_arg_1986
  have h_exists_169 : ContinuousAt Y z₀ := h_le_8416.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', h_arg_13826⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (h_exists_169 (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with h_arg_1849
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    h_arg_13826 (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.homogeneous_system_of_integral_extension, dist y (Y z₀) < ε → (y ∈ C.paired_bounds_of_parity_reduction ↔ G y ≠ 0) := fun y hy hd => h_loc_2496 ⟨hd, hy⟩
  have h_iff_38 : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.paired_bounds_of_parity_reduction ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (h_mem_2190 z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have h_analytic_15 : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn h_le_8416).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases h_analytic_15.eventually_eq_zero_or_eventually_ne_zero with h0 | eva_108
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [h_iff_38 z hzr]
    simpa using hz
  left
  suffices hne_106 : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp h_exists_169).eventually_ne hne_106, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (h_iff_38 z hzr).2 hz
  obtain ⟨δ, hδ, h_loc_25064⟩ := Metric.mem_nhdsWithin_iff.1 eva_108
  set ρ := min (δ / 2) r with h_arg_4263
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have h_loc_20819 : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine h_loc_25064 ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (h_le_8416.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, h_arg_3226⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with h_loc_5267
  have hm : 0 < m := norm_pos_iff.2 (h_loc_20819 w hw)
  have h_loc_17460 : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, h_arg_16⟩ := Metric.uniformContinuousOn_iff.1 h_loc_17460 (m / 2) (half_pos hm)
  have h_loc_8553 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have hlo_102 : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine sphere_lower_bound_limit_condition (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [h_loc_8553] with i hi
    have h_loc_15161 : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have combine_arithmetic_bounds := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ combine_arithmetic_bounds.1 (h_loc_15161 z (hρr hz))).1 combine_arithmetic_bounds
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        h_arg_16 _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (h_loc_15161 z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have h_le_8158 : m ≤ ‖G (Y z)‖ := h_arg_3226 hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) hlo_102)

theorem global_estimate_condition_holds : global_estimate_condition := by
  intro h_loc_18719 h_loc_6447 N n C X Y hX hconv h_mem_1528 h_loc_2407
  have h_le_8416 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have h_mem_2190 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.homogeneous_system_of_integral_extension := by
    intro z hz
    refine ⟨h_mem_1528 z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have h_loc_9146 := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    locally_uniform_analytic_limit_condition h_loc_18719 h_loc_6447 C hX hconv h_le_8416 h_mem_2190 hz
  refine ⟨h_le_8416, fun z hz => ?_⟩
  by_contra hme_111
  have bounded_specialize_integer_variables : ∀ᶠ w in 𝓝 z, Y w ∉ C.paired_bounds_of_parity_reduction := (h_loc_9146 z hz).resolve_left fun h => hme_111 h.self_of_nhds
  have h_loc_5740 : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.paired_bounds_of_parity_reduction :=
    (h_loc_9146 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds h_loc_2407
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.paired_bounds_of_parity_reduction))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.paired_bounds_of_parity_reduction)) (fun z hz => h_loc_9146 z hz)
    ⟨0, mem_ball_self one_pos, h_loc_5740⟩ ⟨z, hz, bounded_specialize_integer_variables⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.paired_bounds_of_parity_reduction).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.paired_bounds_of_parity_reduction).self_of_nhds

end w_arith.Hyperbolic_1.Log_1
