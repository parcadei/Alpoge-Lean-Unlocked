import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentiableMap_4

open w_arith.Hyperbolic_1

private lemma second_derivative_nonneg_at_local_min {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (stable_subspace_of_commuting_span : IsLocalMin f y) (u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra h_gt_3
  have hneg : fderiv ℝ (fderiv ℝ f) y u u < 0 := lt_of_not_ge h_gt_3
  set D := fderiv ℝ (fderiv ℝ f) y
  have hγ : Continuous fun t : ℝ => y + t • u := by fun_prop
  have h_ne_zero_669 : (fun t : ℝ => y + t • u) 0 = y := by simp
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u) u) (D u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have h2 : HasFDerivAt (fderiv ℝ f) D ((fun t : ℝ => y + t • u) 0) := by
      rw [h_ne_zero_669]; exact hdiff.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    exact h4
  have hg0 : fderiv ℝ f (y + (0 : ℝ) • u) u = 0 := by
    simp [stable_subspace_of_commuting_span.fderiv_eq_zero]
  have h_le_7000 := hasDerivAt_iff_tendsto_slope.1 hg
  have h_gt_3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f (y + t • u) u < 0 := by
    have h := (h_le_7000.mono_left (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) =>
      (ne_of_gt ht : t ≠ 0)))).eventually (gt_mem_nhds hneg)
    filter_upwards [h, self_mem_nhdsWithin] with t ht h_lt_269
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact ((div_neg_iff.1 ht).resolve_left (fun h => absurd h.2 (not_lt.2 (le_of_lt h_lt_269)))).1
  have exi_115 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (y + t • u) := by
    have := hγ.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually (hf.eventually (by simp))
  have h_loc_21585 : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := by
    have := hγ.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually stable_subspace_of_commuting_span
  have szp_100 : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f (y + t • u) u < 0 ∧
      ContDiffAt ℝ 2 f (y + t • u) ∧ f y ≤ f (y + t • u) := by
    filter_upwards [h_gt_3, nhdsWithin_le_nhds exi_115, nhdsWithin_le_nhds h_loc_21585] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε', h_loc_8476⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 szp_100
  have hε : 0 < ε := hε'
  have hφ : ∀ t, ContDiffAt ℝ 2 f (y + t • u) →
      HasDerivAt (fun s : ℝ => f (y + s • u)) (fderiv ℝ f (y + t • u) u) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => y + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h1
  set t := ε / 2
  have exc_101 : 0 < t := by positivity
  have h_loc_7013 : t ∈ Ioo 0 ε := ⟨exc_101, by simp [t]; linarith⟩
  obtain ⟨ξ, hξ, h_loc_10689⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u))
    (fun s => fderiv ℝ f (y + s • u) u) exc_101
    (by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h
        have : ContDiffAt ℝ 2 f (y + (0 : ℝ) • u) := by simpa using hf
        exact (hφ 0 this).continuousAt.continuousWithinAt
      · exact (hφ s (h_loc_8476 ⟨h, lt_of_le_of_lt hs.2 h_loc_7013.2⟩).2.1).continuousAt.continuousWithinAt)
    (fun s hs => hφ s (h_loc_8476 ⟨hs.1, lt_trans hs.2 h_loc_7013.2⟩).2.1)
  have h_loc_2552 := (h_loc_8476 ⟨hξ.1, lt_trans hξ.2 h_loc_7013.2⟩).1
  have hle := (h_loc_8476 h_loc_7013).2.2
  rw [h_loc_10689] at h_loc_2552
  simp only [zero_smul, add_zero, sub_zero] at h_loc_2552
  have : f (y + t • u) - f y < 0 := by
    have := (div_neg_iff.1 h_loc_2552)
    rcases this with h | h
    · exact absurd h.2 (not_lt.2 exc_101.le)
    · exact h.1
  linarith

private lemma block_weight_comparison {n : ℕ} {Q ψ : Space_1 n → ℝ} {y : Space_1 n}
    (hQ : ContDiffAt ℝ 2 Q y) (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (Q - ψ) y) (v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal Q y v ≤ mem_weight_subgroup_of_block_diagonal ψ y v := by
  have h_loc_2490 : ContDiffAt ℝ 2 ψ y := hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hf : ContDiffAt ℝ 2 (ψ - Q) y := h_loc_2490.sub hQ
  have stable_subspace_of_commuting_span : IsLocalMin (ψ - Q) y := by
    unfold IsLocalMax IsMaxFilter at hmax
    unfold IsLocalMin IsMinFilter
    filter_upwards [hmax] with z hz
    simp only [Pi.sub_apply] at hz ⊢
    linarith
  have exi_115 : fderiv ℝ (ψ - Q) =ᶠ[𝓝 y] fun z => fderiv ℝ ψ z - fderiv ℝ Q z := by
    filter_upwards [hQ.eventually (by simp)] with z hz
    exact fderiv_sub (hψ.contDiffAt.differentiableAt (by simp)) (hz.differentiableAt (by norm_num))
  have hd : fderiv ℝ (fderiv ℝ (ψ - Q)) y = fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ Q) y := by
    rw [exi_115.fderiv_eq]
    exact fderiv_sub ((h_loc_2490.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have h1 := second_derivative_nonneg_at_local_min hf stable_subspace_of_commuting_span v
  have h2 := second_derivative_nonneg_at_local_min hf stable_subspace_of_commuting_span (I • v)
  rw [hd] at h1 h2
  simp only [FunLike.coe_sub, Pi.sub_apply] at h1 h2
  unfold mem_weight_subgroup_of_block_diagonal
  linarith

private lemma admissible_weight_of_nonneg (hP : analytic_derivative_condition_16) {n : ℕ} {Ω : Set (Space_1 n)} {Q : Space_1 n → ℝ}
    (h_mem_2487 : IsOpen Ω) (hQ : ∀ z ∈ Ω, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal Q z v) : admissible_weight_1 Ω Q := by
  have hw : analytic_weight_condition_2 Ω Q := by
    refine ⟨fun z hz => (hQ z hz).1.continuousAt.upperSemicontinuousAt.upperSemicontinuousWithinAt _,
      fun z hz => ⟨Q z - 1, ?_⟩⟩
    exact (hQ z hz).1.continuousAt.eventually (lt_mem_nhds (by linarith : Q z - 1 < Q z)) |>.mono
      fun _ h => h.le
  refine (hP n Ω Q h_mem_2487 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact le_trans ((hQ y hy).2 v) (block_weight_comparison (hQ y hy).1 hψ hmax v)

private lemma bounded_on_interval_of_locally_bounded {F : ℝ → ℝ} (hF : ∀ θ, ∃ B, ∀ᶠ x in 𝓝 θ, |F x| ≤ B) (a b : ℝ) :
    ∃ B, ∀ x ∈ Icc a b, |F x| ≤ B := by
  refine (isCompact_Icc (a := a) (b := b)).induction_on (p := fun t => ∃ B, ∀ x ∈ t, |F x| ≤ B)
    ⟨0, by simp⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun x hx => hB x (hst hx)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun x hx => hx.elim (fun h => (hB x h).trans (le_max_left _ _))
      (fun h => (hB' x h).trans (le_max_right _ _))⟩) ?_
  intro x _
  obtain ⟨B, hB⟩ := hF x
  exact ⟨{z | |F z| ≤ B}, mem_nhdsWithin_of_mem_nhds hB, B, fun z hz => hz⟩

private lemma circle_integrable_on_affine_disc {n : ℕ} {Ω : Set (Space_1 n)} {W : Space_1 n → ℝ} (hW : admissible_weight_1 Ω W)
    {y v : Space_1 n} (hdisc : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) :
    CircleIntegrable (fun ζ => W (y + ζ • v)) 0 1 := by
  set γ : ℝ → Space_1 n := fun θ => y + circleMap 0 1 θ • v
  have h_loc_1431 : Continuous γ := by
    have := continuous_circleMap (0 : ℂ) 1
    fun_prop
  have h_loc_22834 : ∀ θ, γ θ ∈ Ω := fun θ => hdisc _ (by simp)
  have hT : ∀ θ, Tendsto γ (𝓝 θ) (𝓝[Ω] (γ θ)) := fun θ =>
    tendsto_nhdsWithin_iff.2 ⟨h_loc_1431.tendsto θ, Eventually.of_forall h_loc_22834⟩
  have h_loc_8737 : UpperSemicontinuous (W ∘ γ) := fun θ c hc => (hT θ).eventually (hW.1.1 (γ θ) (h_loc_22834 θ) c hc)
  have hloc : ∀ θ, ∃ B, ∀ᶠ x in 𝓝 θ, |(W ∘ γ) x| ≤ B := by
    intro θ
    obtain ⟨b, hb⟩ := hW.1.2 (γ θ) (h_loc_22834 θ)
    refine ⟨|b| + |(W ∘ γ) θ| + 1, ?_⟩
    filter_upwards [(h_loc_1431.tendsto θ).eventually hb, h_loc_8737 θ ((W ∘ γ) θ + 1) (by linarith)] with x h1 h2
    simp only [Function.comp_apply] at h1 h2 ⊢
    have := neg_abs_le b
    have := abs_nonneg (W (γ θ))
    have := le_abs_self (W (γ θ))
    have := abs_nonneg b
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B, hB⟩ := bounded_on_interval_of_locally_bounded hloc 0 (2 * Real.pi)
  unfold CircleIntegrable
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B)
    (by rw [uIoc_of_le (by positivity)]; exact measure_Ioc_lt_top.ne) h_loc_8737.measurable.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun x hx => ?_
  have hx' : x ∈ Icc 0 (2 * Real.pi) := by
    rw [uIoc_of_le (by positivity)] at hx
    exact Ioc_subset_Icc_self hx
  simpa [Real.norm_eq_abs, γ] using hB x hx'

theorem admissible_weight_add (hP : analytic_derivative_condition_16) {n : ℕ} {Ω : Set (Space_1 n)} {W Q : Space_1 n → ℝ}
    (h_mem_2487 : IsOpen Ω) (hW : admissible_weight_1 Ω W) (hQ : ∀ z ∈ Ω, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal Q z v) :
    admissible_weight_1 Ω (W + Q) := by
  have hQp := admissible_weight_of_nonneg hP h_mem_2487 hQ
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun y v hdisc => ?_⟩
  · exact UpperSemicontinuousWithinAt.add (hW.1.1 z hz)
      ((hQ z hz).1.continuousAt.upperSemicontinuousAt.upperSemicontinuousWithinAt _)
  · obtain ⟨b, hb⟩ := hW.1.2 z hz
    obtain ⟨b', hb'⟩ := hQp.1.2 z hz
    exact ⟨b + b', by filter_upwards [hb, hb'] with x h1 h2; simp only [Pi.add_apply]; linarith⟩
  · have one_sub_commutes_ad : CircleIntegrable (fun ζ => Q (y + ζ • v)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one fun ζ hζ => ?_
      have hz : y + ζ • v ∈ Ω := hdisc ζ (sphere_subset_closedBall hζ)
      exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (x := ζ) (g := Q) (hQ _ hz).1.continuousAt
        (by fun_prop))
    have h := Real.circleAverage_add (circle_integrable_on_affine_disc hW hdisc) one_sub_commutes_ad
    have e : (fun ζ : ℂ => (W + Q) (y + ζ • v)) = (fun ζ => W (y + ζ • v)) + (fun ζ => Q (y + ζ • v)) := rfl
    rw [e, h]
    simp only [Pi.add_apply]
    linarith [hW.2 y v hdisc, hQp.2 y v hdisc]

end w_arith.Hyperbolic_1.DifferentiableMap_4
