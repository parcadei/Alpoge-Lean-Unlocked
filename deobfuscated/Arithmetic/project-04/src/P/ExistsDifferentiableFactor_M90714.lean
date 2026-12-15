import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology Metric Complex

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1)
open DenseRationalPlaceSystem

variable {n : ℕ}

private def restrict_coordinates_1 (S : Fin n → Prop) [DecidablePred S] (w : Space_1 n) : Space_1 n :=
  fun i => if S i then exp (w i) else w i

private def iterate_selected_coordinates (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : Space_1 n) : Space_1 n :=
  fun i => if S i then w i + 2 * Real.pi * I * k i else w i

private lemma projection_invariant_under_shift (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : Space_1 n) :
    restrict_coordinates_1 S (iterate_selected_coordinates S k w) = restrict_coordinates_1 S w := by
  funext i
  by_cases h : S i
  · simp only [restrict_coordinates_1, iterate_selected_coordinates, h, ↓reduceIte]
    rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * I * (k i : ℂ) = (k i : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [restrict_coordinates_1, iterate_selected_coordinates, h]

private lemma continuous_coordinate_monomial (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) :
    Continuous (iterate_selected_coordinates S k) := by
  refine continuous_pi fun i => ?_
  by_cases h : S i
  · simp only [iterate_selected_coordinates, h, ↓reduceIte]; fun_prop
  · simp only [iterate_selected_coordinates, h, ↓reduceIte]; fun_prop

private lemma analytic_at_line_zero (S : Fin n → Prop) [DecidablePred S] (w v : Space_1 n) :
    AnalyticAt ℂ (fun s : ℂ => restrict_coordinates_1 S (w + s • v)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [restrict_coordinates_1, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [restrict_coordinates_1, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

private lemma analytic_on_univ (S : Fin n → Prop) [DecidablePred S] :
    AnalyticOnNhd ℂ (restrict_coordinates_1 S) univ := by
  intro x _
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hp : AnalyticAt ℂ (fun w : Space_1 n => w i) x := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt x
  by_cases h : S i
  · simp only [restrict_coordinates_1, h, ↓reduceIte]
    exact analyticAt_cexp.comp hp
  · simp only [restrict_coordinates_1, h, ↓reduceIte]
    exact hp

private lemma convex_coordinate_ball_preimage (S : Fin n → Prop) [DecidablePred S] (h_loc_4676 : Space_1 n) (ρ : ℝ)
    (h : ∀ i, S i → h_loc_4676 i = 0) : Convex ℝ (restrict_coordinates_1 S ⁻¹' ball h_loc_4676 ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.mpr hρ, preimage_empty]; exact convex_empty
  intro x hx y hy a b ha hb hab
  simp only [mem_preimage, mem_ball, dist_pi_lt_iff hρ] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  by_cases hS : S i
  · simp only [restrict_coordinates_1, hS, ↓reduceIte, h i hS, dist_zero_right, Complex.norm_exp, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hxi hyi ⊢
    rw [← Real.lt_log_iff_exp_lt hρ] at hxi hyi ⊢
    calc a * (x i).re + b * (y i).re < a * Real.log ρ + b * Real.log ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha')
              (mul_le_mul_of_nonneg_left hyi.le hb)
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi
      _ = Real.log ρ := by rw [← add_mul, hab, one_mul]
  · simp only [restrict_coordinates_1, hS, ↓reduceIte, Pi.add_apply, Pi.smul_apply, dist_eq_norm] at hxi hyi ⊢
    have : a • x i + b • y i - h_loc_4676 i = a • (x i - h_loc_4676 i) + b • (y i - h_loc_4676 i) := by
      conv_lhs => rw [show h_loc_4676 i = a • h_loc_4676 i + b • h_loc_4676 i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [this]
    calc ‖a • (x i - h_loc_4676 i) + b • (y i - h_loc_4676 i)‖ ≤ a * ‖x i - h_loc_4676 i‖ + b * ‖y i - h_loc_4676 i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi

private lemma covering_lift_uniqueness {X Z G A : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace A] [Group G]
    [MulAction G Z] {π : Z → X} (hπ : Order.IsInvariantCoveringOn G π univ) {s : Set A} (hs : IsPreconnected s) {f g : A → Z}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ a ∈ s, π (f a) = π (g a)) {a₀ : A} (ha₀ : a₀ ∈ s)
    (he : f a₀ = g a₀) : EqOn f g s := by
  have hcov : IsCoveringMap π := fun x => hπ.covering x (mem_univ x)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have := hcov.eq_of_comp_eq (g₁ := s.domRestrict f) (g₂ := s.domRestrict g) hf.domRestrict hg.domRestrict
    (funext fun a => hfg a a.2) ⟨a₀, ha₀⟩ he
  intro a ha
  exact congrFun this ⟨a, ha⟩

private lemma exists_differentiable_factor_1 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ analyticOrderNatAt f 0 * u s := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have := (h.and (nhdsWithin_le_nhds ht)).exists
    obtain ⟨s, hs, hs'⟩ := this
    exact hs hs'
  obtain ⟨u, hu, hu0, hfu⟩ := (hf.analyticOrderAt_eq_natCast).1 (Nat.cast_analyticOrderNatAt htop).symm
  exact ⟨u, hu, hu0, hfu.mono fun s hs => by simpa [smul_eq_mul] using hs⟩

private lemma eventually_exists_continuous_circle_lift (S : Fin n → Prop) [DecidablePred S] (ζ : ℂ → Space_1 n) (hζ : AnalyticAt ℂ ζ 0)
    (hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : ℝ → Space_1 n, Continuous w ∧
      (∀ θ, restrict_coordinates_1 S (w θ) = ζ (circleMap 0 r θ)) ∧
        w (2 * Real.pi) = iterate_selected_coordinates S (fun i => analyticOrderNatAt (fun s => ζ s i) 0) (w 0) := by
  set k : Fin n → ℕ := fun i => analyticOrderNatAt (fun s => ζ s i) 0 with hk
  have h_loc_17558 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := analyticAt_pi_iff.1 hζ
  have hex : ∀ i, ∃ u : ℂ → ℂ, S i → AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), ζ s i = s ^ k i * u s := by
    intro i
    by_cases hi : S i
    · obtain ⟨u, h1, h2, h3⟩ := exists_differentiable_factor_1 (h_loc_17558 i) (hS i hi)
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose u hu using hex
  have h_loc_19040 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s ∧ ∀ i, S i →
      (ζ s i = s ^ k i * u i s ∧ ContinuousAt (u i) s ∧ u i s / u i 0 ∈ slitPlane) := by
    refine (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt).and ?_
    rw [eventually_all]
    intro i
    by_cases hi : S i
    · obtain ⟨h1, h2, h3⟩ := hu i hi
      have h_mem_787 : ∀ᶠ s in 𝓝 (0 : ℂ), u i s / u i 0 ∈ slitPlane := by
        have ht : Tendsto (fun s => u i s / u i 0) (𝓝 0) (𝓝 (u i 0 / u i 0)) :=
          h1.continuousAt.tendsto.div_const _
        rw [div_self h2] at ht
        exact ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
      filter_upwards [h3, h1.eventually_analyticAt, h_mem_787] with s hs1 det_eq_weight_two_minor h_le_7763 _
      exact ⟨hs1, det_eq_weight_two_minor.continuousAt, h_le_7763⟩
    · exact Eventually.of_forall fun s h => absurd h hi
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 h_loc_19040
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hmem : ∀ θ : ℝ, dist (circleMap 0 r θ) 0 < r₁ := by
    intro θ
    rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings := fun θ => hball (hmem θ)
  refine ⟨fun θ i => if S i then (k i : ℂ) * ((Real.log r : ℂ) + θ * I) +
      (log (u i 0) + log (u i (circleMap 0 r θ) / u i 0)) else ζ (circleMap 0 r θ) i, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (show Continuous fun θ : ℝ => (k i : ℂ) * ((Real.log r : ℂ) + θ * I) by fun_prop).continuousAt.add ?_
      refine continuousAt_const.add (ContinuousAt.clog ?_ ((exists_ad_nilpotent_eigenvector_of_row_pairings θ).2 i hi).2.2)
      exact (((exists_ad_nilpotent_eigenvector_of_row_pairings θ).2 i hi).2.1.comp (continuous_circleMap 0 r).continuousAt).div_const _
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      exact (continuous_apply i).continuousAt.comp ((exists_ad_nilpotent_eigenvector_of_row_pairings θ).1.comp (continuous_circleMap 0 r).continuousAt)
  · intro θ
    funext i
    simp only [restrict_coordinates_1]
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      obtain ⟨h1, -, h3⟩ := (exists_ad_nilpotent_eigenvector_of_row_pairings θ).2 i hi
      have hu0 : u i 0 ≠ 0 := (hu i hi).2.1
      rw [h1, exp_add, exp_add, exp_log hu0, exp_log (slitPlane_ne_zero h3), exp_nat_mul, exp_add,
        ← ofReal_exp, Real.exp_log hr.1, circleMap, zero_add]
      field_simp
    · simp [hi]
  · funext i
    simp only [iterate_selected_coordinates]
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    by_cases hi : S i
    · simp only [hi, ↓reduceIte, hper]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, hper]

private lemma eventually_on_small_circles_1 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, p (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  refine hp ?_ (circleMap_ne_center hr.1.ne')
  simpa [abs_of_pos hr.1] using hr.2

theorem analytic_differentiation_principle_2 : existence_condition_1 := by
  intro differential_continuity_law analytic_continuity_eq_2 n X _ U A T θ a hU hT hθ hA h_loc_4676 h_loc_21639
  classical
  obtain ⟨h_loc_2973, hr, h_exists_69⟩ := hT
  obtain ⟨ρ₁, h_le_7006, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds h_loc_21639)
  have exi_115 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < ρ₁ ∧ ∀ i, h_loc_4676 i ≠ 0 → ρ ≤ ‖h_loc_4676 i‖ := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ := nhdsWithin_le_nhds (eventually_lt_nhds h_le_7006)
    refine (eventually_mem_nhdsWithin.mono fun ρ (h : 0 < ρ) => h).and (hlt.and ?_)
    exact (eventually_all.2 fun i => by
        by_cases h0 : h_loc_4676 i = 0
        · exact Eventually.of_forall fun _ h => (h h0).elim
        · have hlt' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ‖h_loc_4676 i‖ := nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 h0))
          exact hlt'.mono fun _ h _ => h.le)
  obtain ⟨ρ, h_lt_505, h_le_5827, h_loc_24495⟩ := exi_115.exists
  let S : Fin n → Prop := fun i => 0 < a i ∧ h_loc_4676 i = 0
  let E := restrict_coordinates_1 S
  let O := E ⁻¹' ball h_loc_4676 ρ
  let hh : Space_1 n → ℂ := fun w => MvPolynomial.eval (E w) T.V.Δ
  let P := {w ∈ O | hh w ≠ 0}
  let x : Space_1 n → X := T.ι ∘ E
  have hlo_107 : Continuous E := continuousOn_univ.mp (analytic_on_univ S).continuousOn
  have h_mem_1567 : ∀ w ∈ O, E w ∈ ball T.c (2 * T.r) := fun w hw => hball (ball_subset_ball h_le_5827.le hw)
  have h_mem_2250 : ∀ w ∈ P, E w ∈ T.prime_quotient_substitution_relations := fun w hw => ⟨h_mem_1567 w hw.1, hw.2⟩
  have h_loc_10684 : IsOpen O := isOpen_ball.preimage hlo_107
  have h_loc_20297 : Convex ℝ O := convex_coordinate_ball_preimage S h_loc_4676 ρ fun _ hi => hi.2
  have hdiff : DifferentiableOn ℂ hh O :=
    (((AnalyticOnNhd.eval_mvPolynomial T.V.Δ).comp (analytic_on_univ S) (mapsTo_univ _ _)).mono
      (subset_univ _)).differentiableOn
  have hxc : ContinuousOn x P := h_exists_69.2.1.comp hlo_107.continuousOn h_mem_2250
  have h_loc_18970 : ∀ w ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), hh (w + s • v) ≠ 0) →
      has_equivariant_lift A.G A.π (fun s => x (w + s • v)) (· = 1) := by
    intro w hw v wed_100
    have hD : frobenius_lift_compatibility T fun s => E (w + s • v) := by
      refine ⟨analytic_at_line_zero S w v, by simpa using h_mem_1567 w hw, ?_⟩
      have h_loc_12522 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), w + s • v ∈ O := by
        apply nhdsWithin_le_nhds
        have : ContinuousAt (fun s : ℂ => w + s • v) 0 := by fun_prop
        exact this.preimage_mem_nhds (by simpa using h_loc_10684.mem_nhds hw)
      filter_upwards [wed_100, h_loc_12522] with s hs1 det_eq_weight_two_minor
      exact ⟨h_mem_1567 _ det_eq_weight_two_minor, hs1⟩
    obtain ⟨h_exists_154, h_loc_11950⟩ := analytic_continuity_eq_2 n X U T θ a _ hU ⟨h_loc_2973, hr, h_exists_69⟩ hθ hD
    have house_zero_2 : ∀ i, a i * analyticOrderNatAt (fun s : ℂ => E (w + s • v) i) 0 = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · simp [ha]
      have eva_108 : E (w + (0 : ℂ) • v) i ≠ 0 := by
        simp only [zero_smul, add_zero, E, restrict_coordinates_1]
        split_ifs with hS
        · exact exp_ne_zero _
        · have h_loc_17558 : h_loc_4676 i ≠ 0 := fun h => hS ⟨ha, h⟩
          have hd : dist (E w i) (h_loc_4676 i) < ρ := (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp hw)
          simp only [E, restrict_coordinates_1, hS, ↓reduceIte] at hd
          intro h0
          rw [h0, dist_zero_left] at hd
          exact absurd (h_loc_24495 i h_loc_17558) (not_le.2 hd)
      have han : AnalyticAt ℂ (fun s : ℂ => E (w + s • v) i) 0 :=
        analyticAt_pi_iff.mp (analytic_at_line_zero S w v) i
      simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr eva_108]
    have hmono := hA _ _ h_exists_154 h_loc_11950
    simp only [house_zero_2, Nat.cast_zero, Finset.sum_const_zero, neg_zero, iff_true] at hmono
    exact hmono
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (x 0) (mem_univ _)
  obtain ⟨h_arg_5770, hlift⟩ := differential_continuity_law n X A.Z A.G A.π x O hh A.principal h_loc_10684 h_loc_20297 hdiff hxc h_loc_18970
  obtain ⟨τ, h_loc_6168, -, h_arg_6663⟩ := hlift 0 z₀ hz₀
  have hshift : ∀ k : Fin n → ℕ, ∃ g : A.G, ∀ w ∈ P, τ (iterate_selected_coordinates S k w) = g • τ w := by
    intro k
    by_cases eva_108 : P.Nonempty
    · obtain ⟨w₀, hw₀⟩ := eva_108
      have h_loc_3566 : MapsTo (iterate_selected_coordinates S k) P P := by
        intro w hw
        simpa [P, O, hh, E, projection_invariant_under_shift] using hw
      obtain ⟨g, hg, -⟩ := A.principal.trans (τ w₀) (τ (iterate_selected_coordinates S k w₀)) (mem_univ _)
        (by rw [h_arg_6663, h_arg_6663]; simp [x, E, projection_invariant_under_shift])
      refine ⟨g, fun w hw => covering_lift_uniqueness A.principal h_arg_5770 (h_loc_6168.comp (continuous_coordinate_monomial S k).continuousOn h_loc_3566)
        ((A.principal.cont g).comp_continuousOn h_loc_6168) ?_ hw₀ hg.symm hw⟩
      intro w' _
      simp [h_arg_6663, A.principal.inv, x, E, projection_invariant_under_shift]
    · exact ⟨1, fun w hw => (eva_108 ⟨w, hw⟩).elim⟩
  choose g hg using hshift
  refine ⟨ρ, h_lt_505, fun v => g fun i => v i / a i, ?_⟩
  intro ζ hζ h_loc_23731
  obtain ⟨h_lt_688, -, h_arg_9091⟩ := hζ
  have hk : iterate_selected_coordinates S (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) =
      iterate_selected_coordinates S fun i => analyticOrderNatAt (fun s => ζ s i) 0 := by
    funext w i
    by_cases hS : S i
    · simp [iterate_selected_coordinates, hS, Nat.mul_div_cancel_left _ hS.1]
    · simp [iterate_selected_coordinates, hS]
  have hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0 := by
    intro i hi
    obtain ⟨C, hC⟩ := hθ
    filter_upwards [h_arg_9091] with s hs h0
    have h1 := (hC _ hs).1
    rw [Ne, inv_eq_zero, Finset.prod_eq_zero_iff] at h1
    exact h1 ⟨i, Finset.mem_univ _, by rw [h0, zero_pow hi.1.ne']⟩
  have h_loc_19040 : ∀ᶠ s in 𝓝 (0 : ℂ), ζ s ∈ ball h_loc_4676 ρ :=
    h_lt_688.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h_loc_23731)
  unfold Tow_100.MonotoneSubadditiveFunctional
  filter_upwards [eventually_exists_continuous_circle_lift S ζ h_lt_688 hS, eventually_on_small_circles_1 (h_arg_9091.and (nhdsWithin_le_nhds h_loc_19040))]
    with r exh_100 hr γ h_loc_1431 h_mem_16 g' hg'
  obtain ⟨w, hwc, h_le_923, exists_norm_reduction⟩ := exh_100
  have h_loc_1441 : ∀ θ, E (w θ) = ζ (circleMap 0 r θ) := h_le_923
  have hwP : ∀ θ, w θ ∈ P := fun θ => ⟨by simpa [O, h_loc_1441] using (hr θ).2, by simpa [hh, h_loc_1441] using (hr θ).1.2⟩
  have h_cont_17 : ContinuousOn (fun θ => τ (w θ)) (Icc 0 (2 * Real.pi)) :=
    h_loc_6168.comp hwc.continuousOn fun θ _ => hwP θ
  have h_loc_20141 : ∀ θ, A.π (τ (w θ)) = T.ι (ζ (circleMap 0 r θ)) := fun θ => by simp [h_arg_6663, x, h_loc_1441]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  obtain ⟨h₀, hh₀, -⟩ := A.principal.trans (τ (w 0)) (γ 0) (mem_univ _) (by rw [h_mem_16 0 h0, h_loc_20141]; rfl)
  have heq := covering_lift_uniqueness A.principal isPreconnected_Icc h_loc_1431 ((A.principal.cont h₀).comp_continuousOn h_cont_17)
    (fun θ hθ => by
      show A.π (γ θ) = A.π (h₀ • τ (w θ))
      rw [A.principal.inv, h_mem_16 θ hθ, h_loc_20141]; rfl) h0 hh₀.symm
    (right_mem_Icc.2 (by positivity))
  have product_index_transfer : τ (w (2 * Real.pi)) = g (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) := by
    rw [exists_norm_reduction, ← hk]
    exact hg _ _ (hwP 0)
  rw [isConj_iff]
  refine ⟨h₀, ?_⟩
  have h1 : (h₀ * g fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) = (g' * h₀) • τ (w 0) := by
    rw [mul_smul, mul_smul, ← product_index_transfer, hh₀, ← hg', heq]
    rfl
  have h2 := (A.principal.trans (τ (w 0)) ((g' * h₀) • τ (w 0)) (mem_univ _) (A.principal.inv _ _)).unique h1 rfl
  rw [h2, mul_inv_cancel_right]

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
