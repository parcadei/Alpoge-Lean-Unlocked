import P.ModelLiftingPrinciples_M51216
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Filter Topology Metric
open scoped Convex

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open _root_.w_arith.PolynomialLinearAlgebra_1.Order

private theorem parameter_eq_im_div_re {e d p : ℂ} {σ t u : ℝ} (hd : d ≠ 0) (hσ : σ ≠ 0)
    (hp : p = e + u * (d * (σ + t * Complex.I))) (hpe : p ≠ e) :
    t = σ * ((p - e) / d).im / ((p - e) / d).re := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hpe (by simpa using hp)
  have hw : (p - e) / d = ((u * σ : ℝ) : ℂ) + ((u * t : ℝ) : ℂ) * Complex.I := by
    rw [hp, div_eq_iff hd]
    push_cast
    ring
  rw [hw]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

private theorem preconnected_diff_countable {U C : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hC : C.Countable) : IsPreconnected (U \ C) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  by_cases hab : a = b
  · subst hab
    exact ⟨{a}, singleton_subset_iff.2 ha, rfl, rfl, isPreconnected_singleton⟩
  have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  let trigonometric_block_error_bound : ℝ → ℂ := fun t => a + (b - a) * (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  let slope : ℝ → ℂ → ℂ → ℝ := fun σ e p =>
    σ * ((p - e) / (b - a)).im / ((p - e) / (b - a)).re
  have h_loc_9509 : (slope (1 / 2) a '' C ∪ slope (-1 / 2) b '' C).Countable :=
    (hC.image _).union (hC.image _)
  have hopen : IsOpen {t : ℝ | trigonometric_block_error_bound t ∈ U} := hU.preimage (by fun_prop)
  have hmid : trigonometric_block_error_bound 0 ∈ U := by
    have : trigonometric_block_error_bound 0 = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
      simp only [trigonometric_block_error_bound, Complex.real_smul]
      push_cast
      ring
    rw [this]
    exact hconv ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, htU, h_arg_5697⟩ := (h_loc_9509.dense_compl ℝ).inter_open_nonempty _ hopen ⟨0, hmid⟩
  have h_loc_1720 : ∀ (e : ℂ) (σ : ℝ), e ∈ U \ C → σ ≠ 0 → trigonometric_block_error_bound t - e = (b - a) * (σ + t * Complex.I) →
      t ∉ slope σ e '' C → [e -[ℝ] trigonometric_block_error_bound t] ⊆ U \ C := by
    intro e σ he hσ hdir hnot p hp
    refine ⟨hconv.segment_subset he.1 htU hp, fun h_lt_457 => hnot ⟨p, h_lt_457, ?_⟩⟩
    rw [segment_eq_image'] at hp
    obtain ⟨u, -, rfl⟩ := hp
    refine (parameter_eq_im_div_re hd hσ (u := u) ?_ fun hpe => he.2 (by rwa [hpe] at h_lt_457)).symm
    show e + u • (trigonometric_block_error_bound t - e) = _
    rw [Complex.real_smul, hdir]
  have hnot : t ∉ slope (1 / 2) a '' C ∧ t ∉ slope (-1 / 2) b '' C := by
    simpa only [mem_compl_iff, mem_union, not_or] using h_arg_5697
  refine ⟨[a -[ℝ] trigonometric_block_error_bound t] ∪ [b -[ℝ] trigonometric_block_error_bound t], union_subset ?_ ?_, Or.inl (left_mem_segment ℝ _ _),
    Or.inr (left_mem_segment ℝ _ _), IsPreconnected.union (trigonometric_block_error_bound t) (right_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
      (convex_segment _ _).isPreconnected⟩
  · exact h_loc_1720 a _ ha (by norm_num) (by simp only [trigonometric_block_error_bound]; ring) hnot.1
  · refine h_loc_1720 b _ hb (by norm_num) ?_ hnot.2
    simp only [trigonometric_block_error_bound]
    push_cast
    ring

private theorem countable_of_eventually_not_mem {D : Set ℂ}
    (hD : ∀ h ∈ D, ∀ᶠ w in 𝓝[≠] h, w ∉ D) : D.Countable := by
  have : DiscreteTopology D := by
    rw [discreteTopology_subtype_iff]
    intro h hh
    rw [← disjoint_iff, disjoint_principal_right]
    exact hD h hh
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

section Lift

variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  {π : Z → X}

private theorem exists_smul_eq_of_lifts (hP : IsInvariantCoveringOn G π univ) {S : Set ℂ} (hS : IsPreconnected S)
    {τ₁ τ₂ : ℂ → Z} (h₁ : ContinuousOn τ₁ S) (h₂ : ContinuousOn τ₂ S)
    (he : ∀ p ∈ S, π (τ₁ p) = π (τ₂ p)) : ∃ g : G, ∀ p ∈ S, g • τ₁ p = τ₂ p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, fun p hp => hp.elim⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ₁ p₀) (τ₂ p₀) (mem_univ _) (he p₀ hp₀).symm
  refine ⟨g, fun p hp => hcov.eqOn_of_comp_eqOn hS ((hP.cont g).comp_continuousOn h₁) h₂
    (fun q hq => ?_) hp₀ hg hp⟩
  simp [hP.inv, he q hq]

private theorem equivariant_lift_translate (h_loc_4212 : analytic_function_differentiability) (hP : IsInvariantCoveringOn G π univ) {x : ℂ → X}
    {O W : Set ℂ} (hO : IsOpen O) (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W)
    (hx : ContinuousOn x W) (h_loc_16330 : ∀ h ∈ O \ W, has_equivariant_lift G π (fun s => x (h + s)) (· = 1))
    {h : ℂ} (hh : h ∈ O) :
    ∃ ρ > (0 : ℝ), ball h ρ ⊆ O ∧ ball h ρ \ {h} ⊆ W ∧ ∃ τ : ℂ → Z,
      ContinuousOn τ (ball h ρ ∩ W) ∧ ∀ p ∈ ball h ρ ∩ W, π (τ p) = x p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  obtain ⟨ε, hε, h_mem_941⟩ := Metric.isOpen_iff.mp hO h hh
  obtain ⟨δ, hδ, h_lt_850⟩ := Metric.mem_nhdsWithin_iff.mp (hdisc h hh)
  by_cases h_loc_4783 : h ∈ W
  · have hball : ball h δ ⊆ W := fun p hp => by
      by_cases hph : p = h
      · exact hph ▸ h_loc_4783
      · exact h_lt_850 ⟨hp, hph⟩
    obtain ⟨e, he⟩ := hP.surj (x h) (mem_univ _)
    obtain ⟨Φ, h_loc_7179, hΦ⟩ := hcov.isLocalHomeomorph e
    have hxh : ContinuousAt x h := hx.continuousAt (mem_of_superset (ball_mem_nhds h hδ) hball)
    have h_loc_176 : x h ∈ Φ.target := by rw [← he, hΦ]; exact Φ.map_source h_loc_7179
    obtain ⟨κ, hκ, h_loc_10452⟩ := Metric.mem_nhds_iff.mp (hxh.preimage_mem_nhds (Φ.open_target.mem_nhds h_loc_176))
    refine ⟨min ε (min δ κ), lt_min hε (lt_min hδ hκ),
      (ball_subset_ball (min_le_left _ _)).trans h_mem_941, fun p hp => ?_, fun p => Φ.symm (x p), ?_, ?_⟩
    · exact hball (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp.1)
    · refine Φ.continuousOn_symm.comp (hx.mono inter_subset_right) fun p hp => ?_
      exact h_loc_10452 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1)
    · intro p hp
      rw [hΦ]
      exact Φ.right_inv (h_loc_10452 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1))
  · have hmaps : ∀ s ∈ ball (0 : ℂ) (min ε δ) \ {0}, h + s ∈ W := fun s hs => by
      refine h_lt_850 ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
        exact lt_of_lt_of_le hs.1 (min_le_right _ _)
      · simpa using hs.2
    obtain ⟨τ₀, h_arg_3260, h_arg_5494⟩ := h_loc_4212 X Z G π (fun s => x (h + s)) (min ε δ) hP
      (hx.comp (continuous_const.add continuous_id).continuousOn hmaps) (h_loc_16330 h ⟨hh, h_loc_4783⟩)
    have hsub : ∀ p ∈ ball h (min ε δ) ∩ W, p - h ∈ ball (0 : ℂ) (min ε δ) \ {0} := fun p hp => by
      refine ⟨by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact hp.1, ?_⟩
      rw [mem_singleton_iff, sub_eq_zero]
      rintro rfl
      exact h_loc_4783 hp.2
    refine ⟨min ε δ, lt_min hε hδ, (ball_subset_ball (min_le_left _ _)).trans h_mem_941,
      fun p hp => h_lt_850 ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩, fun p => τ₀ (p - h), ?_, ?_⟩
    · exact h_arg_3260.comp (continuous_sub_right h).continuousOn hsub
    · intro p hp
      simpa using h_arg_5494 (p - h)

private theorem exists_common_number_field (hcc : directional_finite_norm_condition) (h_loc_4212 : analytic_function_differentiability) (hP : IsInvariantCoveringOn G π univ)
    {x : ℂ → X} {O W : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O) (h_mem_566 : W ⊆ O)
    (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) (hx : ContinuousOn x W)
    (h_loc_16330 : ∀ h ∈ O \ W, has_equivariant_lift G π (fun s => x (h + s)) (· = 1)) :
    ∃ T : ℂ → Z, ContinuousOn T W ∧ ∀ p ∈ W, π (T p) = x p := by
  classical
  rcases W.eq_empty_or_nonempty with hW | ⟨a₀, ha₀⟩
  · exact ⟨fun p => (hP.surj (x p) (mem_univ _)).choose, by simp [hW], by simp [hW]⟩
  have : Nonempty Z := ⟨(hP.surj (x a₀) (mem_univ _)).choose⟩
  choose! ρ hρ h_loc_22068 h_loc_7804 τ h_loc_6168 h_arg_6663 using fun h (hh : h ∈ O) =>
    equivariant_lift_translate h_loc_4212 hP hO hdisc hx h_loc_16330 hh
  have hconn : ∀ a ∈ O, ∀ b : ℂ, IsPreconnected (ball a (ρ a) ∩ ball b (ρ b) ∩ W) := by
    intro a ha b
    have hC : ((ball a (ρ a) ∩ ball b (ρ b)) \ W).Countable :=
      (countable_singleton a).mono fun p hp => by_contra fun hpa => hp.2 (h_loc_7804 a ha ⟨hp.1.1, hpa⟩)
    have := preconnected_diff_countable (isOpen_ball.inter isOpen_ball)
      ((convex_ball a (ρ a)).inter (convex_ball b (ρ b))) hC
    rwa [sdiff_sdiff_right_self] at this
  have hK : ∀ a ∈ O, ∀ b ∈ O, ∃ g : G, ∀ p ∈ ball a (ρ a) ∩ ball b (ρ b) ∩ W, g • τ a p = τ b p :=
    fun a ha b hb => exists_smul_eq_of_lifts hP (hconn a ha b)
      ((h_loc_6168 a ha).mono fun p hp => ⟨hp.1.1, hp.2⟩) ((h_loc_6168 b hb).mono fun p hp => ⟨hp.1.2, hp.2⟩)
      fun p hp => by rw [h_arg_6663 a ha p ⟨hp.1.1, hp.2⟩, h_arg_6663 b hb p ⟨hp.1.2, hp.2⟩]
  choose! K hKs using hK
  have huniq : ∀ (g g' : G) (e : Z), g • e = g' • e → g = g' := fun g g' e has_independent_restrictions =>
    (hP.trans e (g' • e) (mem_univ _) (hP.inv _ _)).unique has_independent_restrictions rfl
  have hmem : ∀ a ∈ O, ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ ball a (ρ a) → ∃ p ∈ V, p ∈ W :=
    fun a ha V hV eva_108 polynomial_degree_condition_holds_11 => by
      obtain ⟨p, hpV, hpa⟩ := (dense_compl_singleton a).inter_open_nonempty V hV eva_108
      exact ⟨p, hpV, h_loc_7804 a ha ⟨polynomial_degree_condition_holds_11 hpV, hpa⟩⟩
  have h_loc_20504 : kernel_continuity_condition (fun a b : O => K a b) := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ isOpen_ball (nonempty_ball.2 (hρ a a.2)) subset_rfl
      exact huniq _ 1 (τ a p) (by rw [one_smul]; exact hKs a a.2 a a.2 p ⟨⟨hp, hp⟩, hpW⟩)
    · have h1 : ∀ᶠ b : O in 𝓝 a, (b : ℂ) ∈ ball (a : ℂ) (ρ a) :=
        continuous_subtype_val.continuousAt.eventually
          (isOpen_ball.mem_nhds (mem_ball_self (hρ a a.2)))
      filter_upwards [h1] with b hb
      have h2 : ∀ᶠ c : O in 𝓝 b, (c : ℂ) ∈ ball (a : ℂ) (ρ a) ∩ ball (b : ℂ) (ρ b) :=
        continuous_subtype_val.continuousAt.eventually
          ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hb, mem_ball_self (hρ b b.2)⟩)
      filter_upwards [h2] with c hc
      obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
        ⟨c, hc, mem_ball_self (hρ c c.2)⟩ fun q hq => hq.1.1
      have h_loc_9455 := hKs a a.2 b b.2 p ⟨⟨hp.1.1, hp.1.2⟩, hpW⟩
      have h_loc_22319 := hKs b b.2 c c.2 p ⟨⟨hp.1.2, hp.2⟩, hpW⟩
      have h_loc_22391 := hKs a a.2 c c.2 p ⟨⟨hp.1.1, hp.2⟩, hpW⟩
      exact huniq _ _ (τ a p) (by rw [h_loc_22391, mul_smul, h_loc_9455, h_loc_22319])
  obtain ⟨t, ht, hnhds⟩ := hcc O G G (fun a b : O => K a b) h_loc_20504
  let := t
  have h_loc_5439 := h_mem_566 ha₀
  have : SimplyConnectedSpace O := by
    have := hconv.contractibleSpace ⟨a₀, h_loc_5439⟩
    infer_instance
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    ht.existsUnique_continuousMap_lifts (ContinuousMap.id O) ⟨a₀, h_loc_5439⟩ (⟨a₀, h_loc_5439⟩, 1) rfl
  have h_ne_zero_193 : ∀ b, (F b).1 = b := fun b => congrFun hF b
  have hs : ∀ a : O, ∀ᶠ b in 𝓝 a, (F b).2 = K a b * (F a).2 := by
    intro a
    have hFa : F a = (a, (F a).2) := Prod.ext (h_ne_zero_193 a) rfl
    have hcont := F.continuous.continuousAt (x := a)
    rw [ContinuousAt, hFa, hnhds] at hcont
    filter_upwards [hcont range_mem_map] with b hb
    obtain ⟨b', hb'⟩ := hb
    have h1 : b' = b := by simpa [h_ne_zero_193] using congrArg Prod.fst hb'
    subst h1
    simpa [smul_eq_mul] using (congrArg Prod.snd hb').symm
  let T : ℂ → Z := fun p => if hp : p ∈ O then ((F ⟨p, hp⟩).2)⁻¹ • τ p p else τ p p
  have hloc : ∀ h (hh : h ∈ O), ∀ᶠ p in 𝓝 h, p ∈ W → T p = ((F ⟨h, hh⟩).2)⁻¹ • τ h p := by
    intro h hh
    have h1 := hs ⟨h, hh⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1, isOpen_ball.mem_nhds (mem_ball_self (hρ h hh))] with p hp hpb hpW
    have h_loc_4461 := h_mem_566 hpW
    have e1 := hp ⟨p, h_loc_4461⟩ rfl
    have e2 := hKs h hh p h_loc_4461 p ⟨⟨hpb, mem_ball_self (hρ p h_loc_4461)⟩, hpW⟩
    simp only [T, h_loc_4461, ↓reduceDIte]
    rw [e1, ← e2, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨T, fun h h_loc_4783 => ?_, fun p hp => ?_⟩
  · have hh := h_mem_566 h_loc_4783
    have h_cont_91 : ContinuousWithinAt (τ h) W h :=
      (h_loc_6168 h hh h ⟨mem_ball_self (hρ h hh), h_loc_4783⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds h (hρ h hh))) self_mem_nhdsWithin)
    have hc : ContinuousWithinAt (fun p => ((F ⟨h, hh⟩).2)⁻¹ • τ h p) W h :=
      (hP.cont _).continuousAt.comp_continuousWithinAt h_cont_91
    refine hc.congr_of_eventuallyEq ?_ ((hloc h hh).self_of_nhds h_loc_4783)
    filter_upwards [nhdsWithin_le_nhds (hloc h hh), self_mem_nhdsWithin] with p hp hpW using hp hpW
  · simp [T, h_mem_566 hp, hP.inv, h_arg_6663 p (h_mem_566 hp) p ⟨mem_ball_self (hρ p (h_mem_566 hp)), hp⟩]

end Lift

theorem complex_lifting_property : normalization_condition_1 := by
  classical
  intro hcc h_loc_4212 X Z G _ _ _ _ π x O W hP hO hconv h_mem_566 hdisc hx h_loc_16330
  refine ⟨?_, fun w z hz => ?_⟩
  · have hD : (O \ W).Countable := countable_of_eventually_not_mem fun h hh =>
      (hdisc h hh.1).mono fun w hw h_mem_1693 => h_mem_1693.2 hw
    have := preconnected_diff_countable hO hconv hD
    rwa [sdiff_sdiff_cancel_left h_mem_566] at this
  obtain ⟨T, hme_102, h_mem_292⟩ := exists_common_number_field hcc h_loc_4212 hP hO hconv h_mem_566 hdisc hx h_loc_16330
  have pick : ∀ s, ∃ e, π e = x s := fun s => hP.surj (x s) (mem_univ _)
  obtain ⟨g, hg⟩ : ∃ g : G, w ∈ W → g • T w = z := by
    by_cases hw : w ∈ W
    · obtain ⟨g, hg, -⟩ := hP.trans (T w) z (mem_univ _) (by rw [hz, h_mem_292 w hw])
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hw⟩
  refine ⟨fun s => if s ∈ W then g • T s else if s = w then z else (pick s).choose, ?_, ?_, ?_⟩
  · refine ((hP.cont g).comp_continuousOn hme_102).congr fun s hs => ?_
    simp [hs]
  · by_cases hw : w ∈ W
    · simp [hw, hg hw]
    · simp [hw]
  · intro s
    by_cases hs : s ∈ W
    · simp [hs, hP.inv, h_mem_292 s hs]
    · by_cases hlo_119 : s = w
      · subst hlo_119; simp [hs, hz]
      · simp [hs, hlo_119, (pick s).choose_spec]

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
