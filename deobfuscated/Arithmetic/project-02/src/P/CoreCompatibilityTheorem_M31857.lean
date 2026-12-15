import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open DenseRationalPlaceSystem

private lemma analytic_extension_of_frequently_bounded {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {C : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ C) : ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g =ᶠ[𝓝[≠] 0] g' := by
  rw [← hg.meromorphicOrderAt_nonneg_iff]
  by_contra h
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 h)
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨s, hs, hs'⟩ := (hb.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
  exact absurd hs (not_le.2 hs')

private lemma analytic_extension_of_frequent_ball_membership {n : ℕ} {ζ : ℂ → Space_1 n}
    (hζ : ∀ i, MeromorphicAt (fun s => ζ s i) 0) {c : Space_1 n} {r : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball c r) :
    ∃ ζ' : ℂ → Space_1 n, AnalyticAt ℂ ζ' 0 ∧ ζ =ᶠ[𝓝[≠] 0] ζ' := by
  have hi : ∀ i, ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ (fun s => ζ s i) =ᶠ[𝓝[≠] 0] g' := fun i =>
    analytic_extension_of_frequently_bounded (hζ i) (C := ‖c‖ + r) (hb.mono fun s hs => by
      have h1 : ‖ζ s i‖ ≤ ‖ζ s‖ := norm_le_pi_norm (ζ s) i
      have h2 : ‖ζ s‖ ≤ ‖c‖ + ‖ζ s - c‖ := by
        simpa using norm_add_le c (ζ s - c)
      have h3 : ‖ζ s - c‖ < r := by simpa [dist_eq_norm] using hs
      linarith)
  choose g' hg' h_loc_14390 using hi
  refine ⟨fun s i => g' i s, AnalyticAt.pi hg', ?_⟩
  exact ((Filter.eventually_all.2 h_loc_14390).mono fun s hs => funext hs)

private lemma evaluation_chart_punctured_extension (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {V : BoundaryClosedFlags X n}
    (hV : V.radial_contraction_condition) {O : Set (Space_1 n)} {ι : Space_1 n → X} (hι : V.evaluation_chart_condition O ι) {σ : ℂ → X} {ζ : ℂ → Space_1 n}
    (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s)
    (hf : ∃ᶠ s in 𝓝[≠] (0 : ℂ), σ s = ι (ζ s)) : σ =ᶠ[𝓝[≠] 0] ι ∘ ζ := by
  have : T2Space V.Ω := (exists_bihomogeneous_coordinates.mass n X V hV).1.1
  have hloc := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X V hV).2.2.2.1 O ι hι
  obtain ⟨ε, hε, hD⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hσ)
  set D : Set ℂ := ball 0 ε \ {0} with h_arg_1973
  have h_loc_19411 : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hP : ∀ s ∈ D, ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s :=
    fun s hs => hD s hs.1 hs.2
  have h_mem_2477 : D ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin.2 ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun x hx => ⟨hx.1, hx.2⟩⟩
  have h_loc_1476 : IsPreconnected D := by
    have h_loc_2541 : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) = D := by
      ext s
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
        have hn : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        refine ⟨by simp only [mem_ball, dist_zero_right]; rw [hn]; exact ht.2, fun h0 => ?_⟩
        have h_loc_23187 : (t : ℂ) * Complex.exp (θ * Complex.I) = 0 := h0
        rw [h_loc_23187, norm_zero] at hn
        linarith [ht.1]
      · rintro ⟨hs, hs0⟩
        refine ⟨(‖s‖, Complex.arg s), ⟨⟨norm_pos_iff.2 hs0, by simpa using hs⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I s
    rw [← h_loc_2541]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))
  set u := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' = ι (ζ s')} with h_arg_9824
  set v := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' ≠ ι (ζ s')} with h_arg_12360
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have wed_100 : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := Set.disjoint_left.2 fun s h1 h2 =>
    (h1.and h2).self_of_nhds.2 (h1.and h2).self_of_nhds.1
  have exi_115 : ∀ s ∈ D, ∀ᶠ s' in 𝓝 s, s' ∈ D := fun s hs => h_loc_19411.mem_nhds hs
  have h_loc_20095 : ∀ s ∈ D, Tendsto σ (𝓝 s) (𝓝[V.Ω] (σ s)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨(hP s hs).1.tendsto, (exi_115 s hs).mono fun s' h => (hP s' h).2.1⟩
  have h_loc_1576 : ∀ s ∈ D, Tendsto (ι ∘ ζ) (𝓝 s) (𝓝[V.Ω] (ι (ζ s))) := fun s hs => by
    have hc : ContinuousAt ι (ζ s) := hι.2.1.continuousAt (hι.1.mem_nhds (hP s hs).2.2.2.1)
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.comp (hP s hs).2.2.2.2).tendsto, (exi_115 s hs).mono fun s' h => ?_⟩
    exact (hι.2.2 _ (hP s' h).2.2.2.1).1
  have hcover : D ⊆ u ∪ v := by
    intro s hs
    by_cases he : σ s = ι (ζ s)
    · left
      have ht := h_loc_20095 s hs
      rw [he] at ht
      filter_upwards [ht.eventually (hloc (ζ s) (hP s hs).2.2.2.1), exi_115 s hs] with s' h1 h2
      rw [← (hP s' h2).2.2.1]
      exact h1.symm
    · right
      have ha : σ s ∈ V.Ω := (hP s hs).2.1
      have hb : ι (ζ s) ∈ V.Ω := (hι.2.2 _ (hP s hs).2.2.2.1).1
      have eva_108 : (⟨σ s, ha⟩ : V.Ω) ≠ ⟨ι (ζ s), hb⟩ := fun h => he (congrArg Subtype.val h)
      have hd := disjoint_nhds_nhds.2 eva_108
      rw [← Filter.disjoint_map Subtype.val_injective, map_nhds_subtype_val, map_nhds_subtype_val] at hd
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hd
      filter_upwards [h_loc_20095 s hs hA, h_loc_1576 s hs hB] with s' h1 h2 h
      exact Set.disjoint_left.1 hAB h1 (by rw [h]; exact h2)
  obtain ⟨s₀, h_loc_8433, h_arg_788⟩ := (hf.and_eventually h_mem_2477).exists
  have h_ne_zero_703 : s₀ ∈ u := by
    rcases hcover h_arg_788 with h | h
    · exact h
    · exact absurd h_loc_8433 h.self_of_nhds
  have hsub := h_loc_1476.subset_left_of_subset_union hu wed_100 huv hcover ⟨s₀, h_arg_788, h_ne_zero_703⟩
  filter_upwards [h_mem_2477] with s hs using (hsub hs).self_of_nhds

private lemma differentiable_product_nonvanishing_somewhere (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {n N : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n}
    (hU : U.radial_contraction_and_connected) {k : Fin N → X → ℂ} (hk : ∀ γ, U.is_differentiable_function (k γ)) (eva_108 : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0) :
    U.is_differentiable_function (fun x => ∏ γ, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ, k γ x ≠ 0 := by
  have hml := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1
  have exists_bounded_automorphy_factor_1 := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1
  suffices h : ∀ s : Finset (Fin N), U.is_differentiable_function (fun x => ∏ γ ∈ s, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ ∈ s, k γ x ≠ 0 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hU.2.nonempty
    refine ⟨?_, x, hx, by simp⟩
    have h1 := hml.1 1
    simp only [map_one] at h1
    simpa using h1
  | insert a s ha ih =>
    obtain ⟨hP, x₀, hx₀, h_arg_10588⟩ := ih
    simp only [Finset.prod_insert ha]
    refine ⟨(hml.2.1 _ _ (hk a) hP).2, ?_⟩
    have nonvanishing_on_closed_ball_of_frequently := (exists_bounded_automorphy_factor_1.2.2.2.2.2.2.1 hU.2.isPreconnected (k a) (hk a).1 (eva_108 a)).1 hx₀
    have hPc := exists_bounded_automorphy_factor_1.2.2.2.2.2.1 _ hP.1 x₀ hx₀
    rw [mem_closure_iff_nhdsWithin_neBot] at nonvanishing_on_closed_ball_of_frequently
    have exi_115 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | k a x ≠ 0}] x₀, x ∈ {x ∈ U.Ω | k a x ≠ 0} ∧ ∏ γ ∈ s, k γ x ≠ 0 :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_mono _ (fun x hx => hx.1) (hPc.eventually (eventually_ne_nhds h_arg_10588)))
    obtain ⟨x, ⟨hxU, hxk⟩, hxP⟩ := exi_115.exists
    exact ⟨x, hxU, mul_ne_zero hxk hxP⟩

theorem core_compatibility_theorem : descent_condition_1 := by
  intro exists_bihomogeneous_coordinates meromorphic_condition n N X _ U T hU hT
  have hS : U.radial_contraction_condition := hU.1
  have hch : ∀ γ, ∃ h, U.is_differentiable_function h ∧ (T γ).V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧
      ∀ i, ∃ f, U.is_differentiable_function f ∧ ∀ x ∈ (T γ).V.Ω, (T γ).V.p x i * h x = f x := fun γ => (hT.1 γ).1.2.2.1
  choose k global_bound_of_local_estimates_1 h_loc_16285 hkf using hch
  choose f hfm hfe using hkf
  have h_ne_210 : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hT.1 γ).1.2.1
    rw [h_loc_16285 γ] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨orbit_height, eva_108⟩ := differentiable_product_nonvanishing_somewhere exists_bihomogeneous_coordinates hU global_bound_of_local_estimates_1 h_ne_210
  refine ⟨fun x => ∏ γ, k γ x, orbit_height, eva_108, fun σ hσ hfr => ?_⟩
  have h_exists_154 := (meromorphic_condition n X U hS).1 σ hσ
  have exi_115 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ γ, k γ (σ s) ≠ 0 := by
    rcases (h_exists_154.1 _ orbit_height).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually h).exists
      exact absurd hs' hs
    · exact h
  have combine_arithmetic_bounds : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ γ, σ s ∈ (T γ).V.Ω := by
    filter_upwards [exi_115, hσ.1] with s hs hs'
    refine ⟨hs'.1, hs'.2, fun γ => ?_⟩
    rw [h_loc_16285 γ]
    exact ⟨hs'.2, Finset.prod_ne_zero_iff.1 hs γ (Finset.mem_univ γ)⟩
  obtain ⟨γ, h_exists_106⟩ : ∃ γ, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
      (T γ).V.p (σ s) ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p (σ s)) = σ s := by
    by_contra hno
    rw [not_exists] at hno
    have szp_100 := Filter.eventually_all.2 fun γ => Filter.not_frequently.1 (hno γ)
    obtain ⟨s, hs, hs'⟩ := (combine_arithmetic_bounds.and szp_100).exists
    obtain ⟨γ, hγ⟩ := hT.2 (σ s) hs.2.1 hs.2.2
    exact hs' γ hγ
  set W := (T γ).V with h_loc_14994
  have hW : W.radial_contraction_condition := (hT.1 γ).1.1
  have hr : 0 < (T γ).r := (hT.1 γ).2.1
  have h_loc_23375 : ∀ i, MeromorphicAt (fun s => W.p (σ s) i) 0 := fun i => by
    refine ((h_exists_154.1 _ (hfm γ i)).div (h_exists_154.1 _ (global_bound_of_local_estimates_1 γ))).congr ?_
    filter_upwards [combine_arithmetic_bounds] with s hs
    have matrix_comparison_of_local_data : k γ (σ s) ≠ 0 := by
      have := hs.2.2 γ
      rw [h_loc_16285 γ] at this
      exact this.2
    simp only [Pi.div_apply, Function.comp_apply]
    rw [← hfe γ i _ (hs.2.2 γ), mul_div_cancel_right₀ _ matrix_comparison_of_local_data]
  obtain ⟨ζ, hζ, h_loc_2327⟩ := analytic_extension_of_frequent_ball_membership h_loc_23375 (h_exists_106.mono fun s hs => hs.1)
  have h_exists_170 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (ζ s) = σ s :=
    (h_exists_106.and_eventually h_loc_2327).mono fun s hs => by rw [← hs.2]; exact hs.1
  have prime_measure_eq_1 : ζ 0 ∈ closedBall (T γ).c (T γ).r :=
    isClosed_closedBall.mem_of_frequently_of_tendsto (h_exists_170.mono fun s hs => ball_subset_closedBall hs.1)
      (hζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h_mem_295 : ζ 0 ∈ ball (T γ).c (2 * (T γ).r) := closedBall_subset_ball (by linarith) prime_measure_eq_1
  have h_loc_19040 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (2 * (T γ).r) ∧ ContinuousAt ζ s :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds h_mem_295)).and
        (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt))
  have szp_100 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ W.Ω ∧ W.p (σ s) = ζ s ∧ ζ s ∈ (T γ).prime_quotient_substitution_relations ∧
      ContinuousAt ζ s := by
    filter_upwards [combine_arithmetic_bounds, h_loc_2327, h_loc_19040] with s hs lie_weight_generator hsn
    refine ⟨hs.1, hs.2.2 γ, lie_weight_generator, ⟨hsn.1, ?_⟩, hsn.2⟩
    rw [← lie_weight_generator]
    exact hW.2.1 _ (hs.2.2 γ)
  refine ⟨γ, ζ, ⟨hζ, h_mem_295, szp_100.mono fun s hs => hs.2.2.2.1⟩, prime_measure_eq_1, ?_⟩
  exact evaluation_chart_punctured_extension exists_bihomogeneous_coordinates hW (hT.1 γ).2.2 szp_100 (h_exists_170.mono fun s hs => hs.2.symm)

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
