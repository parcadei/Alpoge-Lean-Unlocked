import P.TaggedMatrixPreservation_M38515
import P.LieExtensionCompatibility_M74168
import P.FieldRangeLeOfRatiosGenerate_M72342

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.P
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open is_admissible_matrix.holds_for_admissible_forms.P (exists_finite_analytic_family_1 analytic_at_mv_polynomial_eval_of_coords analytic_at_polynomial_eval analytic_coordinates_reindex coordinate_condition_reindex eq_zero_of_inverse_eval vanishing_transfers_to_residue_polynomial)
open Matrix Complex Filter Topology Metric
variable {G : TranslatedThresholdFamily} {m : Type} [Fintype m] (U : siegel_uniformization_1 G m)

theorem analytic_invariant_function_property {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}
    (hS : InvariantPrincipalOpenData h S Γ) (F : conjugate_point_condition G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, exists_rational_matrix_polynomials γ p.2) = F p)
    (hE : ∀ β, Lift h S β → entire_function_condition fun u => F (β u)) : has_polynomial_relation_on S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := exists_finite_analytic_family_1 h (derivation_bound_of_polynomial_system S F) (analytic_differential_hypothesis_holds d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, evr_100, blm_100, def_100⟩ := exists_finite_analytic_family_2 hS hF hw
    refine ⟨r, hr, _, evr_100.image _, ?_, def_100⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((blm_100 σ hσ).2 x hx))
      (analyticAt_id.prod ((blm_100 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, evr_100, blm_100, def_100⟩ := exists_finite_conjugate_family complex_matrix_analytic_condition hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (blm_100 β hβ)
    obtain ⟨M, hM⟩ := (evr_100.image C).bddAbove
    refine ⟨|M|, fun u u1 mem_subfield_of_algebraic_sequence v wed_100 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := def_100 u (by linarith) v wed_100
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 mem_subfield_of_algebraic_sequence).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem analytic_at_chart_coordinates (f : right_index_finset G → m) {v : invariant_forms_submodule G} (wed_100 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.ana_103 v wed_100) (f p)

theorem exists_local_coordinate_inverse (f : right_index_finset G → m) {v : invariant_forms_submodule G} (wed_100 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : invariant_forms_submodule G → invariant_forms_submodule G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := complex_matrix_differential_condition _ _ v (analytic_at_chart_coordinates U f wed_100) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact wed_100))

theorem analytic_coordinates_of_injective_deriv (fill : SiegelGeometry.zilber_pink_height_bound_1) (f : right_index_finset G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, uniformization_ideal_condition U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, wed_100, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analytic_at_mv_polynomial_eval_of_coords (U.ana_103 y hy) b) hc wed_100 ?_
    filter_upwards [(analytic_at_mv_polynomial_eval_of_coords (U.ana_103 v wed_100) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds wed_100] with y mixed_anticommutator_eq_scaled_delta y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left mixed_anticommutator_eq_scaled_delta
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (right_index_finset G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (right_index_finset G)) _ pr rfl
    (joint_observable_filtration_holds m _ _ (f ∘ e) pr (analytic_coordinates_reindex (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => coordinate_condition_reindex (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := exists_local_coordinate_inverse U f hv1 hi
    refine eq_zero_of_inverse_eval (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, residue_weighted_subobject P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, residue_weighted_subobject, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v wed_100 => ?_)
    rw [← ev]
    exact hP v wed_100
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.ana_103.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, wed_100, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v wed_100 (ball_subset_closedBall b)
    exact ⟨_, k, (U.der_100 γ hγ v wed_100).2⟩
  · rintro _ ⟨v, wed_100, rfl⟩ -
    let L : (Fin (Fintype.card (right_index_finset G)) → ℂ) →L[ℂ] invariant_forms_submodule G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using wed_100)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.ana_103 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.ana_103 v wed_100).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', ist_101⟩ := U.scalar_eq_zero_of_tangent_relation v wed_100
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at ist_101
    rw [d2.fderiv]
    intro a b k
    have shifted_commutator_sandwich_eq_zero : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have mul_106 : L a = L b := ist_101 (by simp only [ContinuousLinearMap.comp_apply, shifted_commutator_sandwich_eq_zero])
    funext i
    simpa [L] using congrFun mul_106 (e i)

theorem invariant_analytic_descent {P} (f : right_index_finset G → m) (int_109 : uniformization_ideal_condition U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ v) = φ v) (ht : SublatticeShiftAndTailConditions U φ) : has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) φ := by
  choose R local_pair_relation hR using exists_polynomial_relation_of_etale analytic_comparison_property_holds_1 analytic_continuity_holds constraint_indicator_product_2 joint_observable_filtration_holds binary_cubic_value_holds G m U P f int_109
  obtain ⟨Q, hQ⟩ := analytic_continuity_holds _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [local_pair_relation j, j.elim])
  have exists_local_modular_solution : ∀ p ∈ local_trivialization_of_constant_fibers U Q, Com_101 U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, adjoint_relation_of_local_coordinates, hT⟩ := analytic_invariant_function_property (exists_divisor_of_box_dimension G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : conjugate_point_condition G (right_index_finset G) Empty => p.2.1) (hφ _ (exists_local_modular_solution p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (exists_local_modular_solution p hp).2.1) fun β hβ => ht _ (coordinate_derivative_of_simple_root G m _ Empty U Q _ β exists_local_modular_solution hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) adjoint_relation_of_local_coordinates,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => residue_weighted_subobject (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v wed_100 => analytic_at_polynomial_eval (analytic_at_chart_coordinates U f wed_100) (hφ v wed_100) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := exists_local_coordinate_inverse U f hv1 hi
  filter_upwards [a1, (analytic_at_chart_coordinates U f hv1).continuousAt.eventually a2.eventually_nhds] with v evr_100 blm_100
  simp only [residue_weighted_subobject, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    blm_100.self_of_nhds.1.prod analyticAt_const, by simp only [evr_100], ?_⟩
  filter_upwards [blm_100, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact vanishing_transfers_to_residue_polynomial k this
  · exact j.elim

theorem exists_pullback_graph_subgroup (fill : SiegelGeometry.zilber_pink_height_bound_1) : ArithmeticMatrix.graded_vanishing_filtration_bound_1 := by
  intro G m _ U P Λ φ int_109 hc le group_action_of_lie_data ana_103 inv ht
  obtain ⟨v, wed_100⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => int_109.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), int_109.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.scalar_eq_zero_of_tangent_relation v wed_100
  let V : siegel_uniformization_1 G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.valuation_compatibility_holds_2 γ (le h), fun γ h => U.der_100 γ (le h), U.ana_103, U.scalar_eq_zero_of_tangent_relation, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, act_on_analytic_coordinates (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.der_100 _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((analytic_criterion G y).2 _ (U.valuation_compatibility_holds_2 _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((analytic_criterion G y).2 γ (U.valuation_compatibility_holds_2 γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : siegel_uniformization_1 G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.valuation_compatibility_holds_2, fun γ h y i =>
    ⟨(V.der_100 γ h y i).1, by rw [inv γ h y i, (U.der_100 γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (ana_103 y i) (analyticAt_pi_iff.1 (U.ana_103 y i))), fun y i => (U.scalar_eq_zero_of_tangent_relation y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, analytic_coordinates_of_injective_deriv V' fill (some ∘ f) hc wed_100 hf
    (Option.rec (invariant_analytic_descent V f int_109 hc wed_100 hf ana_103 inv ht) (exists_polynomial_relation_of_etale analytic_comparison_property_holds_1 analytic_continuity_holds constraint_indicator_product_2 joint_observable_filtration_holds binary_cubic_value_holds G m U P f int_109))⟩
end finite_scale_index.holds_after_finite_extension.P
