import P.HomogeneousTripleComparison_M17705

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem analytic_coordinate_germ_bound (G : ValuationGrowthHypotheses) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.ProjectiveImageCriterion X θ 𝒯)
    {T : ℂ → A} (curve_point_vanishing_of_fiber_hypotheses : DifferentiablePointGerm fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.matrix_domain_condition X (F.exists_valuation_comparison_family θ) W ∧ T 0 ∈ W ∧ (∀ V, F.Closed_1 X (F.exists_valuation_comparison_family θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        complex_family_growth (F.dim X (F.exists_valuation_comparison_family θ) W) fun t => F.exists_intermediate_field_with_indep_generators θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := G.f.siegel_field _ _ _ θ 𝒯 m
  have hW := shifted_commutator_sandwich_eq_zero (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (differentiable_germ_eval curve_point_vanishing_of_fiber_hypotheses P).eq_zero_or_eq_zero_of_mul_eq_zero (differentiable_germ_eval curve_point_vanishing_of_fiber_hypotheses P') h (convex_ball _ _).isPreconnected)
  have tez_100 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.exists_valuation_comparison_family θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, tez_100 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.complex_norm_data _ _ ((mul_106 i₀).1 _ hW ⟨_, tez_100 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.siegel_finiteness _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, tez_100 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨tez_100 t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem valuation_bound_inf_witt_lift (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : WittCoordinateLift (g + r)} (a1 : lie_subspace_compatible 𝔩 p) :
    ∃ 𝔥, SmallRangeSequence 𝔥 p ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ dyadic_quadratic_valuation_bound 𝔥 p + dyadic_quadratic_valuation_bound (𝔩 ⊓ witt_lie_lift 𝔲 p) p ≤ dyadic_quadratic_valuation_bound 𝔩 p + dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p := by
  obtain ⟨m1, dot_product_singleton_words, -⟩ := ((l.module_condition_1 g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have ad_cube_apply_eq_ad_apply := ((l.analytic_continuity_2 g r _ _ a1).2.2.2.1 _ (m1.exists_spanning_field_generators l)).1
  have number_field_polynomial_data_2 := fun 𝔨 (h : lie_subspace_compatible 𝔨 p) => ((l.analytic_continuity_2 g r _ _ dot_product_singleton_words).2.2.2.1 _ h).2.2.2.2 (le_normalizer_of_rational_blocks l 𝔲 h.2.1)
  obtain ⟨core_condition_22, linear_independence_eq⟩ := number_field_polynomial_data_2 _ a1
  obtain ⟨analytic_compatibility, number_field_eq⟩ := ((l.analytic_continuity_2 g r _ _ core_condition_22).2.2.2.1 _ (m1.exists_spanning_field_generators l)).2.2.2.2 (sup_le
    ((((l.module_condition_1 g r).2.2 _ a1.1).2.2.2.1 _ core_condition_22.2.1).1 core_condition_22) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (number_field_polynomial_data_2 _ ad_cube_apply_eq_ad_apply).2
  have power_growth_estimate_of_le_pow := dyadic_bound_mono (inf_le_inf_left (bounded_doubled_coordinates g 𝔲) (inf_le_left (a := 𝔩) (b := witt_lie_lift 𝔲 p))) p
  have polynomial_bound_by_sixth_power := dyadic_bound_mono (show bounded_doubled_coordinates g 𝔲 ⊔ 𝔩 ⊓ witt_lie_lift 𝔲 p ≤ (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) ⊓ witt_lie_lift 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right analytic_compatibility.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem exists_local_witt_lift (l : ComplexMatrixIdentities) {T₁ : ℂ → WittCoordinateLift (g + r)} (h : witt_curve_condition_1 T₁) {P : WittCoordinateLift (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → WittCoordinateLift (g + r), witt_curve_condition_1 T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, complex_family_growth a (exists_uniform_residue_bound T₁) → complex_family_growth a (exists_uniform_residue_bound T)) ∧ ∀ 𝔩 p, lie_subspace_compatible 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := exi_100 hP
  refine ⟨fun t => T₁ (ρ * t), ⟨differentiable_point_germ_restrict h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      analytic_curve_mem_locus l h a (r2 (T₁ · ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((analytic_on_unit_ball h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem eventually_ne_of_injective_fderiv {κ : Type} {f : ℂ → κ → ℂ} (h : DifferentiablePointGerm f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (analytic_at_cone_coordinates h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem metric_bound_of_matrix_hypotheses (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (a : differential_coordinate_value) : coordinate_derivative_condition := fun g =>
    ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (b.module_compatibility g)) (a.admissible_metric_condition g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO int_109 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.adm_100 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually hO.1)
  have c1 := differentiable_coordinate_germ b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := exists_local_witt_lift l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ compare_compatible_matrix_images D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, compare_compatible_matrix_images Z.β (co M p) i ≠ 0 ∧ compare_compatible_matrix_images Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((eventually_ne_of_injective_fderiv c1 hc).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 D.α) hi)).and
      ((eventually_all.2 fun i => (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β) (hO.2 i).1).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) int_109))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := differentiable_coordinate_germ b hT M
  have curve_point_vanishing_of_fiber_hypotheses : DifferentiablePointGerm fun t => D.θ (T t) := differentiable_germ_monomial_map c2 D.α
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := analytic_coordinate_germ_bound G (θ := D.θ) D.model curve_point_vanishing_of_fiber_hypotheses fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have integer_ring_criterion_of_saturation : DifferentiablePointGerm fun t => F.exists_intermediate_field_with_indep_generators D.θ i₀ (T t) := fun i => (curve_point_vanishing_of_fiber_hypotheses i).fun_div (curve_point_vanishing_of_fiber_hypotheses i₀) fun t h => (h1 t h).1.2
  have curve_point_bound_of_auxiliary_bounds : DifferentiablePointGerm fun t => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_le_6298 := (G.f.siegel_polynomial_condition_4 _ _ _ _ _ integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds invariant_period_coefficient).2 fun j => exists_polynomial_of_pointwise_algebraicity k integer_ring_criterion_of_saturation (f := fun t => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (T t) j)
    (fun _ => curve_point_bound_of_auxiliary_bounds j) fun t ht => algebraic_over_coordinate_ratios (x := D.θ (T t)) (h1 t ht).1.2
      (((b.matrix_admissibility g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have iterate_two_pow_le_ack := a3 (0 + dyadic_quadratic_valuation_bound 𝔩 (T 0)) _ (family_growth_of_difference_mem G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => difference_mem_degree_cover l h a1 a2) h_le_6298
  have le_one_sub_inv_mul := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_le_6298
  obtain ⟨𝔥, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := valuation_bound_inf_witt_lift l D.symm a1
  have mixed_sum_le_cube := (ha r 𝔲 D).2 _ _ n1 power_growth_estimate_of_le_pow
  have triple_mul_le_cube := dist_le_of_observable_family_close.finrank_eq_lift_bound l (ha r 𝔲 D) a1.1
  have continuity_condition_9 : D.is_subalgebra_orbit_image _ := ⟨_, _, n1, power_growth_estimate_of_le_pow, rfl⟩
  refine ⟨W, tez_100, twm_100, analytic_tensor_entry V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.support_bound_mono G (((ha r 𝔲 D).1.least τ
    (closed_subset tez_100.1 hτ)).2 ⟨continuity_condition_9, analytic_tensor_entry _ ((ha r 𝔲 D).1.sub _ continuity_condition_9).1.1 (fun t h => mem_orbit_closure_of_mem _ (auxiliary_set_mono polynomial_bound_by_sixth_power _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [dist_le_of_observable_family_close.mollify_support_and_fderiv, dist_le_of_observable_family_close.exists_valuation_comparison_family] at mixed_sum_le_cube triple_mul_le_cube ⊢
  omega
end is_admissible_matrix
