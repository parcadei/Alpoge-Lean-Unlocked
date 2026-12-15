import P.PeriodLatticeTransform_M23627
import P.UltrametricThetaTorsionCriterion_M65389
import P.Eval2SmulOfIsHomogeneous_M89575
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms MvPolynomial
open is_admissible_matrix.holds_for_admissible_forms.P (vanishing_transfers_to_residue_polynomial)

theorem filtered_section_field_comparison {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    has_polynomial_relation_on (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, local_pair_relation, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 local_pair_relation, fun z hz => ?_⟩
  have map_zeta_ratio_inv_action := mem_zeroLocus_iff.1 hz _ h
  rw [residue_weighted_subobject, ← eval_eq_eval_mv_eval', ← map_zeta_ratio_inv_action, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem uniformization_zero_locus_coordinates (polynomial_compatibility_14 : symplectic_action_continuity_condition) (f1 : constraint_indicator_product) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) {G : TranslatedThresholdFamily} {m d : Type} [Fintype m] [Fintype d] (U : siegel_uniformization_1 G m)
    {P : Ideal (MvPolynomial m ℂ)} (int_109 : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : analytic_coordinates_on (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, has_polynomial_relation_on (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (wei_121 : d → ℂ) (σ : (d → ℂ) → invariant_forms_submodule G),
    ∀ᶠ w in 𝓝 wei_121, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R local_pair_relation hR using t2
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [local_pair_relation j, j.elim])
  have bracket_quadratic_form_le : ∀ z ∈ zeroLocus ℂ P, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    vanishing_transfers_to_residue_polynomial k (hR j z hz)
  obtain ⟨wei_121, σ, evr_100, blm_100⟩ := map_ring_bifiltration_exp_mul_exp G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) int_109 bracket_quadratic_form_le fun w hw => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 bracket_quadratic_form_le w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
  exact ⟨wei_121, Prod.fst ∘ σ, ((analyticAt_fst.comp evr_100).eventually_analyticAt.and blm_100).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem projective_image_of_observable_filtration (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (f2 : joint_observable_filtration) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion Y θ 𝒯) (hW : SiegelGeometry.F.matrix_domain_condition Y (SiegelGeometry.F.exists_valuation_comparison_family θ) W) (hW' : SiegelGeometry.F.Closed_1 Y (SiegelGeometry.F.exists_valuation_comparison_family θ) W')
    {mixed_anticommutator_eq_scaled_delta : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : mixed_anticommutator_eq_scaled_delta ∈ W ∩ coordinate_locus Y θ 𝒰) (ny : mixed_anticommutator_eq_scaled_delta ∉ W') :
    ∃ j : Fin (SiegelGeometry.F.dim Y (SiegelGeometry.F.exists_valuation_comparison_family θ) W) → κ, analytic_coordinates_on (W ∩ coordinate_locus Y θ 𝒰) (fun x => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x ∘ j) ∧
      (∀ o, has_polynomial_relation_on (W ∩ coordinate_locus Y θ 𝒰) (fun x => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x ∘ j) fun x => coe_div_eq_coeff_div θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ coordinate_locus Y θ 𝒰, x ∈ W' → eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ coordinate_locus Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ mixed_anticommutator_eq_scaled_delta) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (local_approximation_bound.eval2_smul_of_is_homogeneous hG _ _)
  have dependent_pair_germ_bound : ∀ x, eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [SiegelGeometry.F.exists_intermediate_field_with_indep_generators, Finset.prod_div_distrib]
  have exists_factorial_unit_bound : ∀ x ∈ coordinate_locus Y θ 𝒰, eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    dependent_pair_germ_bound x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((mul_106 _ κ _ θ 𝒯 local_congruence_of_intertwining).2 c₀).1 W hW ⟨mixed_anticommutator_eq_scaled_delta, hy.1, nz _ hy.2⟩).1
  have rk := (shifted_commutator_sandwich_eq_zero κ _ pr).1
  rw [← (exists_bounded_integer_kernel_generators _ κ _ θ 𝒯 local_congruence_of_intertwining).2 W c₀ hW ⟨mixed_anticommutator_eq_scaled_delta, hy.1, nz _ hy.2⟩] at rk
  generalize SiegelGeometry.F.dim Y (SiegelGeometry.F.exists_valuation_comparison_family θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have prime_ideal_matrix_lift : ∀ x ∈ W ∩ coordinate_locus Y θ 𝒰, SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x ∈ zeroLocus ℂ (SiegelGeometry.F.vanishing_of_homogeneous_saturation θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : analytic_coordinates_on (W ∩ coordinate_locus Y θ 𝒰) fun x => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, dependent_pair_germ_bound, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => exists_factorial_unit_bound _ hy.2 (prime_ideal_matrix_lift _ hy _ e))
  have t2 : ∀ k, has_polynomial_relation_on (zeroLocus ℂ (SiegelGeometry.F.vanishing_of_homogeneous_saturation θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using filtered_section_field_comparison (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (prime_ideal_matrix_lift x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (prime_ideal_matrix_lift _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (prime_ideal_matrix_lift x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := filtered_section_field_comparison (j := j) (q := ∏ k ∈ 𝒰, X k) (mem_subfield_of_algebraic_sequence _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (exists_factorial_unit_bound x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (prime_ideal_matrix_lift x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, dependent_pair_germ_bound, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (prime_ideal_matrix_lift x a)⟩
theorem closed_family_limit_criterion {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {wei_121 : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 wei_121, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (local_pair_relation : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨tez_100, twm_100⟩, analytic_tensor_entry⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall wei_121 r ∩ f ⁻¹' S i ∪ (ball wei_121 r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball wei_121 r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball wei_121 r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => local_pair_relation
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds wei_121 tendsto_inv_pow_at_top_zero) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 analytic_tensor_entry
  exact ⟨w, i, twm_100, mem_of_superset (inter_mem (isOpen_ball.mem_nhds tez_100) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem valuation_bound_of_derivation_stability (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (polynomial_compatibility_14 : symplectic_action_continuity_condition) (f1 : constraint_indicator_product) (f2 : joint_observable_filtration) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (bracket_map_of_fixed_vector : analytic_differential_condition_12) (analytic_condition_of_graded_generators : differential_continuity_condition_36)
    (ub : UniformBounds_1) : G.polynomial_atlas_analytic_regularity := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' exists_bezout_on_zero_locus h0 _ local_orbit_comparison
  obtain ⟨c, hc⟩ := analytic_condition_of_graded_generators D
  obtain ⟨a, ρ, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := hc M
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, ny⟩ := Set.not_subset.1 exists_bezout_on_zero_locus
  have x1 : mixed_anticommutator_eq_scaled_delta ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := ultrametric_theta_torsion_criterion hB.model x1 (h0 mixed_anticommutator_eq_scaled_delta x1 ny)
  obtain ⟨U, -, h_mem_2487, hx, -⟩ := ub D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, int_109, hiff⟩ := (bracket_map_of_fixed_vector _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨mixed_anticommutator_eq_scaled_delta, hy1, mul_vec_eq_zero_of_det_ne_zero⟩
  obtain ⟨j, t1, t2, R, local_pair_relation, hR⟩ := projective_image_of_observable_filtration shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators f2 hB.model hW hW' s2 ⟨hy1, mul_vec_eq_zero_of_det_ne_zero⟩ ny
  generalize SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W = d at j t1 t2 R local_pair_relation hR ⊢
  have hxp : ∀ v, U.x v = coe_div_eq_coeff_div θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨wei_121, σ, b⟩ : ∃ (wei_121 : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 wei_121, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ coordinate_locus D.X θ 𝒰 ∧ SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨wei_121, σ, b⟩ := uniformization_zero_locus_coordinates polynomial_compatibility_14 f1 map_ring_bifiltration_exp_mul_exp U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := int_109 hz
      exact ⟨c.cd x, h_mem_2487 ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (coe_div_eq_coeff_div θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := int_109 hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨wei_121, σ, b.mono fun w h => ?_⟩
    have k := h_mem_2487.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  obtain ⟨w, γ, tez_100, twm_100⟩ := closed_family_limit_criterion b (f := fun w => c.pt (σ w)) (S := fun γ : D.norm_kronecker_eq_mul M => {x | arithmeticAction_1 γ.1⁻¹ x - y ∈ derivation_residue_set V})
    (fun γ => (derivation_residue_set V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.ana_103.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := local_orbit_comparison h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]; exact m.2⟩⟩) local_pair_relation
  have analytic_tensor_entry := twm_100.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually twm_100
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have exists_uniform_bound_of_bounded_displacement := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) analytic_tensor_entry.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((exists_uniform_bound_of_bounded_displacement _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (exists_uniform_bound_of_bounded_displacement _ analytic_tensor_entry.2.1).2.1]
  refine ⟨(exists_uniform_bound_of_bounded_displacement _ analytic_tensor_entry.2.1).1, fun k => tez_100 (analytic_tensor_entry.2.2.2 ▸ hR _ analytic_tensor_entry.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(exists_uniform_bound_of_bounded_displacement _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨local_approximation_bound.aeval_mem_valuation_subring_2 (NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, mul_inv_cancel, local_approximation_bound.one_matrix_action]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun analytic_tensor_entry.2.2.2 i).symm)⟩

end finite_scale_index.holds_after_finite_extension
