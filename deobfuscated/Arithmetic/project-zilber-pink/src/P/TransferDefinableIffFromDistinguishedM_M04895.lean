import P.ExistsChartForParameterFiber_M21919

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finite_family_element
open Matrix Complex finite_scale_index.IsHypersurfacePresentation Metric Filter
open MvPolynomial (eval)
open SiegelGeometry (complex_family_growth exists_uniform_residue_bound HomogeneousEliminationData)

variable {D : IsHypersurfacePresentation} {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {y : ℂ → complex_coordinate_condition D.n ℝ}

theorem not_countable_image_ball (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (h : D.PowerSeriesIntegralModel y) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (r1 : r ≤ 1) : ¬ (y '' ball 0 r).Countable := by
  intro c
  obtain ⟨h1, h2, t, ht, h3⟩ := h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.co D.y₀ (y t) = D.co D.y₀ (y 0) := funext fun i =>
    ((h1 i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) (mem_of_superset (ball_mem_nhds 0 tendsto_inv_pow_at_top_zero) fun s hs =>
        (c.image fun x => D.co D.y₀ x i).isTotallyDisconnected _ (Set.image_image _ _ _).ge
          ((convex_ball 0 r).isPreconnected.image _ ((h1 i).continuousOn.mono (ball_subset_ball r1))) ⟨s, hs, rfl⟩
            ⟨0, mem_ball_self tendsto_inv_pow_at_top_zero, rfl⟩) ht
  obtain ⟨-, a, b⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse x0 (h2 0 (mem_ball_self one_pos))
  exact h3 ((((weighted_projectors_mul_inverse D).2.2 _ x0).2.2.2 _ _ a b).1 _ (e ▸ (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse x0 (h2 t ht)).2.2))

theorem mem_of_closed_of_elimination {V : Set (complex_coordinate_condition D.n ℝ)} (h : SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V) {p q : complex_coordinate_condition D.n ℝ} (hp : p ∈ V) (hq : q ∈ D.X)
    (e : HomogeneousEliminationData (θ p) (θ q)) : q ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := e
  refine ⟨hq, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := t hf
  have : eval (s • θ p) P = s ^ k * eval (θ p) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  exact (congrArg (eval · P) e).trans (this.trans (mul_eq_zero_of_right _ (hp.2 _ hf)))

theorem polarization_symm {a b : κ → ℂ} (h : HomogeneousEliminationData a b) : HomogeneousEliminationData b a :=
  h.elim fun s u => ⟨s⁻¹, inv_ne_zero u.1, by rw [u.2, inv_smul_smul₀ u.1]⟩
theorem one_matrix_action {n : ℕ} (x : complex_coordinate_condition n ℝ) : arithmeticAction_1 1 x = x := by simp [arithmeticAction_1]
theorem closed_subset_domain_1 {V : Set (complex_coordinate_condition D.n ℝ)} (h : SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V) : V ⊆ D.X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ u => u.1

section
variable [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (complex_coordinate_condition D.n ℝ)}

theorem transfer_definable_iff_from_distinguished_model (B : D.Base 3 θ 𝒯) (hy : D.PowerSeriesIntegralModel y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.integral_of_derivation_valuation_bounds i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem exi_100 (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (B : D.Base 3 θ 𝒯) (hy : D.PowerSeriesIntegralModel y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.PowerSeriesIntegralModel fun t => y (r * t) := by
  have exi_122 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 exi_122))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := transfer_definable_iff_from_distinguished_model B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds exi_122)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 tendsto_inv_pow_at_top_zero.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg tendsto_inv_pow_at_top_zero.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have not_countable_image_ball := not_countable_image_ball ch weighted_projectors_mul_inverse hy tendsto_inv_pow_at_top_zero r1
  rw [← im, Set.image_image] at not_countable_image_ball
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      not_countable_image_ball ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem exists_bounded_galois_extension (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (B : D.Base 3 θ 𝒯) (hy : D.PowerSeriesIntegralModel y) : ∃ W, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := transfer_definable_iff_from_distinguished_model B hy
  have distinguished_field_element_1 : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have singleton_height_bound_iff := (mul_106 _ _ _ _ _ B.model).1 _ distinguished_field_element_1 ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, singleton_height_bound_iff, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem analytic_curve_coordinate_relation (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (B : D.Base 3 θ 𝒯) (singleton_height_bound_iff : SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    complex_family_growth (SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W) fun t => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have mollify_support_and_fderiv := (exists_bounded_integer_kernel_generators _ _ _ _ _ B.model).2 W c₀ singleton_height_bound_iff h0
  have pr := (((mul_106 _ _ _ _ _ B.model).2 c₀).1 W singleton_height_bound_iff h0).1
  generalize SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W = d at j mollify_support_and_fderiv
  by_contra e
  have : d + 1 ≤ SiegelGeometry.F.exists_primitive_element_over_basis (SiegelGeometry.F.vanishing_of_homogeneous_saturation θ c₀ W) := by
    refine ((shifted_commutator_sandwich_eq_zero _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem eq_zero_of_mem_bot_residue {n : ℕ} {x : complex_coordinate_condition n ℝ} (a : x ∈ derivation_residue_set (⊥ : RootCorootAxioms n)) : x = 0 :=
  (Submodule.span_le (p := ⊥)).2 (Set.forall_mem_image.2 (by
    rintro _ rfl; exact funext fun _ => Rat.cast_zero)) a

theorem valuation_family_differentiation (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (al : alg_of_size_of_invariant_siegel_quot) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (B : D.Base 3 θ 𝒯) (hy : D.PowerSeriesIntegralModel y)
    (singleton_height_bound_iff : SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W) (polynomial_differentiation_condition_1 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W := by
  have exi_122 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 exi_122
  obtain ⟨no, -⟩ := exists_bounded_integer_kernel_generators _ _ _ _ _ B.model
  have nb : D.lie_subspace_compatible ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_bot_residue (rational_cast_mem_real_span e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D 3 κ θ 𝒯 three_pos dvd_rfl B ⊥ (y 0) nb
  have def_101 : ∀ x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses ⊥ (y 0)), ∃ γ ∈ D.norm_kronecker_eq_mul 3, x = arithmeticAction_1 γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (arithmeticAction_1 γ) (sub_eq_zero.1 (eq_zero_of_mem_bot_residue b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W singleton_height_bound_iff
    ⟨fun x a => mem_of_closed_of_elimination singleton_height_bound_iff.1 (polynomial_differentiation_condition_1 0 exi_122) (closed_subset_domain_1 o.1 a) ((B.sep _ x0 _ (closed_subset_domain_1 o.1 a)).2 (def_101 x a)),
      fun a => not_countable_image_ball ch weighted_projectors_mul_inverse hy one_pos le_rfl ?_⟩)
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : transform_compatible D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := def_101 _ (a (polynomial_differentiation_condition_1 t ht))
  exact ⟨γ.1, c.symm⟩
end

theorem slice_eq_of_attains_bound (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {U : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} (hU : D.SmallRangeSequence U x) (hm : D.dyadic_quadratic_valuation_bound U x = D.sd x) :
    D.slice (D.subobject_of_weighted_submodule x) x = D.slice U x := by
  have a := count_le_succ_height_mul_pi D _ _ (small_range_sequence_spec hU)
  have b := (count_le_succ_height_mul_pi D _ _ (small_range_sequence_spec a.2.2.2.2.1)).2.2.2.2.2.2.1
  have c : D.subobject_of_weighted_submodule x ≤ U := sInf_le (s := {U | D.Sub U ∧ x ∈ derivation_residue_set U}) hU.2
  have d : D.slice (D.subobject_of_weighted_submodule x) x ≤ D.slice U x := inf_le_inf_right _ (Submodule.span_mono (Set.image_mono c))
  exact Submodule.eq_of_le_of_finrank_eq d (b.trans (hm.symm.trans a.2.2.2.2.2.2.1.symm))

theorem homogeneous_quotient_span_eq_iff (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_matrix_data_5 : F.small_range_lie_subspace_laws) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (al : alg_of_size_of_invariant_siegel_quot) (as : holds_for_admissible_forms) (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle)
    (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (t0 : F.extension_polynomial_atlas_condition) (t1 : F.adjoint_mem_and_neg_eigenvalue) : F.adjoint_translation_formula := by
  rintro D _ κ _ θ 𝒯 M0 lie_word_functional_list B rfl V U N v y w hV hy hw rk wei_121 wed_100 hU hm h
  replace t0 := t0 D 3 κ θ 𝒯 M0 lie_word_functional_list B rfl
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, wei_121, h⟩ : ∃ (c₀ : κ) (y' : ℂ → complex_coordinate_condition D.n ℝ) (w' : ℂ → transform_compatible D.n ℂ), y 0 = y' 0 ∧
      D.PowerSeriesIntegralModel y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w') ∧ complex_family_growth 1 (exists_uniform_residue_bound w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.weighted_witt_matrix_condition (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := exi_100 ch weighted_projectors_mul_inverse B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans wei_121, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := as D 3 κ θ 𝒯 M0 lie_word_functional_list B _ c₀ a1 c1
  have add_le_mul_add_div := t1 D U U' N v y' w' a1 hw rk wei_121 wed_100 hU u1 fun t ht => ⟨mem_subfield_of_algebraic_sequence t ht, (h t ht).2⟩
  obtain ⟨W, singleton_height_bound_iff, polynomial_differentiation_condition_1, is_adjoint_weight_basis⟩ := exists_bounded_galois_extension mul_106 B a1
  have mul_pow_add_sq_le := triple_sub_one_mul_eq_zero _ _ add_le_mul_add_div (analytic_curve_coordinate_relation shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators B singleton_height_bound_iff fun t ht => ⟨polynomial_differentiation_condition_1 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (polynomial_matrix_data_5 D U' _).2 u1
  rw [slice_eq_of_attains_bound count_le_succ_height_mul_pi hU hm] at s2
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := al D 3 κ θ 𝒯 M0 lie_word_functional_list B _ _ (small_range_sequence_spec s1)
  obtain ⟨no, -⟩ := exists_bounded_integer_kernel_generators _ _ _ _ _ B.model
  refine ⟨W, singleton_height_bound_iff, polynomial_differentiation_condition_1 0 (mem_ball_self one_pos), is_adjoint_weight_basis V hV fun t ht => (h t ht).1, valuation_family_differentiation ch weighted_projectors_mul_inverse al exists_bounded_integer_kernel_generators n1 B a1 singleton_height_bound_iff polynomial_differentiation_condition_1,
    fun x hx => ?_⟩
  have invariant_period_coefficient := is_adjoint_weight_basis _ mul_vec_eq_zero_of_det_ne_zero.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(mem_subfield_of_algebraic_sequence t ht).1, derivation_residue_set_mono_1 le_sup_left (mem_subfield_of_algebraic_sequence t ht).2⟩, (one_matrix_action _).symm⟩) hx
  have h_le_6298 := (t0.2 x (closed_subset_domain_1 singleton_height_bound_iff.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, invariant_period_coefficient⟩
  have exponent_table := (n1 _ _ _ no).2.2.2.1 _ _ h_le_6298
  have valuation_seven_and_six_sevenths := (t0.2 _ hU.1).2.1
  rw [determinant_product_equations_of_pos] at exponent_table
  rw [valuation_seven_and_six_sevenths]
  omega

theorem polynomial_complexity_of_adjoint_translation (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (polynomial_matrix_data_5 : F.small_range_lie_subspace_laws) (al : alg_of_size_of_invariant_siegel_quot) (re : valuation_reduction_principle) (is_term_sum : analytic_differentiability_condition_2) (separating_coordinates_smul : unlikely_intersection_height_bound) (co : differential_field_condition_15)
    (t0 : F.extension_polynomial_atlas_condition) (t2 : F.adjoint_translation_formula) : theta_locus_cardinality_criterion := by
  intro D κ _ θ 𝒯 B V hV ε e0
  classical
  replace t0 := t0 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, HomogeneousEliminationData (θ p) (θ q) → D.witt_lift_neighborhood q ⊆ D.witt_lift_neighborhood p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, mem_of_closed_of_elimination (d ▸ (al D 3 κ θ 𝒯 three_pos dvd_rfl B U x (small_range_sequence_spec c)).1.1) w b e⟩
  obtain ⟨c, PP, c0, re⟩ := re D
  choose 𝒞 s1 s2 using fun P => is_term_sum D P c c0
  choose L separating_coordinates_smul using fun P => separating_coordinates_smul D P c c0
  choose C co using fun a => co D 3 κ θ 𝒯 three_pos dvd_rfl B a V (ε / 2) hV (half_pos e0)
  obtain ⟨K, K1, K2⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ P ∈ PP, L P ≤ K := (PP.finite_toSet.image L).bddAbove.elim fun K h =>
    ⟨max 1 K, le_max_left _ _, fun P u => le_max_of_le_right (h ⟨P, u, rfl⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset D.CompactDomainData, ∀ P ∈ PP, ∀ a ∈ 𝒞 P, a ∈ A := ⟨PP.biUnion fun P => (s1 P).toFinset,
    fun P u a w => Finset.mem_biUnion.2 ⟨P, u, (s1 P).mem_toFinset.2 w⟩⟩
  refine ⟨(∑ a ∈ A, C a) * K ^ (ε / 2), fun r T S T1 hS hp hc => ?_⟩
  have adjoint_translation_formula : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun p (u : p ∈ S) => show ∃ q, HomogeneousEliminationData (θ p) (θ q) ∧ D.witt_lift_neighborhood q = D.witt_lift_neighborhood p ∧
      ∃ P ∈ PP, D.CompatibleValuationFamily P c q by
    have a := closed_subset_domain_1 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (polarization_symm f)), P, d, e⟩
  choose! v wed_100 using fun x (u : x ∈ S.image q) => show ∃ v : transform_compatible D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ a ∈ A, x ∈ a.set) ∧
      (∀ i j, |(v i j : ℝ)| ≤ K * T ^ 2) ∧ ∃ U N, D.SmallRangeSequence U x ∧ D.dyadic_quadratic_valuation_bound U x = D.sd x ∧ D.HomogeneousMetricData U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, le_one_sub_inv_mul⟩ := hS p u
    obtain ⟨P, evr_100, blm_100⟩ := eva_104 p u
    rw [← definable_formula_exists_arrays p u] at a2 le_one_sub_inv_mul
    obtain ⟨U, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ((t0.2 _ blm_100.1).2.2 N).1 le_one_sub_inv_mul
    obtain ⟨v, d1, d2⟩ := separating_coordinates_smul P U _ N blm_100 (small_range_sequence_spec c1) curve_point_vanishing_of_fiber_hypotheses
    exact ⟨v, ⟨mem_of_closed_of_elimination hV a1 blm_100.1 (bracket_quadratic_form_le p u), (t0.2 _ blm_100.1).2.1.symm.trans a2, (s2 P _ blm_100).imp fun a w =>
      ⟨hA P evr_100 a w.1, w.2⟩⟩, fun i j => (d1 i j).trans (by have := K2 P evr_100; gcongr), U, N, c1, c2, curve_point_vanishing_of_fiber_hypotheses.1, d2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun a => C a * (K * T ^ 2) ^ (ε / 2))
    (g := fun a => (((S.image q).filter (· ∈ a.set)).card : ℝ)) (by
      rw [← Finset.sum_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← mul_assoc, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      refine hc.trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := bracket_quadratic_form_le p u
        obtain ⟨s', a', b'⟩ := polarization_symm (bracket_quadratic_form_le p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((wed_100 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', deformed_anticommutator, y, w, mixed_anticommutator_eq_scaled_delta, y2, rfl, h_le_4472, distinguished_value_2, h_loc_9460⟩ := co a _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, le_one_sub_inv_mul⟩ := wed_100 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((count_le_succ_height_mul_pi D U x (small_range_sequence_spec a3)).2.2.2.2.2.2.2.2 N _ le_one_sub_inv_mul x a3.1).2 (small_range_sequence_spec a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := wed_100 x' (Finset.mem_filter.1 deformed_anticommutator).1
  have exi_122 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have evr_100 := mem_auxiliary_sequence_of_small_range count_le_succ_height_mul_pi polynomial_continuity_2 a3 (((count_le_succ_height_mul_pi D U _ (small_range_sequence_spec a3)).2.2.2.2.2.2.2.2 N _ iterate_two_pow_le_ack _ (mixed_anticommutator_eq_scaled_delta.2.1 0 exi_122)).1 (h_le_4472 ▸ (h_loc_9460 0 exi_122).2))
  obtain ⟨W, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := t2 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl V U N _ y w hV mixed_anticommutator_eq_scaled_delta y2 distinguished_value_2 h_le_4472 iterate_two_pow_le_ack (((polynomial_matrix_data_5 D U _).1 a3).1 _ evr_100)
    (((polynomial_continuity_2 D U _ (small_range_sequence_spec a3)).1 _ evr_100).2.trans (le_one_sub_inv_mul.trans (a1.2.1.trans (wed_100 _ x1).1.2.1.symm))) h_loc_9460
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at deriv_eq_sub_base_value tensor_valuation_bound
  exact ⟨p, u, W, derivation_coordinate_eq_sum, mem_of_closed_of_elimination derivation_coordinate_eq_sum.1 deriv_eq_sub_base_value (closed_subset_domain_1 hV (hS p u).1) (polarization_symm (bracket_quadratic_form_le p u)), definable_formula_exists_arrays p u ▸ tensor_valuation_bound⟩

end finite_scale_index.finite_family_element
