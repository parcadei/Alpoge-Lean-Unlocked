import P.ExistsRingMapsWithNilpotentImages_M59891
import P.MatrixReductionOfAuxiliaryBounds_M01250

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.Ab
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open analytic_on_complex_ball (local_parameter)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (jacobian_matrix_identity : analytic_continuity_condition_9) {d : RationalAndLocalMatrixData D} {ι : Type}

theorem exists_eventually_zero_of_prod_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (prime_quotient_substitution_relations (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem nhds_within_eq_of_generation_bounds {S : Set (complex_coordinate_condition D.n ℝ)} (o : NumberFieldGenerationBounds D S) {x : complex_coordinate_condition D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem locally_path_connected_of_generation_bounds (c : holds_after_finite_extension.HomogeneousConePresentation D) {S : Set (complex_coordinate_condition D.n ℝ)} (o : NumberFieldGenerationBounds D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.ana_103.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((mem_eval_image_iff c (o x x.2).1).1 (nhds_within_eq_of_generation_bounds o x.2 ▸ (eval_aeval_sum_option x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include jacobian_matrix_identity
theorem jet_relation_finset_prod {k : ι → ℕ} {f f' : ι → differential_generation_condition D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (jacobian_matrix_identity D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem theta_pair_finset_sum {k : ℕ} {f f' : ι → differential_generation_condition D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (jacobian_matrix_identity D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit jacobian_matrix_identity in
theorem exists_multiple_of_eigenvalue_mem (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) [Fintype ι] {k : ι → ℕ} {f : ι → differential_generation_condition D} (h : ∀ i, FinitelyGeneratedRelAlgClosedBase D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → matrix_transformation_group D.n), (∀ b, ρ b ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ i, FinitelyGeneratedRelAlgClosedBase D (k i) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ b, ∀ i, ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k i) (f i) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k i) (f i) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.OrthogonalTripotentDecomposition 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k i) (f i) y
  have group_action_of_lie_data : (Ψ '' D.norm_kronecker_eq_mul 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := group_action_of_lie_data.fintype
  choose ρ h_loc_7310 rho_eq_of_mem_level_two using fun b : Ψ '' D.norm_kronecker_eq_mul 3 => b.2
  have dyadic_quadratic_valuation_bound := fun b i => ((uniform_bound_self_adjoint_integral_matrix D).2.2 _ (k i) _ (admissible_of_mem_level (h_loc_7310 b))).1 (h i).1
  have c1 : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ b, ∀ i, ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k i) (f i) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (rho_eq_of_mem_level_two ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k i) (f i) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((rho_eq_of_mem_level_two b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (rho_eq_of_mem_level_two b')))
  refine ⟨_, this, ρ, fun b => ⟨h_loc_7310 b, fun i => ⟨dyadic_quadratic_valuation_bound b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨pointwise_sum_mem _ fun b =>
    Finset.prod_fn Finset.univ (fun t => analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k (w t)) (f (w t))) ▸ (intertwining_condition D).prod_mem fun t _ => dyadic_quadratic_valuation_bound b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (h_loc_7310 b) a, funext fun y : D.X => (translate_arithmetic_action cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (h_loc_7310 b) a)
  have e : ∀ b i, ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k i) (f i) (arithmeticAction_1 δ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) y ^ k i * analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← translate_arithmetic_action cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (admissible_of_mem_level a) hy).1)).symm
  have exists_uniform_bound_of_bounded_displacement : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := matrix_action_mem_of_maps_le (admissible_of_mem_level (inv_mem a)) hy
    rw [← inverse_action_action δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (exists_uniform_bound_of_bounded_displacement.sum_comp fun b => ∏ t, analytic_on_complex_ball.height_estimate_of_quartic_duplication D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem exists_bivariate_lift_of_coeff_mem (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (complex_of_rooted_direction_system : theta_relations_field_condition) (f670928 : idempotent_component_hom) (id : analytic_differentiability_condition_5) (pf : indexed_substitution_condition) (transfer_definable_iff_from_distinguished_model : admissible_growth) (un : siegel_family_polynomial_condition) : compatible_etale_solutions_in_towers :=
    fun D K k r θ h_arg_1013 c θ' S ι _ j f o _ ex m eval_complexity_bound rk => by
  have := locally_path_connected_of_generation_bounds K.toHomogeneousConePresentation o
  obtain ⟨e, contract_wedge, -⟩ := f670928 D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → differential_generation_condition D := fun i => i.elim 1 f
  have s1 : ∀ γ, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have eval_extra_variable_mul : ∀ i, FinitelyGeneratedRelAlgClosedBase D (k * J i) (F i) := Option.rec ⟨(intertwining_condition D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := exists_multiple_of_eigenvalue_mem cn uniform_bound_self_adjoint_integral_matrix eval_extra_variable_mul
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at mul_pow_add_sq_le
  choose P hP component_mul_projection_apply using fun w => h_arg_1013.2.2.2.2 _ _ (mul_pow_add_sq_le w)
  have exists_alg_equiv_of_fixed_values := fun (d : RationalAndLocalMatrixData D) i f h => (transfer_definable_iff_from_distinguished_model D K _ f _ d.ok.1 ((pf D K k r θ h_arg_1013 _ d.ok.1 i).1 f h)).1 d rfl
  have paired_splitting_comparison := fun (d : RationalAndLocalMatrixData D) k f f' h => ((jacobian_matrix_identity D K d).2.2.2.1 k f f' h).2.2.2.1
  let PairedRepresentationBounds := fun x (G : complex_coordinate_condition D.n ℝ → Option ι → ℂ) => ∃ d, EtaleSolution K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', PairedRepresentationBounds x g → g =ᶠ[𝓝[D.X] x] g' → PairedRepresentationBounds x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (paired_splitting_comparison d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have is_term_eval_section : ∀ x ∈ S, ∃ g : B → complex_coordinate_condition D.n ℝ → Option ι → ℂ, (∀ b i, analytic_at_point D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, PairedRepresentationBounds x (g b)) ∧
      (∀ h, PairedRepresentationBounds x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => exists_alg_equiv_of_fixed_values d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (paired_splitting_comparison d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (paired_splitting_comparison d _ _ _ (theta_pair_finset_sum K jacobian_matrix_identity (fun b => jet_relation_finset_prod K jacobian_matrix_identity
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => add_le_mul_add_div b b' fun i => ?_⟩
    · rw [s1]
      exact jet_relation_finset_prod K jacobian_matrix_identity (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (germ_relation_iff_eventually_equal K jacobian_matrix_identity ((jacobian_matrix_identity D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (component_mul_projection_apply w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := exists_ring_maps_with_nilpotent_images K cn complex_of_rooted_direction_system jacobian_matrix_identity d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((germ_relation_iff_eventually_equal K jacobian_matrix_identity (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (automorphic_evaluation_eq cn (h_arg_1013.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, evr_100, -, -, blm_100⟩ := un D K k r θ h_arg_1013 e d d' θ' contract_wedge d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β evr_100
      exact ⟨b, (eventually_all.2 fun i => (paired_splitting_comparison d _ _ _ (hg b i) _).1 ((germ_relation_iff_eventually_equal K jacobian_matrix_identity ((blm_100 _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((germ_relation_iff_eventually_equal K jacobian_matrix_identity ((paired_splitting_comparison d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => exists_alg_equiv_of_fixed_values c _ _ (eval_extra_variable_mul i)
  obtain ⟨G, g1, g2⟩ := mono (PairedRepresentationBounds := PairedRepresentationBounds) (B := B) (fun x hx g g' a b => cg x g g' a (nhds_within_eq_of_generation_bounds o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := is_term_eval_section x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (nhds_within_eq_of_generation_bounds o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (nhds_within_eq_of_generation_bounds o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := is_term_eval_section x hx
    have homogeneous_relation_matrix := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := exists_eventually_zero_of_prod_zero (fun b' => ((analytic_iff_analytic_at_chart K.toHomogeneousConePresentation homogeneous_relation_matrix).1 (evr_100 b (i b'))).sub ((analytic_iff_analytic_at_chart K.toHomogeneousConePresentation homogeneous_relation_matrix).1 (a1 b' (i b'))))
        Finset.univ (((mem_eval_image_iff K.toHomogeneousConePresentation homogeneous_relation_matrix).1 (blm_100.and a2)).mono fun v ⟨p, q⟩ =>
          (exists_eq_of_mixed_moments _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((mem_eval_image_iff K.toHomogeneousConePresentation homogeneous_relation_matrix).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => auxiliary_height_bound b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [nhds_within_eq_of_generation_bounds o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (def_100 b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := par_102 h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (auxiliary_height_bound _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, eval_complexity_bound⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (paired_splitting_comparison c _ _ _ (hh (some i)) _).2 (nhds_within_eq_of_generation_bounds o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end finite_scale_index.analytic_matrix_data.Ab
