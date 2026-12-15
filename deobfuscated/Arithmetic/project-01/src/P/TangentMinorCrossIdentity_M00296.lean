import P.FinrankAdjoinLeCardOfGaloisLabels_M55950
import P.ExistsAlgebraicallyClosedLift_M82539
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.DominatesAckermann
open MvPolynomial IntermediateField E291425 Matrix AlgebraicCoordinates_1.admissible_local_sections AlgebraicCoordinates_1.W
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield Lift TorusCoordinateRealization polynomial_descent_of_iterate continuous_differential_condition)
noncomputable section

theorem tangent_minor_cross_identity {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem intermediate_field_polynomial_criterion_15 : polynomial_field_extension_condition_2 := by
  intro _ homogeneous_descent_of_ratio_generation exists_independent_iterated_preimage base germ_rigidity_of_local_constancy root κ Ω _ _ _ _ _ _ f d2 kt h_arg_6767 b m ι q φ n vanishing_of_monomial_relations g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := ofl_100 g.vanishing_of_monomial_relations
  choose φ' hφ using fun j => eventually_plane_integral_estimate (φ j) (g.exists_small_power_specialization j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := ValuedFieldExtensions_6.D.exi_109 (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (polynomial_expression_bound_map_of_monomials M₀ h0).cont_diff_at_complex_linear_apply w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ algebraic_independent_comparison _ hw
  have K := addition_formula_derivatives homogeneous_descent_of_ratio_generation h_arg_6767.subtype g.differential_span_of_derivation_stability h0 h3 hw ht
  have p0 := (g.differential_span_of_derivation_stability.pr 0).2
  have mem : point_lies_in_open f b (map (algebraMap Ω W) (q 0)) := initial_point_mem_open_of_bounded_chain (map_polynomial_family homogeneous_descent_of_ratio_generation (IsScalarTower.toAlgHom κ Ω W) g.differential_span_of_derivation_stability)
  have ev : eval (field_range_le_of_ratios_generate (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((witt_lift_and_cartier_image t _).symm.trans (by rw [p0.on, map_zero]))
  have reindex_sigma_of_admissible : AlgebraicIndependent κ (field_range_le_of_ratios_generate (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (dvd_of_common_eval_zero p0
    (it.eq_zero_of_aeval_eq_zero _ ((witt_lift_and_cartier_image t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have base_bound_of_witness : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), field_range_le_of_ratios_generate (fun i => (polynomial_expression_bound_map_of_monomials M₀ h0).pull (ι 0 i)) s =
    field_range_le_of_ratios_generate (ι 0) ((polynomial_expression_bound_map_of_monomials M₀ h0).cont_diff_at_complex_linear_apply s) := fun L _ _ s => _root_.funext fun i => (polynomial_expression_bound_map_of_monomials M₀ h0).aeval_pull s _
  have co := fun l Ψ a ψ c => homogeneous_triple_comparison (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (polynomial_expression_bound_map_of_monomials M₀ h0).is_homogeneous_pull (p0.hom.1 i)) (Nat.mul_pos one_pos p0.localized_indicator_weight_sub_eq) hw a
  rw [base_bound_of_witness, ← ht] at co
  generalize field_range_le_of_ratios_generate (ι 0) t = x at K ev reindex_sigma_of_admissible co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (k := κ) (y := x) (y' := f.cont_diff_at_complex_linear_apply x) (((RingHom.injective_iff_ker_eq_bot _).1 reindex_sigma_of_admissible).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (algebraic_independent_comparison f reindex_sigma_of_admissible)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : DifferentialLieComparison κ 2), σ ∘ G.cont_diff_at_complex_linear_apply x = G.cont_diff_at_complex_linear_apply (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).cont_diff_at_complex_linear_apply x := fun l => by
    induction l with
    | zero => exact (f.pow_apply_eq_iterate_1 0 x).symm
    | succ l ih => rw [DifferentialLieComparison.pow_succ_composition, DifferentialLieComparison.composition_apply, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨tez_100, twm_100⟩ := exists_independent_iterated_preimage κ W f d2 b x reindex_sigma_of_admissible
  obtain ⟨l, analytic_at_of_local_condition, hl⟩ := twm_100 Φ (congrFun hΦ) Φ.bijective
  have hx := exists_uniform_valuation_bound_of_is_algebraic l
  have hq : Q ∣ up W (f.pow l) (exists_map_of_cone_preserving _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := reindex_sigma_of_admissible.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ exists_intermediate_field_with_indep_generators x ∪ eval_two_relation_of_algebraic_coefficients Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.pow_apply_eq_iterate_1, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((exists_scalar_multiple_of_fixed σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [up_zero, e.2]; exact dvd_mul_left _ _)
  have weighted_projectors_mul_inverse : w 0 / w 1 ∈ is_algebraic_of_mem_adjoin_1 κ (exists_intermediate_field_with_indep_generators x) := quadratic_form_sub_le (Set.union_subset (mem_period_sub_iff _) fun c e => mem_closure_iff_is_algebraic.2 ((tez_100 Q mem ev).1 c e))
    (mem_closure_iff_is_algebraic.2 (is_algebraic_of_finite_orbit (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, h_arg_11094, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, h_arg_10458, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, h_arg_14000, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, DifferentialLieComparison.iterate_add_1, DifferentialLieComparison.composition_apply, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (exists_map_of_cone_preserving Ψ) hq
    rw [cone_map_up, MvPolynomial.map_map] at this
    rw [DifferentialLieComparison.iterate_add_1, up_comp]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.iterate_degree l ▸ d2.trans (Nat.le_self_pow analytic_at_of_local_condition.ne' _)
  have local_condition_of_not_dvd : Transcendental κ (w 0 / w 1) := (transcendental_div_of_algebraic_independent hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := exists_algebraically_closed_lift (f.pow l) reindex_sigma_of_admissible hx
  obtain ⟨u, hu⟩ := sj (quadratic_form_sub_le (real_parameter_estimate _) weighted_projectors_mul_inverse)
  have h_mem_2441 : u ∈ is_algebraic_of_mem_adjoin_1 κ (exists_intermediate_field_with_indep_generators x) := (saturation_of_divisor_data j).1 (by rwa [image_frame_representatives, hu])
  have h_loc_16790 : Transcendental κ u := fun h => local_condition_of_not_dvd (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ is_algebraic_of_mem_adjoin_1 κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := van_200 (κ := κ) hw ((polynomial_expression_bound_map_of_monomials M₀ h0).differential_lie_comparison (local_number_field_estimate h_arg_6767.subtype h_arg_10458)) (by
      have := (saturation_of_divisor_data j).2 h
      rwa [Set.image_singleton, hj, hu, tangent_minor_cross_identity z₁ k₁, ht, ← DifferentialLieComparison.composition_apply] at this)
    obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, DifferentialLieComparison.composition_apply, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) analytic_at_of_local_condition (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, base_iff_eval_zero, base_iff_eval_zero]
        exact base κ L (f.pow l) dl x ψ u ⟨li, mem_closure_iff_is_algebraic.1 h_mem_2441, h_loc_16790, mem_closure_iff_is_algebraic.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [base_bound_of_witness, linear_fraction_apply, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (not_forall_base_of_transcendental local_condition_of_not_dvd (quadratic_form_sub_le (real_parameter_estimate _) weighted_projectors_mul_inverse) fun y => add_le_mul_add_div y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F vanishing_of_monomial_relations ⟨d2, f.hom, f.common_zero_eq_zero⟩ analytic_at_of_local_condition (_root_.funext (f.pow_apply_eq_iterate_1 l))
    (germ_rigidity_of_local_constancy κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] vanishing_of_monomial_relations ⟨dl, (f.pow l).hom, (f.pow l).common_zero_eq_zero⟩ li (fun r hr => ?_)
      (adjoint_positivity_criterion j (homogeneous_system_of_integral_extension it h_arg_6767.subtype g.homogeneous_system_of_integral_extension ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine mem_closure_iff_is_algebraic.1 (exists_rescaled_parameter_bounds (mt mem_closure_empty_iff_algebraic.1 h_loc_16790) h (Set.Subset.trans ?_ (quadratic_form_sub_le (frame_subset_closure_ratios x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [mem_period_sub_iff _ hr, quadratic_form_sub_le (image_frame_subset_adjoin_frame (f.pow l) x0) (by
      have := (saturation_of_divisor_data ψ).2 h_mem_2441
      rwa [image_frame_representatives, show ψ ∘ x = (f.pow l).cont_diff_at_complex_linear_apply x from _root_.funext li.app] at this), h_mem_2441]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (tangent_minor_cross_identity z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨h_arg_10458, e1⟩, h_arg_11094, hu.trans (tangent_minor_cross_identity z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨h_arg_14000, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (tangent_minor_cross_identity z₂ k₂))⟩, h_arg_10458, e1⟩⟩

end
end AlgebraicCoordinates_1.DominatesAckermann
