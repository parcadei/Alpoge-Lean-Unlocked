import P.ExistsValuationAdaptedCoordinates_M41494
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.SiegelPolynomialCharts
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms finite_scale_index.holds_after_finite_extension finite_scale_index.L NormedSpace
def descent_polynomial_specialization_condition : Prop := indexed_box_principle fun D M _ _ θ => ∀ W, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W →
  ∃ (B : Set (complex_coordinate_condition D.n ℝ)) (h : complex_coordinate_condition D.n ℝ → ℂ) (U : RootCorootAxioms D.n), B ⊆ W ∧ h ∈ SiegelGeometry.F.exists_valuation_comparison_family θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) B) ∧ D.root_algebra_compatibility B ∧
    (∀ y ∈ B, D.ultrafilter_bounded U y ∧ B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ ∀ f, D.DifferentiablePointGerm f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.norm_kronecker_eq_mul M, ∃ 𝓡 : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, arithmeticAction_1 γ y ∈ B) ∧ N.AnalyticDerivatives.local_section_family_1 𝓡 block_mem_lie_algebra_iff ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (arithmeticAction_1 γ x) = 0) → ∀ y ∈ B, ∀ z ∈ derivation_residue_set U, ∀ γ ∈ Γ,
        F (arithmeticAction_1 γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem polynomial_descent_of_valuation (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : matrix_inv_and_det_derivative_formulas) (key : arithmetic_family_specialization_condition) (finite_criterion_of_specialization : adjoint_span_continuity_condition) (analytic_condition_of_graded_generators : differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) (bracket_map_of_fixed_vector : analytic_differential_condition_12) (analytic_continuity_13 : holds_after_finite_extension.differential_subfield_condition) (matrix_parameter_continuity : holds_after_finite_extension.analytic_continuation_condition_13)
    (weighted_support_of_submodule_expr : holds_after_finite_extension.analytic_continuity_condition_12) (mon : holds_after_finite_extension.lattice_pair_integral_polynomial_condition) (ub : UniformBounds_1) : descent_polynomial_specialization_condition := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := analytic_condition_of_graded_generators D
  obtain ⟨a, ρ, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne mixed_anticommutator_eq_scaled_delta (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := ultrametric_theta_torsion_criterion hB.model (hWs _ hy1) h0
  obtain ⟨U, -, h_mem_2487, hx, sep, -⟩ := ub D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := bracket_map_of_fixed_vector _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, int_109, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨mixed_anticommutator_eq_scaled_delta, hy1, mul_vec_eq_zero_of_det_ne_zero⟩
  have hxp : ∀ v, U.x v = coe_div_eq_coeff_div θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have h_mem_2216 : ∀ y ∈ coordinate_locus D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = coe_div_eq_coeff_div θ c₀ 𝒰 y := fun y h =>
    ⟨h_mem_2487 ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, h_loc_8795⟩ := weighted_support_of_submodule_expr _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := int_109 hz
    exact ⟨_, (h_mem_2216 y hy).1, (h_mem_2216 y hy).2⟩
  have hO := fun p hp => h_mem_2487.subset (hS p hp).1.2.1
  have ac := fun (γ : D.norm_kronecker_eq_mul M) p hp => (congrArg c.pt (act_on_analytic_coordinates_eq γ (hO p hp).1)).trans (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval _ _ _ S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := finite_criterion_of_specialization D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval
  obtain ⟨Φ, hΦ, h_loc_3015⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_loc_3015
  have h_mem_1894 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have ana_103 := fun f hf p hp => ((integral_of_derivation_valuation_bounds f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have add_le_mul_add_div : ∀ γ x, projective_line_zero_count (R.ρ γ) *ᵥ x = arithmeticAction_1 γ.1 x := fun γ x => congrArg (projective_line_zero_count · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.eq_zero_of_mem_kernel y hy).1, (hV.eq_zero_of_mem_kernel y hy).2, fun f hf z => ?_⟩, Γ.map (D.norm_kronecker_eq_mul M).subtype,
    Subgroup.map_subtype_le _, hypersurface_bound_of_jacobian R, ?_, exists_valuation_adapted_coordinates u1 mem_subfield_of_algebraic_sequence D.mem (fun γ => r1 γ ▸ mul_ad_eq_ad_mul (NaturalScalarFamilyCondition.admissible_of_mem_level γ.2))
      fun w => ⟨_, (r2 w).trans (ad_smul_of_comm_ring _ _).symm⟩, fun F hF x z => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_1894 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_1894 p hp, (h_loc_3015 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_loc_3015 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_loc_8795 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (h_mem_2216 y h3).1 (hpx.trans (h_mem_2216 y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact matrix_parameter_continuity _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨ana_103 f hf p hp, ana_103 f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, tendsto_inv_pow_at_top_zero, 𝓑, -, evr_100, blm_100⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := blm_100 p hp (mem_ball_self tendsto_inv_pow_at_top_zero)
    have m := (evr_100 σ hσ).2 _ (mem_ball_self tendsto_inv_pow_at_top_zero)
    have t := ((evr_100 σ hσ).1 _ (mem_ball_self tendsto_inv_pow_at_top_zero)).continuousAt
    have t1 := (((analytic_criterion _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 tendsto_inv_pow_at_top_zero) fun w hw => hcov.der_100 γ hγ _ ((evr_100 σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (exists_rational_matrix_polynomials γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.ana_103.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (analytic_continuity_13 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (ana_103 f hf p hp).restrictScalars) ⟨p.1, fun w => exists_rational_matrix_polynomials γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.der_100 δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (add_le_mul_add_div δ _)).symm.trans (conjugate_matrix_action_bound key hcov hconn hF (fun γ m => add_le_mul_add_div γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (ad_mem_of_mem_derivation_residue (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (matrix_to_derivation_polynomial D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (inv_height_bound_iff_mul_mem (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => ad_injective_1 D.mem (by
    rw [ad_mul_vec_eq_commutator, h2, sum_mulVec, ad_sum_1]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, ad_smul_of_comm_ring, sub_mulVec, one_mulVec, ad_sub_1, show inv_height_bound_iff_mul_mem (γ j) = exists_congruent_lift_of_small_coordinates ℚ (γ j) from rfl,
        congruent_lift_transformation (NaturalScalarFamilyCondition.admissible_of_mem_level (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [ad_mul_vec_eq_neg_swap, ad_rat_cast_2, e, show exists_positive_trace_ratio (∑ j, t j • (inv_height_bound_iff_mul_mem (γ j) - 1)) = ∑ j, (t j : ℝ) • (exists_congruent_lift_of_small_coordinates ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.der_100 β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem polynomial_criterion_of_projectors (ch : N.analytic_matrix_condition_17) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (al : alg_of_size_of_invariant_siegel_quot) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (sum_range_mul_projector : descent_polynomial_specialization_condition) : polynomial_vanishing_transfer_1 := fun D M κ _ θ 𝒯 M0 lie_word_functional_list hB => by
  have a1 : ∀ x : complex_coordinate_condition D.n ℝ, arithmeticAction_1 1 x = x := fun x => (congrArg (· *ᵥ x) matrix_lift_one).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.lie_subspace_compatible ⊤ D.y₀ := ⟨NaturalScalarFamilyCondition.base_point_mem_1, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
    have hW := (al D M _ θ 𝒯 M0 lie_word_functional_list hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, complex_coordinate_components, k⟩ := sum_range_mul_projector D M _ θ 𝒯 M0 lie_word_functional_list hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 lie_word_functional_list hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, abv_100⟩ := (coordinate_bound_of_growth D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y := by
      have := Set.image_mono (f := arithmeticAction_1 γ⁻¹) (show D.X ⊆ _ from fun x m => abv_100 ⟨m, mem_derivation_residue_set_top⟩)
      rwa [(NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem hγ)).2, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action] at this
    obtain ⟨F, hF, e⟩ := exists_exponential_counting_parameters ch complex_coordinate_components P
    obtain ⟨z₁, ist_101, e1⟩ := exists_adjoint_exp_parameter polynomial_continuity_2 t.1 (h7 hx)
    obtain ⟨z₂, ite_101, e2⟩ := exists_adjoint_exp_parameter polynomial_continuity_2 t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (NaturalScalarFamilyCondition.admissible_of_mem_level (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem ist_101))
      y hy _ ite_101 1 (one_mem _)
    rw [a1, e1, mulVec_neg, ad_neg_2, mulVec_mulVec y, mul_eq_one_comm.1 (exp_neg_mul_exp _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, Γ, -, 𝓡, st, complex_coordinate_components, k⟩ := sum_range_mul_projector D M _ θ 𝒯 M0 lie_word_functional_list hB _ hW
  refine ⟨B, h, U, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, fun y hy => ⟨(polynomial_matrix_data_1 y hy).1, (polynomial_matrix_data_1 y hy).2.1, (polynomial_matrix_data_1 y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := exists_exponential_counting_parameters ch complex_coordinate_components P
  obtain ⟨w, i, e1⟩ := exists_adjoint_exp_parameter polynomial_continuity_2 (polynomial_matrix_data_1 y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((polynomial_matrix_data_1 y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end finite_scale_index.H.SiegelPolynomialCharts
