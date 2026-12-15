import P.FieldRangeLeOfRatiosGenerate_M72342
import P.CardLeOfLocalFamilyGrowth_M82588
import P.EventuallyAndOfFieldExtensions_M17692
import P.ScaledMulMemFiltration_M32929
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open SiegelGeometry (HomogeneousEliminationData complex_family_growth)
variable {D : IsHypersurfacePresentation} {M : ℕ}

theorem ultrametric_theta_torsion_criterion {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ coordinate_locus X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.exists_bounded_eliminant_of_invariant_family y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem analytic_continuity_of_lie_and_siegel (n1 : exists_symplectic_action_with_shift) (t1 : SiegelGeometry.extension_elimination_condition) : admissible_forms_of_analytic_hypotheses := by
  intro analytic_condition_of_graded_generators mixed_sum_le_cube analytic_condition_6 continuity_condition_11 core mon top bounded_algebraic_integer_of_matrix_bounds ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ analytic_at_orbit_coordinates h0
  classical
  obtain ⟨c, hc⟩ := analytic_condition_of_graded_generators D
  obtain ⟨a₀, ρ₀, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have exists_uniform_bound_of_bounded_displacement := fun t ht => c.bij.2 _ (analytic_at_orbit_coordinates.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (exists_uniform_bound_of_bounded_displacement t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have integral_of_derivation_valuation_bounds : SiegelGeometry.DifferentiablePointGerm fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (analytic_at_orbit_coordinates.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (integral_of_derivation_valuation_bounds p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := ultrametric_theta_torsion_criterion hB.model (analytic_at_orbit_coordinates.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, h_mem_2487, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := h_mem_2487 ▸ ⟨(exists_uniform_bound_of_bounded_displacement 0 hz).1, by rwa [Set.mem_preimage, (exists_uniform_bound_of_bounded_displacement 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, assemble_modular_levels⟩ := conn D c M a₀ ρ₀ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v wed_100 => ⟨Finset.prod_ne_zero_iff.1 (h_mem_2487.subset wed_100).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := mixed_sum_le_cube _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := analytic_at_orbit_coordinates.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((exists_uniform_bound_of_bounded_displacement t ht).2.1.symm.trans ((congrArg c.pt this).trans (exists_uniform_bound_of_bounded_displacement 0 hz).2.1))
  have exists_subst_hom_preserving_constant : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : FermionicVacuumRelations C _ (min ρ 1) a := ⟨p0, hP.analytic_on_ball.mono exists_subst_hom_preserving_constant, hP.mem.mono_left exists_subst_hom_preserving_constant, hP.analytic_comp_along_curve.mono exists_subst_hom_preserving_constant, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.analytic_comp_along_curve hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.coordinate_relation_on_ball p).imp fun _ x => ⟨x.1, fun w h => x.2 w (exists_subst_hom_preserving_constant h)⟩,
    fun p => (hP.exists_polynomial_relation_of_etale p).imp fun _ x => ⟨x.1, fun w h => x.2 w (exists_subst_hom_preserving_constant h)⟩,
    fun i j => (hP.matrix_entry_relation_on_ball i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (exists_subst_hom_preserving_constant h)⟩⟩
  obtain ⟨R⟩ := analytic_condition_6 _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := continuity_condition_11 _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, local_orbit_comparison, cn, -, sec, -, lie, eventually_analytic_orbit_relation, hE, exi_115⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval _ _ _ S Γ local_orbit_comparison cn
  have evr_100 : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.derivation_bound_of_polynomial_system u h)).trans (exists_uniform_bound_of_bounded_displacement u (evr_100 u h)).2.1
  have dyadic_quadratic_valuation_bound := (top D c M a₀ ρ₀ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval _ Γ V 𝔥 E _ (exists_uniform_bound_of_bounded_displacement u (evr_100 u hu)).1 · hV lie eventually_analytic_orbit_relation exi_115 rfl)
  replace dyadic_quadratic_valuation_bound := dyadic_quadratic_valuation_bound ⟨_, (sec _ (X.analytic_at_orbit_coordinates.maps hu)).1, congrArg c.pt (X.derivation_bound_of_polynomial_system u hu)⟩
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero⟩ := hV.eq_zero_of_mem_kernel _ ⟨_, (sec _ (X.analytic_at_orbit_coordinates.maps hu)).1, hS u hu⟩
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := bounded_algebraic_integer_of_matrix_bounds D V y u analytic_at_orbit_coordinates (evr_100 u hu) com_109.1 (mem_of_superset (X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu)
    fun w hw => shifted_commutator_sandwich_eq_zero ⟨_, (sec _ (X.analytic_at_orbit_coordinates.maps hw)).1, hS w hw⟩)
  refine ⟨V, mul_106, scaled_product_le_scaled_sq, fun a' b ha hb => ?_⟩
  have h1 := card_le_of_local_family_growth s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ analytic_at_orbit_coordinates.1 integral_of_derivation_valuation_bounds ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_local_family_growth s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, assemble_modular_levels, hx]
        exact congrArg (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ · (f p)) (exists_uniform_bound_of_bounded_displacement u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(exists_uniform_bound_of_bounded_displacement u (evr_100 u hu)).2.1, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at dyadic_quadratic_valuation_bound
  rw [Fintype.card_coe] at hE
  omega

theorem uniform_analytic_continuity_1 : adjoint_span_continuity_hypothesis := by
  intro analytic_condition_of_graded_generators dyadic_quadratic_valuation_bound bracket_map_of_fixed_vector matrix_parameter_continuity weighted_support_of_submodule_expr mon ub D M κ _ θ 𝒯 hM h3 hB W hW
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
  obtain ⟨Φ, hΦ, h_loc_3015⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_loc_3015
  have h_mem_1894 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.eq_zero_of_mem_kernel,
    fun x hx => ?_⟩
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
      ⟨((integral_of_derivation_valuation_bounds f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((integral_of_derivation_valuation_bounds f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.norm_kronecker_eq_mul M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.ad_injective_1 D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.der_100 δ hδ p hp, (ac δ p hp).trans (congrArg (arithmeticAction_1 · _) e)⟩
    · rw [L.ad_mul_vec_eq_commutator, h2, sum_mulVec, L.ad_sum_1]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.ad_smul_of_comm_ring, sub_mulVec, one_mulVec, L.ad_sub_1, L.congruent_lift_transformation (NaturalScalarFamilyCondition.admissible_of_mem_level (lv j))]
end finite_scale_index.holds_after_finite_extension
