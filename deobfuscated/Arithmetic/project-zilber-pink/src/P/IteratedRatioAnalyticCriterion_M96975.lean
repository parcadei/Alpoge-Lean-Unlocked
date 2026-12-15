import P.AnalyticAtChartPullback_M87714
import P.MatrixMulActionEqCompApply_M18622

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.weighted_degree_sequence_condition.Int_100 Metric
open SiegelGeometry.scalar_extension_condition_1 (intermediate_field_matrix_condition_4 coordinate_mem_generated val_of_cross_mul alg_equiv_fix_generator eval_int_mv_polynomial_injective)

theorem integral_elem_of_monic_eval {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem iterated_ratio_analytic_criterion (polynomial_differential_condition_4 : SiegelGeometry.zilber_pink_height_bound_1) (hP1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (hX : RationalBoxApproximation.analytic_differential_condition_7) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : PairedCoordinateIndices C m}
    {g : TranslatedThresholdFamily} {Λ : iterated_ratio_closure C ζ m₀ l Y'} {R : IntegralFieldRealization D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (cross_ratios_in_subfield g n m)} {Γ : Subgroup (GermExpressionBound g)} (G : PlaneCurveParametrizationData Λ L)
    (hU : ∀ j a, G.U j a ∈ divisor_section_space_1 T) (local_orbit_comparison : AuxiliaryPolynomialBounds I ζ T ξ Y J R 𝒮 Γ) (commuting_matrix_polynomial_relation : ∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, cross_ratio_specialization I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[matrix_submodule T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, cross_ratio_specialization I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := local_orbit_comparison.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : EquivariantFiltrationFamily g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ divisor_section_space_1 T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have h_mem_1036 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (exists_rational_matrix_polynomials γ.1 p.2) = f (exists_rational_matrix_polynomials δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((valuation_refinement_equivariant local_orbit_comparison hp γ k.1).trans ((congrArg (Λ.exists_ring_maps_with_nilpotent_images ·⁻¹ _)
      (congrFun e k.1)).trans (valuation_refinement_equivariant local_orbit_comparison hp δ k.1).symm)) k.2⟩)
  have exi_115 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (complexify_polynomial_1 (rename_option_variables J))) =
      eval (bounded_weighted_family_estimate w) (complexify_polynomial_1 (rename_option_variables J)) := fun w => eval_rename _ _ _
  have h_loc_8932 : ∀ w : Option (Fin n) → ℂ, bounded_weighted_family_estimate (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (option_reindex_eq_iff.2 fun _ => rfl).symm
  let φ' : divisor_section_space_1 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (divisor_section_space_1 T).subtype
  have wed_100 : ∀ a ∈ divisor_section_space_1 T, val φ' a = G.j (s a) := fun a ha => val_of_cross_mul φ' ha
  obtain ⟨q, hq, e⟩ := differential_bound_of_height_bound polynomial_differential_condition_4 hP1 x hx G.j (rename (finSuccEquiv n).symm (complexify_polynomial_1 (rename_option_variables J)))
    {a | ∃ q, (bounded_weighted_family_estimate a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := local_orbit_comparison.local_orbit_comparison.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_loc_8932], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [exi_115]; exact (local_orbit_comparison.local_orbit_comparison.1.mem _ hq).1)
    (fun wei_121 h0 => by
      rw [exi_115] at h0
      obtain ⟨r, hr, 𝓑, exi_122, evr_100, blm_100⟩ := local_orbit_comparison.local_orbit_comparison.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (exists_rational_matrix_polynomials (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ exi_122, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (evr_100 t ht).2 (bounded_weighted_family_estimate w) (projection_mem_ball hr hw)
        have hm' := fun w hw => local_orbit_comparison.local_orbit_comparison.1.der_100 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (bounded_weighted_family_estimate (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (bounded_weighted_family_estimate w)) w :=
          ((evr_100 t ht).1 _ (projection_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => exists_rational_matrix_polynomials (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w))) w :=
          (DifferentiableAt.comp (g := act_on_analytic_coordinates (Function.invFun cls c).1) (f := fun w => (t (bounded_weighted_family_estimate w)).1) w
            ((holds_after_finite_extension.analytic_criterion g _).2 _ (snd_fst_mem_domain local_orbit_comparison (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (analytic_at_theta_ratio hX R (snd_fst_mem_domain local_orbit_comparison (hm' w hw)) Λ ((local_orbit_comparison.homogeneous_system_of_integral_extension _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := blm_100 _ hq (projection_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = exists_rational_matrix_polynomials γ (t (bounded_weighted_family_estimate a.1)) from e']
        exact h_mem_1036 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (bounded_weighted_family_estimate a.1, t (bounded_weighted_family_estimate a.1)) ((evr_100 t ht).2 _ (projection_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, mem_subfield_of_algebraic_sequence, u4⟩, hφ⟩ := commuting_matrix_polynomial_relation _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (option_reindex_eq_iff.1 (rfl : bounded_weighted_family_estimate a.1 = bounded_weighted_family_estimate a.1) i).trans (option_reindex_eq_iff.1 u1 i).symm
      · exact Sum.forall.2 ⟨mem_subfield_of_algebraic_sequence, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [wed_100 b (algebraic_mem_section_space hb), hs b hb])
    (by
      have e1 : (eval (bounded_weighted_family_estimate fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (eval_int_mv_polynomial T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [bounded_weighted_family_estimate, eval_int_mv_polynomial, wed_100 _ (coordinate_mem_generated T i), alg_equiv_fix_generator]
      rw [exi_115]
      have h_loc_16021 : J ≠ 0 := fun h_loc_16021 => local_orbit_comparison.nd.1 (by rw [h_loc_16021]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_loc_16021 ?_
      refine eval_int_mv_polynomial_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg bounded_weighted_family_estimate (funext fun i => wed_100 _ (coordinate_mem_generated T i)), fun i => (congrFun e (.inl i)).symm.trans (wed_100 _ (hξ i)),
    fun j a => (wed_100 _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem exists_nonzero_specialization_factor (hC : holds_after_finite_extension.analytic_continuation_condition_13) (hX : RationalBoxApproximation.analytic_differential_condition_7) (hE : intermediate_field_matrix_condition_4) (polynomial_differential_condition_4 : SiegelGeometry.zilber_pink_height_bound_1) (hP1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) : valuative_field_condition_2 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ local_orbit_comparison p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := local_orbit_comparison.bas
  haveI : Nontrivial (Int_100.analytic_on_complex_ball 𝒮) := (eval_mv_power_series ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (Int_100.analytic_on_complex_ball 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, upper_half_plane_twist⟩ := a.2
    let ⟨G, hG, h_loc_16674⟩ := b.2
    (hC _ _ _ _ _ _ local_orbit_comparison.local_orbit_comparison.1 local_orbit_comparison.local_orbit_comparison.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (upper_half_plane_twist ⟨p, k⟩)
      (h_loc_16674 ⟨p, k⟩)).symm.trans (congrArg (eval_mv_power_series ⟨p, k⟩) e)⟩).imp (fun h => analytic_ext fun p => (upper_half_plane_twist p).trans (h p p.2))
        fun h => analytic_ext fun p => (h_loc_16674 p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (Int_100.analytic_on_complex_ball 𝒮)
  let W : Fin (n + 1) → Int_100.analytic_on_complex_ball 𝒮 := fun i => analytic_chart_of_analytic_at (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let augmented_inverse_family : MvPolynomial (Fin (n + 1)) ℚ →+* Int_100.analytic_on_complex_ball 𝒮 := eval₂Hom ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_loc_11716 : ∀ p : 𝒮, (eval_mv_power_series p).comp augmented_inverse_family = rational_polynomial_eval fun i => p.1.1 (finSuccEquiv n i) := fun p => lift_unique_1 fun i => by
    rw [rational_polynomial_eval_var, RingHom.comp_apply, eval₂Hom_X']; rfl
  have coefficient_hom : ∀ i, augmented_inverse_family.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact augmented_inverse_family.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → augmented_inverse_family.IsIntegralElem (algebraic_relation_of_cofinite_specializations 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (augmented_inverse_family.comp MvPolynomial.C) ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let invariant_form_matrix : Fin m → Int_100.analytic_on_complex_ball 𝒮 := fun i => analytic_chart_of_analytic_at (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, augmented_inverse_family.IsIntegralElem (invariant_form_matrix i) := fun i => by
    obtain ⟨q, hq, e⟩ := mem_section_space_iff_integral.1 (hξ i)
    refine ⟨q, hq, analytic_ext fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := local_orbit_comparison.homogeneous_system_of_integral_extension p p.2
    rw [Polynomial.hom_eval₂, h_loc_11716, map_zero, ← funext (option_reindex_eq_iff.1 e1), show eval_mv_power_series p (invariant_form_matrix i) = val φ (ξ i) from e2 i]
    exact eval_eq_zero_of_specialization φ (hξ i) e
  let U : Bool → Λ.A → Int_100.analytic_on_complex_ball 𝒮 := fun b a => analytic_chart_of_analytic_at (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (analytic_at_theta_ratio hX R (snd_fst_mem_domain local_orbit_comparison hp) Λ ((local_orbit_comparison.homogeneous_system_of_integral_extension p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, augmented_inverse_family.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Λ.small I.c₀
    refine integral_elem_of_monic_eval augmented_inverse_family (fun c => iX (I.u b c)) bracket_quadratic_form_le.1 (analytic_ext fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (local_orbit_comparison.homogeneous_system_of_integral_extension p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← definable_formula_exists_arrays _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (eval_mv_power_series p) (aeval_X (fun c => invariant_form_matrix (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨h_loc_14065, φ₀, e1, e2⟩ := local_orbit_comparison.homogeneous_system_of_integral_extension p₀ hp₀
  have h_inj_21 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_extrema_of_bounded_zpow hT φ₀ (by rw [funext (option_reindex_eq_iff.1 e1)]; exact h_inj_21)
  have h_loc_10535 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (coordinate_mem_generated T i)).trans (option_reindex_eq_iff.1 e1 i)
  have h_loc_8329 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := augmented_inverse_integrality hE hT.1 augmented_inverse_family (eval_mv_power_series ⟨p₀, hp₀⟩) j (by
    rw [h_loc_11716]; exact lift_unique_1 fun i => by rw [rational_polynomial_eval_var, RingHom.comp_apply, rational_polynomial_eval_var, h_loc_10535])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : PlaneCurveParametrizationData Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, cross_ratio_specialization I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (eval_mv_power_series ⟨p, hp⟩)
    exact ⟨ψ, ⟨option_reindex_eq_iff.2 fun i => hψ _ (coefficient_hom i) _ (h_loc_10535 i), fun i => (hψ _ (iX i) _ (h_loc_8329 i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨option_reindex_eq_iff.2 h_loc_10535, fun i => (h_loc_8329 i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, iterated_ratio_analytic_criterion polynomial_differential_condition_4 hP1 hX G v1 local_orbit_comparison h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_loc_8329]; exact h_loc_14065
  · obtain ⟨ψ, ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := exists_extrema_of_bounded_zpow hT ψ (by rw [funext (option_reindex_eq_iff.1 u1), e]; exact h_inj_21)
    obtain ⟨s, hs⟩ := exists_action_comp_embedding hT j j' fun i => by rw [hj' _ (coordinate_mem_generated T i), option_reindex_eq_iff.1 u1 i, e, h_loc_10535]
    have k : ∀ a ∈ divisor_section_space_1 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (algebraic_mem_section_space h)).trans (ha a h)),
      option_reindex_eq_iff.2 fun i => (k _ (coordinate_mem_generated T i)).trans (option_reindex_eq_iff.1 u1 i), fun i => (mem_subfield_of_algebraic_sequence i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (triple_sub_one_mul_eq_zero b a)⟩

end finite_scale_index.H.E
