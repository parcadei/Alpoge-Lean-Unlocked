import P.WittFiltrationFinsetProd_M87862
import P.GermPullbackConstant_M87413
import P.CurveDiscriminantEqOne_M02628
import P.EvalSmulOfHomogeneousTernary_M14877
import P.ExistsCurveDerivationBound_M56567
import P.WeierstrassHeightConditionHolds_M52206
import P.WeierstrassArithmeticProperty_M82017
import P.ExistsGeometricBoundOfGenerators_M17448
import P.IntermediateFieldCondition_M27094

noncomputable section
namespace w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
open CategoryTheory Limits AlgebraicGeometry NumberField Neron_1 Dual intermediate_field_valuation_condition_39 int_106 PairedCoreHypotheses is_dependent_over_set MvPolynomial NumberFieldEmbeddings_1

theorem weierstrass_embedding_compatible {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (commuting_span_involution_bound a).Δ)
    (M : PolynomialSchemeCharts (Ideal.span {(commuting_span_involution_bound a).polynomial})) : edge_embedding_compatible M.space.hom := by
  have := M.proper
  refine extension_of_standard_smooth_lifting _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (weierstrass_arithmetic_property_1 O _ _ 3 M (projective_weierstrass_criterion.weierstrass_polynomial_homogeneous _)).1 _ Q
  have sta_101 : ∀ e y, point_coordinate_condition M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := sta_101 e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := weierstrass_affine_point_lift r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := exists_common_number_field g (M.exists_chart_for_parameter_fiber k) w
    have h' : point_coordinate_condition M Q ((c.toRingHom.comp α).comp ((M.exists_nonzero_integer_specialization k).comp C)) fun i => c (α (M.exists_nonzero_integer_specialization k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, spec_map_comp_assoc], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [sta_101 _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.exists_nonzero_integer_specialization k (X i)), k, t, (congrArg α (M.eval_variable_eq_one k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.exists_chart_for_parameter_fiber k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, spec_map_comp_assoc], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem witt_filtration_finset_prod {K : Type} [Field K] {A B : AbelianVariety_1 K} {h_arg_9046 : SmoothSeparatedModel A (𝓞 K)} {h_arg_12094 : SmoothSeparatedModel B (𝓞 K)}
    (is_term_of_coordinate_selection : edge_embedding_compatible h_arg_9046.hom) (pB : edge_embedding_compatible h_arg_12094.hom) : ∃ 𝒩 : SmoothSeparatedModel (projective_weierstrass_point_condition.witt_filtration_finset_prod A B) (𝓞 K), edge_embedding_compatible 𝒩.hom := by
  have := h_arg_9046.smooth
  have := h_arg_12094.smooth
  have := h_arg_9046.separated
  have := h_arg_12094.separated
  have := h_arg_9046.quasi_compact
  have := h_arg_12094.quasi_compact
  have h_loc_9225 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ h_arg_9046.hom :=
    h_arg_9046.isPullback.w.symm
  have h_loc_20493 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ h_arg_12094.hom :=
    h_arg_12094.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top) (pullback.fst A.toOver.hom B.toOver.hom)
      h_arg_12094.hom (h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ h_arg_9046.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz h_arg_12094.isPullback
    rwa [h_loc_9225] at this
  have top : IsPullback (pullback.map _ _ _ _ h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ h_loc_9225 h_loc_20493)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_arg_9046.hom h_arg_12094.hom) h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ h_loc_9225 h_loc_20493 ≫ pullback.snd h_arg_9046.hom h_arg_12094.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_arg_9046.hom h_arg_12094.hom).flip
  exact ⟨{ left := pullback h_arg_9046.hom h_arg_12094.hom
           hom := pullback.fst h_arg_9046.hom h_arg_12094.hom ≫ h_arg_9046.hom
           smooth := inferInstance
           separated := inferInstance
           quasi_compact := inferInstance
           tangent_finrank_eq_trdeg_of_adjoin_eq_top := pullback.map _ _ _ _ h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ h_loc_9225 h_loc_20493
           isPullback := top.paste_vert h_arg_9046.isPullback }, is_term_of_coordinate_selection.witt_filtration_finset_prod pB⟩

open weierstrass_point_condition_1 in
theorem weierstrass_extension_estimate : intermediate_field_condition_70 := by
  intro g
  have hΔ : IsUnit integral_projective_curve.Δ := by rw [curve_discriminant_eq_one]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := weierstrass_height_condition_holds curve_coordinate_algebra coordinate_projective_curve
  obtain ⟨M, j, cont_diff_at_smul_fderiv_apply, -, pb, -⟩ := weierstrass_model_condition_16 curve_coordinate_algebra integral_projective_curve E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : AbelianVariety_1 curve_coordinate_algebra) (𝒩 : SmoothSeparatedModel A (𝓞 curve_coordinate_algebra)),
      A.dim = g ∧ edge_embedding_compatible 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, smooth_separated_model _ _, projective_weierstrass_point_condition.trivial_abelian_variety_dim, identity_embedding_compatible⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨h_arg_9523, h'⟩ := witt_filtration_finset_prod (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (h_arg_12094 := ⟨M.space.left, M.space.hom, cont_diff_at_smul_fderiv_apply,
        inferInstance, inferInstance, j, pb⟩) h (weierstrass_embedding_compatible (a := integral_curve_coordinate) hΔ M)
      exact ⟨_, h_arg_9523, (projective_weierstrass_point_condition.abelian_product_dim _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨curve_coordinate_algebra, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := projective_point_condition_1.exists_coordinate_field_compositum a A
  exact ⟨_, ψ, projective_point_condition_1.base_change_smooth_separated_model a 𝒩, hψ, h.base_change_of_pullback (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (projective_point_condition_1.base_change_smooth_separated_model a 𝒩).isPullback.w⟩

end w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
