import P.WittFiltrationFinsetProd_M17634
import P.HasDerivAtChartAffineLine_M95388
import P.FinitePlaceCondition_M70347
import P.GeometricallyConnectedOfBaseChange_M00543
import P.ExistsChartForParameterFiber_M57298

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField Neron_1 w_arith.AbelianHeights_1.Dual intermediate_field_valuation_condition_39 bombieri_lang_height_hypothesis

theorem weierstrass_dedekind_condition_holds_1 : weierstrass_projective_point_descent := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := weierstrass_height_condition_holds K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.EtaleSolution P x, θ, dim, hθ, fun F _ P => ⟨c.exists_etale_solution P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v wed_100 => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst wed_100
    obtain ⟨Q, -, hQ⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem complex_base_fiber_tuple_term : polynomial_valuation_condition := fun K => ⟨⟨base_abelian_variety K, projective_weierstrass_point_condition.trivial_abelian_variety_dim, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨projective_weierstrass_point_condition.witt_filtration_finset_prod A B, fst _ _, snd _ _, projective_weierstrass_point_condition.abelian_product_dim A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem valuation_bound_condition_holds : valuation_bound_condition_10 := fun _ A _ _ _ _ ⟨φ⟩ =>
  NumberFieldEmbeddings_1.geometrically_connected_of_base_change (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem exists_proper_smooth_model (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety_1 K) (𝒩 : SmoothSeparatedModel A (𝓞 K)), A.dim = g ∧ 𝒩.lang_silverman_conjecture ∧ IsProper 𝒩.hom := by
  open weierstrass_point_condition_1 in
  have hΔ : IsUnit integral_projective_curve.Δ := by rw [curve_discriminant_eq_one]; exact isUnit_one
  open weierstrass_point_condition_1 in
  obtain ⟨E, c, -, dim, hc, -⟩ := weierstrass_height_condition_holds curve_coordinate_algebra coordinate_projective_curve
  obtain ⟨M, j, cont_diff_at_smul_fderiv_apply, -, pb, -⟩ := weierstrass_model_condition_16 _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : AbelianVariety_1 weierstrass_point_condition_1.curve_coordinate_algebra)
      (𝒩 : SmoothSeparatedModel A (𝓞 weierstrass_point_condition_1.curve_coordinate_algebra)), A.dim = g ∧ edge_embedding_compatible 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, smooth_separated_model _ _, projective_weierstrass_point_condition.trivial_abelian_variety_dim, identity_embedding_compatible, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨projective_weierstrass_point_condition.witt_filtration_finset_prod A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (projective_weierstrass_point_condition.abelian_product_dim _ _).trans (congrArg₂ (· + ·) d dim),
        h.witt_filtration_finset_prod (weierstrass_embedding_compatible (a := weierstrass_point_condition_1.integral_curve_coordinate) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.base_change_of_pullback (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem branch_condition_of_linear_algebra (law : exists_unique_group_law) (red : finite_place_condition_5) : branch_index_type := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := exists_proper_smooth_model g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
