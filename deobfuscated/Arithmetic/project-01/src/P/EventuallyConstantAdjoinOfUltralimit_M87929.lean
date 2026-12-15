import P.WedgeDerivativePullbackSmul_M26325
import P.CompatibleModelRelation_M91714
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem sta_101 (o : AnalyticContinuityHypotheses) : presentation_stability_condition fun _ J _ _ _ D => indexed_valuation_condition J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ cont_diff_at_smul_fderiv_apply y hy j v
  have h := fun t ht => hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.box_residue.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.integral_of_derivation_valuation_bounds _).1 ((D.Z (G' y)).integral_of_derivation_valuation_bounds x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.PolynomialReduction_3 _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).integral_of_derivation_valuation_bounds x) ha hβ').trans
      (cont_diff_at_smul_fderiv_apply y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.PolynomialReduction_3 _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).integral_of_derivation_valuation_bounds x) ha hβ).symm
    rwa [local_section_value_1, local_section_value_1, ((o.D1 _ _).2.1 x).1, polynomial_differential_condition_11.section_derivative_matrix_id_1, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [valuation_le_aeval_pow, valuation_le_aeval_pow, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end ProjectiveVarieties_1.centralizes_rational_vector

namespace ProjectiveVarieties_1
open centralizes_rational_vector

theorem polynomial_span_condition_holds : polynomial_span_condition := by
  have R := analytic_derivation_hypotheses
  have o := analytic_continuity_hypotheses
  have map_zeta_ratio_inv_action := R.rational_matrix_subspace_power_bounds o
  have determinant_product_equations_of_fintype := R.polynomial_identity_property_1 o map_zeta_ratio_inv_action
  have four_tuple_coordinates := R.matrix_index_family_2 o (R.centralizer_analytic_condition o R.ScaledDerivationConditions) (R.ContinuousEvaluation o R.ScaledDerivationConditions)
  have h_loc_13042 := R.AnalyticLinearMaps o R.ScaledDerivationConditions
  have q : ScaledAnalyticConditions := ⟨o, R.ScaledDerivationConditions, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, four_tuple_coordinates, R.mv_polynomial_derivative_bound o four_tuple_coordinates, R.analytic_ball_bound_1 o, R.polynomial_map_differential_condition o R.ScaledDerivationConditions, R.elliptic_derivative_bound o map_zeta_ratio_inv_action determinant_product_equations_of_fintype, R.AnalyticExtension_4 o h_loc_13042 (R.PolynomialFieldGenerators_1 o h_loc_13042)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.exists_centralizer_measure q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.special_linear_polynomial_differential_condition o map_zeta_ratio_inv_action determinant_product_equations_of_fintype σ J J'
  obtain ⟨κ, hκ⟩ := analytic_differentiation_condition_holds (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.PolynomialEvaluation_6 q σ J J' D hD
  have b := R.ProjectiveFinitePlaces q σ J J' D hD
  have e := R.measure_lower_bound_1 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.FieldDifferential q σ J J' D hD,
    R.DifferentiableFieldMaps q σ J J' D hD⟩, sta_101 o σ J J' D hD⟩

end ProjectiveVarieties_1
