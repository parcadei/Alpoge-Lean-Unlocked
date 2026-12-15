import P.MatrixHeightOfCoordinateVanishing_M57990
import P.ExistsExponentialSummability_M78199
import P.NormKroneckerEqMul_M25832

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticAlgebra.BoundedPolynomialData
open Matrix Complex finite_scale_index ArithmeticMatrix Filter Topology ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.L ArithmeticMatrix.exponential_coordinate_list
open SiegelGeometry.F (exists_valuation_comparison_family)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open is_admissible_matrix (co is_semisimple_ad_of_commuting)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)
open MvPolynomial (eval aeval)
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart)
theorem connected_uniformization_identity (he : ∀ R, ∃ h, PolynomialMethods.K.is_lie_invariant.AutomorphyMetricCompatibility ℂ R h) (fill : SiegelGeometry.zilber_pink_height_bound_1) {G : holds_after_finite_extension.TranslatedThresholdFamily} {m : Type} [Fintype m] (U : holds_after_finite_extension.siegel_uniformization_1 G m) {P} (zc : holds_after_finite_extension.uniformization_ideal_condition U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : holds_after_finite_extension.SublatticeShiftAndTailConditions U Ψ) : ∃ c, ∀ φ, PeriodIsogenyData U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, PeriodIsogenyData U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (theta_height_comparison (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, projection_eq_of_bracket_eq_zero⟩ => by
    obtain ⟨U', -, u1, mem_subfield_of_algebraic_sequence, P', u, triple_sub_one_mul_eq_zero⟩ := holds_after_finite_extension.P.exists_pullback_graph_subgroup fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.der_100 γ u v m).1 (U.der_100 γ u v m).2.symm) fun β xl => mem_entire_iff.1 (ex_le_exp_mul
        ((ex optional_place_transition).smul_mem (mem_entire_iff.2 (t β xl)) (C : ℂ)) fun u _ m => (projection_eq_of_bracket_eq_zero _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [triple_sub_one_mul_eq_zero, u1, mem_subfield_of_algebraic_sequence, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, PeriodIsogenyData U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → theta_height_comparison (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (theta_height_comparison (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := exists_universal_support_polynomial U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (mat_100 (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (is_admissible_matrix.eval_bind_2 _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (PolynomialMethods.K.is_lie_invariant.total_degree_aeval_weighted_le (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {𝔲 : is_admissible_matrix.Sub r}
  (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (exi_145 : intermediate_field_polynomial_condition_5) {Γ : Subgroup (matrix_transformation_group n)}
  (gp : e.matrix_subgroup_level_condition M Γ) {c h_arg_1246 h_arg_1630} (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.Num_100 g M c h_arg_1246) (b : B.D.Base M θ h_arg_1630) (k : ℕ) (s : Finset (complex_coordinate_condition n ℚ)) {G : holds_after_finite_extension.TranslatedThresholdFamily} {Φ π}
  (h : ConvexEquivariantParametrization M (e.σ '' prime_quotient_substitution_relations D μ₀) G Φ π)
include weighted_projectors_mul_inverse fx im h₀ a y exi_145 gp g_of_lefschetz_and_symmetric_operators b h in
theorem uniformization_orbit_comparison (he : ∀ R, ∃ h, PolynomialMethods.K.is_lie_invariant.AutomorphyMetricCompatibility ℂ R h) (analytic_action_of_algebraic_data : AnalyticActionHypotheses) (M0 : 0 < M) {𝒯} (dyadic_quadratic_valuation_bound : SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒯)
    (sum_mul_map_sub_sum : SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M) θ)) (mem_of_iterate_smul_relation M (e.σ '' prime_quotient_substitution_relations D μ₀))) : ∀ᶠ d in atTop, ∀ f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ,
      (∀ χ ∈ s, IsForm_1 D μ₀ Γ k χ (f χ)) → ∀ p F, IntegralDifferentialBasis D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, CommonFormallyEtaleHypersurfaceChart Set.univ d P ∧
        eval (exists_generators_with_coordinate_ratios (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (exists_generators_with_coordinate_ratios (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, h_loc_18639⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ prime_quotient_substitution_relations D μ₀, e.σ p ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, chart_linear_comp_eq_transition, un⟩ := eventually_norm_sub_fderiv_le_second_variable a y analytic_action_of_algebraic_data M0 g_of_lefschetz_and_symmetric_operators b dyadic_quadratic_valuation_bound (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h sum_mul_map_sub_sum).imp fun _ o => ⟨o, p, m.1, chart_linear_comp_eq_transition⟩⟩ f f1 p F m z chart_linear_comp_eq_transition
  have g1 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ h_loc_18639
  obtain ⟨P, zc⟩ := o.analytic_coordinates_of_injective_deriv ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := exists_analytic_form_combination weighted_projectors_mul_inverse fx im h₀ e a y exi_145 gp g_of_lefschetz_and_symmetric_operators b k s h c0 o
  obtain ⟨N, w⟩ := connected_uniformization_identity he a.G.f.siegel_differential_condition U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z chart_linear_comp_eq_transition => ?_
  obtain ⟨φ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 chart_linear_comp_eq_transition
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := w φ bracket_quadratic_form_le v i (mt (definable_formula_exists_arrays v i p F m e1).1 z)
  obtain ⟨Q, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_homogeneous_coordinate_polynomial_1 (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, derivation_coordinate_eq_sum⟩, fun _ => trivial⟩, (deriv_eq_sub_base_value _ chart_linear_comp_eq_transition.1).2 ⟨chart_linear_comp_eq_transition, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (deriv_eq_sub_base_value _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact mem_subfield_of_algebraic_sequence (e2 ▸ add_le_mul_add_div v i ((definable_formula_exists_arrays v i μ F m e1).2 z))
end ArithmeticAlgebra.BoundedPolynomialData
