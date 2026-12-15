import P.SpecialLocusHeightBoundCondition_M12759
import P.IntegralFieldRealization_M64320
import P.ExistsIntegralAdjointSeparator_M22991

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Q.H
open finite_scale_index MvPolynomial PolynomialMethods.K PolynomialMethods.PadicComplexRealization PolynomialMethods.B.FiniteRelationWitnesses PolynomialMethods.B.rational_matrix_point_condition Set NumberFieldPolynomials_5
variable {D : IsHypersurfacePresentation} {r N k j : ℕ} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {Γ : Subgroup (matrix_transformation_group D.n)} {η : ℂ}

attribute [local irreducible] A exists_integral_lift_of_integer
variable (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift)
include lv fr exists_valuation_comparison_family exists_bezout_on_zero_locus
attribute [local instance] map_tensor_action_1 in
theorem exists_noetherian_system_for_congruence_subgroup {M s : ℕ} (M0 : 0 < M) (h' : sta_100 D.L D.y₀ Γ s) : ∃ T : Finset (matrix_transformation_group D.n) × ℕ, NoetherianSetSystem Γ T.1 T.2 (Closed_1 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M))
    (Closed_1 D.L D.y₀ Γ) (dyadic_derivation_condition D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M)) (dyadic_derivation_condition D.L D.y₀ Γ) (CutOutInWeight_1 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M)) (CutOutInWeight_1 D.L D.y₀ Γ) := by
  classical
  have n : ∀ γ ∈ Γ, ∀ β ∈ Γ ⊓ D.norm_kronecker_eq_mul M, γ * β * γ⁻¹ ∈ Γ ⊓ D.norm_kronecker_eq_mul M := fun γ g β u => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem g (Subgroup.mem_inf.1 u).1) (inv_mem g), PolynomialMethods.F.isi_100 lv γ (RationalBoxApproximation.mem_unit_bound_of_transformation lv (h'.1 γ g)) β u.2⟩
  obtain ⟨i, h⟩ : ∃ i, sta_100 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M) i := by
    obtain ⟨T, -, t⟩ := h'.2
    obtain ⟨-, T', -, t'⟩ := PolynomialMethods.F.index (D := D) lv M0
    obtain ⟨_, U, n1, power_growth_estimate_of_le_pow, -, -, mixed_sum_le_cube⟩ := exists_quartic_duplication_matrix (H := D.norm_kronecker_eq_mul 1) (fun γ g => t γ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g)) fun γ g => t' γ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g)
    exact ⟨_, fun γ g => h'.1 γ g.1, U, le_rfl, fun γ g => (mixed_sum_le_cube γ (RationalBoxApproximation.mem_unit_bound_of_transformation lv g)).imp fun _ a => ⟨a.1, n1 a.2, power_growth_estimate_of_le_pow a.2⟩⟩
  have l : Γ ⊓ D.norm_kronecker_eq_mul M ≤ Γ := inf_le_left
  generalize Γ ⊓ D.norm_kronecker_eq_mul M = N at *
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.norm_kronecker_eq_mul 1 := fun γ g => RationalBoxApproximation.mem_unit_bound_of_transformation lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := exists_bezout_on_zero_locus D N (B.FiniteRelationWitnesses.exists_uniform_integral_span_bound h)
  rw [← B.FiniteRelationWitnesses.is_algebraic_of_mem_adjoin_1 lv exists_valuation_comparison_family h] at a b c
  refine ⟨(T.filter (· ∈ Γ), i ^ 2), matrix_reduction_of_auxiliary_bounds lv exists_valuation_comparison_family exists_bezout_on_zero_locus h, matrix_reduction_of_auxiliary_bounds lv exists_valuation_comparison_family exists_bezout_on_zero_locus h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => polynomial_condition_of_prime_field lv fr D N Γ i _ _ h l le n k, B.FiniteRelationWitnesses.exi_104 lv exists_valuation_comparison_family h', RationalBoxApproximation.orbit_image_of_sequence_subset l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => smul_eq_cast_mul_vec (B.FiniteRelationWitnesses.exi_104 lv exists_valuation_comparison_family h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := RationalBoxApproximation.specialization_bounds_eq lv (le g) u1
    exact ⟨U', v1, v2 ▸ mem_subfield_of_algebraic_sequence.image _, Eq.trans (Subset.antisymm (by
      rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
      exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [RationalBoxApproximation.matrix_mul_action_eq_comp_apply, RationalBoxApproximation.matrix_mul_action_eq_comp_apply, RationalBoxApproximation.inverse_action_action]; rfl⟩) (by
      rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [RationalBoxApproximation.matrix_mul_action_eq_comp_apply, RationalBoxApproximation.matrix_mul_action_eq_comp_apply, inv_inv]; exact RationalBoxApproximation.inverse_action_action γ⁻¹ _⟩))
      (congrArg (mem_of_iterate_smul_relation N) v2)⟩
include ho n1
theorem polynomial_span_degree_estimate (eventually_one_le_weighted_norm_sq : PolynomialSpan_4.polynomial_degree_condition_11) {M s : ℕ} {ζ : ℂ} (cont_diff_at_smul_fderiv_apply : D.n ≤ s) (M0 : 0 < M) (reindex_sigma_of_admissible : sta_100 D.L D.y₀ Γ s)
    (local_congruence_of_intertwining : BoundedFormSystem D.L D.y₀ θ (Γ ⊓ D.norm_kronecker_eq_mul M) (exists_integral_lift_of_integer s) ζ) (norm_sq_mul_pow_le_sum_of_squares : complex_coefficient_growth D.L D.y₀ θ Γ ζ (characteristic_locus D.n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)))
    (eq : level_degree_bound D.L D.y₀ θ M fun ω => exists_integral_lift_of_integer (ω + exists_integral_lift_of_integer s)) : special_locus_height_bound_condition D.L D.y₀ θ Γ fun b => exists_integral_lift_of_integer^[12] (b + s) := fun V c b z => by
  have v : Γ ≤ D.norm_kronecker_eq_mul 1 := fun γ g => RationalBoxApproximation.mem_unit_bound_of_transformation lv (reindex_sigma_of_admissible.1 γ g)
  have ar := B.FiniteRelationWitnesses.exists_uniform_integral_span_bound reindex_sigma_of_admissible
  obtain ⟨T, q⟩ := exists_noetherian_system_for_congruence_subgroup lv fr exists_valuation_comparison_family exists_bezout_on_zero_locus M0 reindex_sigma_of_admissible
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up', -⟩ := RationalBoxApproximation.PadicComplexRealization.coordinate_extensionality lv fr ho (Γ := Γ ⊓ D.norm_kronecker_eq_mul M) (inf_le_left.trans v)
  obtain ⟨k, -, -, f1, -⟩ := local_congruence_of_intertwining.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have wei_121 := fun y F h => pow_ne_zero k (d0 y F h)
  have map_ring_bifiltration_exp_mul_exp : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, con_100 D.L D.y₀ θ W = PeriodGrowthBounds φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (wei_121 y F h), by rw [map_ring_bifiltration_exp_mul_exp y F h, smul_smul, div_mul_cancel₀ _ (wei_121 y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (has_deriv_at_linear_exp_action y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (wei_121 y F h), by rw [e, map_ring_bifiltration_exp_mul_exp y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ con_100 D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ prime_quotient_substitution_relations D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ con_100 D.L D.y₀ θ {y}, eval x P = 0} = integral_matrix_candidates D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, Closed_1 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M) (integral_matrix_candidates D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (exists_branched_fibers_and_pullback P _).2 fun n l => (has_deriv_at_linear_exp_action y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, is_form_eval_homogeneous f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (exists_branched_fibers_and_pullback P _).1 (h P p) n l
      rw [map_ring_bifiltration_exp_mul_exp y F w, is_admissible_matrix.homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (wei_121 y F w))
    · rw [map_ring_bifiltration_exp_mul_exp y F w, is_admissible_matrix.homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ W, Closed_1 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M) W → ∃ 𝒢, W = integral_matrix_candidates D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := eventually_one_le_weighted_norm_sq _ _ _ _ _ _ _ _ _ W local_congruence_of_intertwining le_rfl w; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, ContainsSpecialLinear_1 N → r ≤ N → a ≤ N → has_bounded_height_1 D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, ZeroFreePolydisc (A 3 N) P) ∧ W = integral_matrix_candidates D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun G : 𝓔 => exists_zero_free_specialization B c (IntegralExtensionTheory.PolynomialEvaluation_10.dependent_of_bounded_polynomial_root B p.1 (polynomial_expression_bound_mono p.2.1 l) p.2.2) (polynomial_expression_bound_mono (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 bracket_quadratic_form_le, Eq.trans (by simp only [forall_mem_range, definable_formula_exists_arrays, Subtype.forall]) (c1 _)⟩
  have le := le_integral_lift
  have shifted_commutator_sandwich_eq_zero : exists_integral_lift_of_integer s ≤ exists_integral_lift_of_integer (b + s) := bounded_analytic_chart_of_prime.mono le_add_self
  have mul_106 := bounded_analytic_chart_of_prime.mono shifted_commutator_sandwich_eq_zero
  have B : ContainsSpecialLinear_1 (exists_integral_lift_of_integer (exists_integral_lift_of_integer (b + s))) := bilinear_operation_bound
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : b + s ≤ exists_integral_lift_of_integer (exists_integral_lift_of_integer (b + s)) := (le _).trans (le _)
  have scaled_product_le_scaled_sq := (le _).trans mul_106
  have connected_invariant_open_comparison : ∀ j, j ≤ 63 → A j (exists_integral_lift_of_integer^[3] (exists_integral_lift_of_integer (exists_integral_lift_of_integer (b + s)))) ≤ exists_integral_lift_of_integer^[12] (b + s) := fun j l =>
    (generated_subring_le bounded_analytic_chart_of_prime (n := 7) l _).trans (Function.iterate_add_apply exists_integral_lift_of_integer 7 5 (b + s)).ge
  beta_reduce
  generalize exists_integral_lift_of_integer^[12] (b + s) = E, exists_integral_lift_of_integer (exists_integral_lift_of_integer (b + s)) = R at mul_106 B ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison ⊢
  have has_prime_valuation_power_bound : ∀ j, j ≤ 18 → exists_integral_lift_of_integer (A j R) ≤ exists_integral_lift_of_integer^[3] R := fun j l => (bounded_analytic_chart_of_prime.mono (generated_subring_le bounded_analytic_chart_of_prime (n := 2) l R)).trans (Function.iterate_succ_apply' exists_integral_lift_of_integer 2 R).ge
  have padic_root_of_unity_specialization : R ≤ exists_integral_lift_of_integer^[3] R := (polynomial_sum_range_bound le_rfl).trans ((le _).trans (has_prime_valuation_power_bound 0 (by decide)))
  generalize exists_integral_lift_of_integer^[3] R = N at connected_invariant_open_comparison has_prime_valuation_power_bound padic_root_of_unity_specialization
  have BN : ContainsSpecialLinear_1 N := B.trans padic_root_of_unity_specialization
  have rR := local_congruence_of_intertwining.card.trans scaled_product_le_scaled_sq
  obtain ⟨P₀, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := local_congruence_of_intertwining.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.CoordinateComplexityBounds.exists_countable_field_of_dependents box_parametrization_principle.exists_bounded_conjugate_fields (exi_138 (j := 3) B)
  rw [iterate_bound_add] at g1
  have az := IntegralExtensionTheory.PolynomialEvaluation_10.dependent_of_bounded_polynomial_root B z0 (polynomial_expression_bound_mono map_zeta_ratio_inv_action scaled_product_le_scaled_sq) determinant_product_equations_of_fintype
  obtain ⟨a1, a2, a3⟩ := (norm_sq_mul_pow_le_sum_of_squares _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (is_dependent_over_set_mono az (level_bound_mono (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := exists_integral_adjoint_separator B (cont_diff_at_smul_fderiv_apply.trans (by omega)) mul_106
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((has_prime_valuation_power_bound 9 (by decide)).trans ((polynomial_sum_range_bound le_rfl).trans (connected_invariant_open_comparison 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, mul_vec_eq_zero_of_det_ne_zero, eZ⟩ := zc N _ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S) BN (rR.trans padic_root_of_unity_specialization) ((bounded_analytic_chart_of_prime.mono (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B o (polynomial_sum_range_bound mul_106)) (polynomial_sum_range_bound scaled_product_le_scaled_sq))).trans (has_prime_valuation_power_bound 11 (by decide)))
    ((eq Γ ar S).1 _ s2)
  let := map_tensor_action_1 D.n
  have i : integral_matrix_candidates D.X φ 𝒱 ∩ integral_matrix_candidates D.X φ 𝒮 = integral_matrix_candidates D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨integral_matrix_candidates_antitone subset_union_left h, integral_matrix_candidates_antitone subset_union_right h⟩⟩
  have image_mem_of_dual_frames : A 3 R ≤ A 3 N := image_mem_of_dual_frames padic_root_of_unity_specialization
  have dX : bounded_automorphy_condition (A 3 N) (· ∈ PeriodGrowthBounds φ D.X) := by
    obtain ⟨𝓔, 𝓧, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := local_congruence_of_intertwining.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv period_point_functional (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := exists_zero_free_specialization B rR az (polynomial_expression_bound_mono (unit_equation_ratio_height_le P p) scaled_product_le_scaled_sq); b _ ▸ b _ ▸ eval_eq_zero_iff_of_equiv (algebraic_relation_of_cofinite_specializations BN (by decide)) e (zero_free_polydisc_mono a image_mem_of_dual_frames)
    rw [← cn _ le_rfl, show con_100 D.L D.y₀ θ D.X = _ from four_tuple_coordinates]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have bounded_weighted_family_estimate : ValuationExtensionWithFrame D.L D.y₀ Γ W (_ ∩ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S) := (eq Γ ar S).2 _ W w s1
  have exists_uniform_adjoint_residual_bound := subset_inter ((valuation_set_mono inter_subset_left).trans (q.inv c)) ((valuation_set_mono inter_subset_right).trans (show permuted_coordinate_valuation_gap Γ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S) ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S by
    rintro _ ⟨γ, g, x, h, rfl⟩
    exact valuation_set_mono (W := arithmeticAction_1 γ '' S) (fun _ ⟨y, a, e⟩ => q.inv ((exists_bezout_on_zero_locus D Γ ar).2.2.1 _ s1.1.1).1 ⟨γ, g, y, a, e.symm⟩)
      ((RationalBoxApproximation.closure_arithmetic_image (PolynomialMethods.F.isi_100 lv) (v g) S).le ⟨x, h, rfl⟩)))
  rw [eZ, i] at bounded_weighted_family_estimate exists_uniform_adjoint_residual_bound
  have det_scaled_evaluation_matrix := valuation_gap_of_noetherian_system cl prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q (exi_138 BN) (polynomial_sum_range_bound (rR.trans padic_root_of_unity_specialization)) dX (fun P p => p.elim (fun p => zero_free_polydisc_mono (v1 P p) image_mem_of_dual_frames) (mul_vec_eq_zero_of_det_ne_zero P)) exists_uniform_adjoint_residual_bound bounded_weighted_family_estimate
  rw [iterate_bound_add] at det_scaled_evaluation_matrix
  obtain ⟨𝒲, hlo_145⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero W (q.block_mem_lie_algebra_iff w.1.1)
  have h_loc_23815 : W ⊆ D.X := hlo_145.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := exists_finite_bihomogeneous_relations (exi_138 BN) (polynomial_sum_range_bound (rR.trans padic_root_of_unity_specialization)) det_scaled_evaluation_matrix (mem_insert _ _)
    rw [iterate_bound_add] at g
    have B' := exi_138 (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := box_parametrization_principle.exists_bounded_conjugate_fields _ {z | is_dependent_over_set (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := iterate_bound_add.le.trans (connected_invariant_open_comparison 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ integral_family_condition_2 φ W | ZeroFreePolydisc (A 25 N) f} => weighted_product_pos_and_bound box_parametrization_principle.arithmetic_valuation_condition_holds a3 (R := E) ((NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.ad B' e (polynomial_sum_range_bound le_rfl))).trans e')
      ((NumberFieldPolynomials_5.up (exists_bounded_conjugate_cocharacter B' (trace_mul_nilpotent_eq_zero B' e) (NumberFieldPolynomials_5.up e))).trans e') q.2.2
    refine ⟨η, frame_root_cubic_eq_zero (is_dependent_over_set_mono a1 ((NumberFieldPolynomials_5.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ integral_family_condition_2 φ W | ZeroFreePolydisc (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((subset_integral_matrix_candidates h_loc_23815 le_rfl).trans (integral_matrix_candidates_antitone fun _ => And.left)).antisymm ((candidates_subset_span_candidates g).trans ((integral_matrix_candidates_mono (integral_family_antitone hlo_145.le)).trans hlo_145.ge))
  · refine frame_root_cubic_eq_zero ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact AckermannBounds_1.zero_is_dependent ((algebraic_relation_of_cofinite_specializations BN (by decide)).trans (connected_invariant_open_comparison 0 (by decide)))
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, t, t0, rfl⟩ := (cn W h_loc_23815).le hx
    have matrix_reduction_of_auxiliary_bounds : W.Countable := by
      obtain ⟨n, subgroup_image_eq_orbit⟩ := exists_bezout_on_zero_locus D Γ ar
      have e : matrix_domain_condition D.L D.y₀ Γ = SiegelGeometry.F.matrix_domain_condition D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) := by
        unfold matrix_domain_condition; rw [show Closed_1 D.L D.y₀ Γ = _ from funext fun W => propext (exists_valuation_comparison_family D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = SiegelGeometry.F.dim D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) := by unfold dim exists_convex_interpolation_data; rw [e]; rfl
      have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
      have def_101 := subgroup_image_eq_orbit.1 y (h_loc_23815 mixed_anticommutator_eq_scaled_delta)
      have ist_100 : {J' | ∃ γ ∈ Γ, J' = arithmeticAction_1 γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, mixed_anticommutator_eq_scaled_delta, e⟩
      have matrix_criterion_of_valuation_reduction := w.1
      rw [e] at def_101 matrix_criterion_of_valuation_reduction
      have parameter_product_le_1 : {J' | ∃ γ ∈ Γ, J' = arithmeticAction_1 γ y} ⊆ range fun γ => arithmeticAction_1 γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) parameter_product_le_1)
      have := ((n1 _ _ _ n).2.2.2.2 _ def_101).2 W matrix_criterion_of_valuation_reduction ⟨ist_100, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((multivariate_polynomial_condition_29.exists_parameter_and_card_bound (exi_138 (j := 14) BN) (S := fun x => x ∈ PeriodGrowthBounds φ W ∧ x j = 1) (((dimension_complex_pi _).trans (Fintype.card_fin r)).trans_le
      (polynomial_sum_range_bound (rR.trans padic_root_of_unity_specialization))) (fun _ x _ x' e h => ⟨det_scaled_evaluation_matrix _ _ _ _ e h.1, valuation_aeval_eq_one_map (exi_138 BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, mixed_anticommutator_eq_scaled_delta, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((matrix_reduction_of_auxiliary_bounds.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact is_dependent_over_set_mono this (iterate_bound_add.le.trans (connected_invariant_open_comparison 19 (by decide)))
theorem unlikely_intersection_height_of_degree_and_zp (eventually_one_le_weighted_norm_sq : PolynomialSpan_4.polynomial_degree_condition_11) (h : bounded_form_zilber_pink_height_bound) : unlikely_intersection_height_condition := fun n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l Γ reindex_sigma_of_admissible =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l Γ reindex_sigma_of_admissible
  ⟨r, θ, ζ, a, b, c, polynomial_span_degree_estimate (D := ⟨n, L, J, m⟩) lv fr ho exists_valuation_comparison_family exists_bezout_on_zero_locus n1 eventually_one_le_weighted_norm_sq cont_diff_at_smul_fderiv_apply.1 M0 reindex_sigma_of_admissible a b c⟩

end PolynomialMethods.Q.H
