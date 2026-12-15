import P.NumberFieldZetaCondition_M78878
import P.PeriodGrowthBounds_M20114
import P.ExistsContinuousPolynomialDividedDiffe_M42837
import P.AevalPreservesCongruence_M13995
import P.ExistsComplementaryRankMinor_M01072
import P.ExistsAnalyticInverseAdd_M15253
import P.DifferentialGeneratingSystem_M06210

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Q.H
open finite_scale_index MvPolynomial PolynomialMethods.K PolynomialMethods.PadicComplexRealization PolynomialMethods.B.FiniteRelationWitnesses PolynomialMethods.B.rational_matrix_point_condition Set NumberFieldPolynomials_5
variable {D : IsHypersurfacePresentation} {r N k j : ℕ} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {Γ : Subgroup (matrix_transformation_group D.n)} {η : ℂ}

theorem is_form_eval_homogeneous (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm_1 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => is_form_add) eq_zero_of_ne_nonzero fun m a => ?_
  have := is_form_mul (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (is_form_prod Finset.univ fun i => is_form_pow (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem polynomial_expression_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} (h : PolynomialExpressionBound k P) (l : k ≤ N) : PolynomialExpressionBound N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem bounded_analytic_chart_of_prime : GradedFractionGenerators exists_integral_lift_of_integer := ⟨fun _ _ h => J.valuation_matrix_aeval 20 (Nat.add_le_add_right h 9), fun R => (J.iterate_ack_le_succ_1 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem bilinear_operation_bound : ContainsSpecialLinear_1 (exists_integral_lift_of_integer k) := le_trans (by decide) (J.geometric_bound_le_ack (m := 19) (i := 3) (by decide) (by decide) _)
theorem image_mem_of_dual_frames (h : k ≤ N) : A j k ≤ A j N := (J.valuation_matrix_aeval 6).iterate j h
attribute [local irreducible] A exists_integral_lift_of_integer
theorem valuation_aeval_eq_one_map (b : ContainsSpecialLinear_1 N) {x x' : Fin r → ℂ} (e : Eqv period_point_functional N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (zero_free_polydisc_variable (le_trans (by decide) b) _) (AckermannBounds_1.zero_free_polydisc_const (prime_finset_condition_6.eq_one_iff_eventually_eq_one b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem exists_zero_free_specialization_1 (b : ContainsSpecialLinear_1 N) (c : r + 1 ≤ N) (a : is_dependent_over_set N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : ZeroFreePolydisc N P) :
    ∃ Q, ZeroFreePolydisc (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : GeneratedDegreeBound ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, AckermannBounds_1.zero_free_polydisc_const a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), zero_free_polydisc_variable l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : GeneratedDegreeBound ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, zero_free_polydisc_rename_2 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ _ _ N b (((dimension_complex_pi _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((dimension_complex_pi _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, zero_free_polydisc_rename_2 (polynomial_sum_range_bound l) (fun _ _ e => Prod.ext e rfl) bracket_quadratic_form_le, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (definable_formula_exists_arrays x).symm⟩
theorem exists_zero_free_specialization (b : ContainsSpecialLinear_1 N) (c : r ≤ N) (a : is_dependent_over_set (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : PolynomialExpressionBound N P) :
    ∃ Q, ZeroFreePolydisc (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (exists_zero_free_specialization_1 (exi_138 b) (NumberFieldPolynomials_5.ad (j := 1) b (polynomial_sum_range_bound c) (algebraic_relation_of_cofinite_specializations b (by decide))) a (zero_free_polydisc_mono (IntegralExtensionTheory.PolynomialEvaluation_10.zero_free_polydisc_of_expression_bound b h) (polynomial_sum_range_bound le_rfl))).imp fun _ q =>
    ⟨zero_free_polydisc_mono q.1 iterate_bound_add.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem exists_integral_adjoint_separator {n κ R : ℕ} (b : ContainsSpecialLinear_1 R) (c : n ≤ R) (l : κ ≤ R) : characteristic_locus n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  exists_bounded_conjugate_cocharacter b ((U.CoordinateComplexityBounds.norm_word_sum_le _ _).trans ((ack_le_ack (by decide) (NumberFieldPolynomials_5.ad (j := 6) b (NumberFieldPolynomials_5.ad b (NumberFieldPolynomials_5.ad b (level_bound_mono (by decide)) (algebraic_relation_of_cofinite_specializations b (by decide))) (polynomial_sum_range_bound l))
    (NumberFieldPolynomials_5.ad b (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (polynomial_sum_range_bound c) (algebraic_relation_of_cofinite_specializations b (by decide))) (algebraic_relation_of_cofinite_specializations b (by decide))))).trans_eq iterate_bound_succ.symm)) (level_bound_mono (by decide))
variable (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift)
include lv fr ho exists_valuation_comparison_family exists_bezout_on_zero_locus n1
theorem polynomial_criterion_of_level_bounds {M s : ℕ} {ζ : ℂ} (cont_diff_at_smul_fderiv_apply : D.n ≤ s) (M0 : 0 < M) (local_congruence_of_intertwining : ProjectiveImageCriterion D.L D.y₀ θ M (exists_integral_lift_of_integer s) ζ)
    (norm_sq_mul_pow_le_sum_of_squares : derivation_scalar_integrality D.L D.y₀ θ M ζ (characteristic_locus D.n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (eq : coefficient_growth_condition D.L D.y₀ θ M fun ω => exists_integral_lift_of_integer (ω + s)) :
    degree_sequence_condition D.L D.y₀ θ M fun b => exists_integral_lift_of_integer^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up', -⟩ := RationalBoxApproximation.PadicComplexRealization.coordinate_extensionality lv fr ho (Γ := D.norm_kronecker_eq_mul M) (u.trans v)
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
  have cl : ∀ 𝒢, Closed_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) (integral_matrix_candidates D.X φ 𝒢) := fun 𝒢 => by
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
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ W, Closed_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) W → ∃ 𝒢, W = integral_matrix_candidates D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (norm_sq_mul_pow_le_sum_of_squares _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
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
  obtain ⟨a1, a2, a3⟩ := (norm_sq_mul_pow_le_sum_of_squares Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (is_dependent_over_set_mono az (level_bound_mono (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := exists_integral_adjoint_separator B (cont_diff_at_smul_fderiv_apply.trans (by omega)) mul_106
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((has_prime_valuation_power_bound 9 (by decide)).trans ((polynomial_sum_range_bound le_rfl).trans (connected_invariant_open_comparison 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, mul_vec_eq_zero_of_det_ne_zero, rfl⟩ := zc N _ S BN (rR.trans padic_root_of_unity_specialization) ((bounded_analytic_chart_of_prime.mono (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B o (polynomial_sum_range_bound mul_106)) (polynomial_sum_range_bound (by omega)))).trans (has_prime_valuation_power_bound 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := exists_uniform_integral_span_bound lv M0 u v
  obtain ⟨T, -, q⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus (polynomial_condition_of_prime_field lv fr) (PolynomialMethods.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := PolynomialMethods.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (PolynomialMethods.F.isi_100 lv)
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
  have bounded_weighted_family_estimate := (eq Γ u v _).2 _ W w s1
  have exists_uniform_adjoint_residual_bound := subset_inter ((valuation_set_mono inter_subset_left).trans (q.inv c)) ((valuation_set_mono inter_subset_right).trans (q.inv ((exists_bezout_on_zero_locus D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at bounded_weighted_family_estimate exists_uniform_adjoint_residual_bound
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
theorem eventually_uniform_galois_estimate (h : denominator_number_field_valuation_condition) : number_field_zeta_condition := fun n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l; ⟨r, θ, ζ, a, b, c, polynomial_criterion_of_level_bounds (D := ⟨n, L, J, m⟩) lv fr ho exists_valuation_comparison_family exists_bezout_on_zero_locus n1 cont_diff_at_smul_fderiv_apply.1 M0 a b c⟩

end PolynomialMethods.Q.H
