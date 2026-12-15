import P.ExistsUniformValuationBoundOfIsAlgebra_M23767
import P.FieldTowerPolynomialCriterion_M33077
import P.GaloisEquivariantOrbitData_M77131
import P.ContDiffAtSmulFderivApply_M33808
import P.PolynomialContinuity_M27385

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Filter Topology W.IntegralPolynomials_2 polynomial_differential_condition_15.A
open MvPolynomial (eval X aeval)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 stacked_period_matrix disjoint_average_norm_dist_bounds nondegenerate_matrix_conditions_hold number_field_evaluation_estimate HomogeneousEliminationData FiniteRelationWitnesses)
open W (bifiltration_and_deriv_compatibility_of_over ThetaLevelHypotheses valuative_differential_condition Int differential_anticommutes_with_action bounded_presentation_embedding)
open analytic_on_complex_ball (sum_100 local_parameter)
open polynomial_differential_condition_15 (field_range_le_of_ratios_generate characteristic_locus)
open polynomial_differential_condition_15.K (ConvexCoordinateChart)
open H (inner_product_bound_pos_2)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff algebraic_adjoin_of_dimension_gap)
variable {D : IsHypersurfacePresentation} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {𝒥 f : complex_coordinate_condition D.n ℝ → ℂ}
  {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ}

def up (n : 0 < N) (c : FiniteRelationWitnesses g M) : FiniteRelationWitnesses g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem evaluation_up_level (n : 0 < N) (σ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : number_field_evaluation_estimate (M * N) σ (up n c) = number_field_evaluation_estimate M σ c := congrArg (SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem exists_polynomial_on_weight_spaces {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((projection_eq_of_bracket_eq_zero y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev_aeval, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem exists_theta_wronskian_bound (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions D 1 τ p b 𝒥) (j : ℕ) : EvenAutomorphicFunctionConditions D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(polynomial_differential_condition_15.K.period_comparison_family D).pow_mem exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 j, exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.2⟩, exists_rational_intertwiner_of_weight_vanishing.isi_100.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, exists_rational_intertwiner_of_weight_vanishing.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def orbit_approximation (M : ℕ) (γ : matrix_transformation_group D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ number_field_evaluation_estimate M (τ (arithmeticAction_1 γ y)) = s • number_field_evaluation_estimate M (τ y) ∧
  𝒥 (arithmeticAction_1 γ y) * s ^ (2 * b) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p * 𝒥 y

variable (h : IterateGrowthBounds D 1 r τ B q)
include h
theorem exists_analytic_coordinate_chart (c : ConvexCoordinateChart D β cd) (ho : ∀ i j, D.DifferentiablePointGerm (τ · i j)) (m : y ∈ D.X) : SiegelGeometry.AnalyticLocalSection ((fun v => τ (field_range_le_of_ratios_generate D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' characteristic_locus D β)) (τ y) (differential_anticommutes_with_action D) ((cd y + ·) ⁻¹' characteristic_locus D β) fun v => τ (field_range_le_of_ratios_generate D β (cd y + v)) := by
  have m0 := eventual_integrality_after_extension (analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (differential_anticommutes_with_action D) → ℂ) →ₗ[ℂ] WittCoordinateLift g, ∀ x ∈ D.X, (τ x - disjoint_average_norm_dist_bounds (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - disjoint_average_norm_dist_bounds (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.is_analytic_over_of_involution_preserving r (β i) * stacked_period_matrix (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.eventually_analytic_orbit_relation h (eventual_integrality_after_extension a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (stacked_period_matrix (τ x) * V).toRows₂ = V by rw [stacked_period_matrix, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' characteristic_locus D β := by simpa using (c.inv y m).1
  have e0 : field_range_le_of_ratios_generate D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ characteristic_locus D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.det_period_sub_conj_ne_zero h (eventual_integrality_after_extension (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (eventual_integrality_after_extension (c.mem _ a).1) (eventual_integrality_after_extension m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (field_range_le_of_ratios_generate D β (cd y + v)) i j) ((cd y + ·) ⁻¹' characteristic_locus D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.integral_of_derivation_valuation_bounds.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.commuting_span_involution_bound.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (SiegelGeometry.co (τ D.y₀) σ * (τ D.y₀ - disjoint_average_norm_dist_bounds (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (SiegelGeometry.polynomial_continuity g _ (rat_cast_single_one h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [SiegelGeometry.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - disjoint_average_norm_dist_bounds (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (disjoint_average_norm_dist_bounds (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - disjoint_average_norm_dist_bounds (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions D 1 τ p b 𝒥)
include exists_rational_intertwiner_of_weight_vanishing
theorem bound_succ_of_transfer (m : y ∈ D.X) : 𝒥 y ≠ 0 := exists_rational_intertwiner_of_weight_vanishing.isi_100.elim fun _ a => R.derivation_criterion_of_generators h a.1 a.2 (eventual_integrality_after_extension m)
theorem orbit_approximation.fif_100 (v : orbit_approximation D p b τ 𝒥 M γ) (L : Γ ≤ D.norm_kronecker_eq_mul 3) (a : γ ∈ Γ) (hf : FilteredRationalSection D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    number_field_evaluation_estimate M (τ (arithmeticAction_1 γ y)) = s • number_field_evaluation_estimate M (τ y) ∧ f (arithmeticAction_1 γ y) / 𝒥 (arithmeticAction_1 γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (bound_succ_of_transfer h exists_rational_intertwiner_of_weight_vanishing (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (L a)) m))) (pow_ne_zero _ (bound_succ_of_transfer h exists_rational_intertwiner_of_weight_vanishing m)),
      (filtered_section_one_iff.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem exists_compact_subset_of_power_bound (bp : linear_relations_analytic_matrix_condition) (pr : minor_vanishing_differential_condition) (s : valuative_differential_condition D) (c : ConvexCoordinateChart D β cd) (p0 : 0 < p) (L : Sig_100 D Γ Y)
    (recursive_bound_iff_norm_le : ∀ k f, D.OrthogonalTripotentDecomposition 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖valuation_bound_weighted_family D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, exists_fixed_tripotent_of_idempotent M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = arithmeticAction_1 γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, wei_121, -, ζ, evr_100, blm_100⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, def_100, par_102⟩ : ∃ ξ : complex_coordinate_condition D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.OrthogonalTripotentDecomposition 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨polynomial_differential_condition_15.K.tripotent_decomposition_sum (ι := Unit) (F := 0) ∅ (by simp), evr_100⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => recursive_bound_iff_norm_le w _ (polynomial_differential_condition_15.K.orthogonal_decomposition_pow (def_100 i) p)
  obtain ⟨C₀, c0, e⟩ := exists_rational_intertwiner_of_weight_vanishing.isi_100
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl def_100 c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) wei_121 fun k f a =>
    (blm_100 k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (par_102 y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := factorial_cardinality_bound L
  refine ⟨⋃ δ ∈ (S : Set (matrix_transformation_group D.n)) ∩ (D.norm_kronecker_eq_mul 3 : Set (matrix_transformation_group D.n)), arithmeticAction_1 δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap a.2) (shifted_commutator_sandwich_eq_zero m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      mul_106.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) K := by_contra fun o => by
    have scaled_product_le_scaled_sq := ad_mul_vec_eq_inclusion_mul_ad_mul_projection y ⟨m, o⟩
    have wed_100 := fun i => hC i y m
    generalize ξ y = v at scaled_product_le_scaled_sq wed_100
    have card_orthogonal_set_le := compare_scaled_points v 1 p
    simp only [norm_one, one_mul] at card_orthogonal_set_le
    have symmetric_shear_conjugation := inner_product_bound_pos_2 m
    have n0 := (rat_cast_single_one h m).2.det_pos
    have connected_invariant_open_comparison : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖number_field_evaluation_estimate M (τ y)‖ ^ (2 * b)) ^ w := (card_orthogonal_set_le.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((wed_100 i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [valuation_bound_weighted_family, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (scaled_product_le_scaled_sq.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) scaled_product_le_scaled_sq)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (sum_100 D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖number_field_evaluation_estimate M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (sum_100 D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * sum_100 D y ^ p * ‖number_field_evaluation_estimate M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * exists_fixed_tripotent_of_idempotent M (τ y) ^ b) ^ w := by rw [e y (eventual_integrality_after_extension m), exists_fixed_tripotent_of_idempotent]; ring
      _ ≤ _ := by
        have : 0 ≤ exists_fixed_tripotent_of_idempotent M (τ y) := by rw [exists_fixed_tripotent_of_idempotent]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : SiegelGeometry.Sig_100 g (M * N) 𝒯) (n0 : 0 < N) (combine_algebra_blocks : analytic_polynomial_bound_3 g M b)
include L' n0 combine_algebra_blocks
theorem theta_action_eq (a : γ ∈ D.norm_kronecker_eq_mul 3) {δ : SiegelGeometry.GermExpressionBound g} (s : ∀ σ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate (M * N) σ) (number_field_evaluation_estimate (M * N) (SiegelGeometry.arithmeticAction_1 δ.1 σ))) (c : SiegelGeometry.congruent_at_prime 3 δ.1 1)
    (e : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1), τ (arithmeticAction_1 γ y) = SiegelGeometry.arithmeticAction_1 δ.1 (τ y)) : orbit_approximation D p b τ 𝒥 (M * N) γ := fun y m => by
  have exi_145 : ∀ σ (t : ℂ), number_field_evaluation_estimate (M * N) (SiegelGeometry.arithmeticAction_1 δ.1 σ) = t • number_field_evaluation_estimate (M * N) σ → number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 δ.1 σ) = (t : ℂ) • number_field_evaluation_estimate M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, evaluation_up_level] using congrFun e (up n0 i)
  refine (s _ (rat_cast_single_one h m)).imp fun t v => ⟨v.1, e y (eventual_integrality_after_extension m) ▸ v.2, ?_⟩
  rw [combine_algebra_blocks δ t _ (rat_cast_single_one h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (exi_145 σ t)) (exi_145 _ t v.2)]
  exact exists_rational_intertwiner_of_weight_vanishing.eqv γ a δ c (by simp) e y (eventual_integrality_after_extension m)

theorem localization_specialization_agreement (L : Γ ≤ D.norm_kronecker_eq_mul 3) (exi_145 : d * 3 ∣ N) (sp : FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : HomogeneousEliminationData (number_field_evaluation_estimate (M * N) (τ x)) (number_field_evaluation_estimate (M * N) (τ y))) : ∃ γ ∈ Γ, arithmeticAction_1 γ x = y ∧ orbit_approximation D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bounded_aeval_int⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := bounded_aeval_int.sep _ (rat_cast_single_one h m) _ (rat_cast_single_one h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : SiegelGeometry.GermExpressionBound g, SiegelGeometry.congruent_at_prime (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ exi_130 g, SiegelGeometry.arithmeticAction_1 δ'.1 σ = SiegelGeometry.arithmeticAction_1 δ.1 σ := by
    refine (bounded_aeval_int.symplectic_phase_eq δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := nondegenerate_matrix_conditions_hold g
    rw [l1, l1, ← (exi_119 (SiegelGeometry.upper_half_plane_action (SiegelGeometry.exists_derivation_over_algebraic_extension δ.1) σ)).2, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (SiegelGeometry.upper_half_plane_action · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : SiegelGeometry.congruent_at_prime (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((exi_145.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, lift_compatibility_of_intertwining⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (rat_cast_single_one h m)).symm)
  exact ⟨γ, g1, g2, theta_action_eq h exists_rational_intertwiner_of_weight_vanishing L' n0 combine_algebra_blocks (L g1) (fun σ o => a σ o ▸ ((SiegelGeometry.binary_map_spec g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) lift_compatibility_of_intertwining⟩

omit h exists_rational_intertwiner_of_weight_vanishing L' n0 combine_algebra_blocks
theorem germ_estimate_of_nonzero_base_value {κ : Type} {z : complex_coordinate_condition D.n ℝ → κ → ℂ} (differential_system_pairing : continuous_differential_condition_4) (s : valuative_differential_condition D) (ir : D.root_algebra_compatibility D.X) (L : Sig_100 D Γ Y) (exi_122 : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.DifferentiablePointGerm (z · i)) (nz : z D.y₀ ≠ 0) (bound_succ_of_transfer : ∀ y ∈ D.X, 𝒥 y ≠ 0) (matrix_transform_bound_mono_1 : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      FilteredRationalSection D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, PolynomialGrowthFiltration D.X 1 z (differential_anticommutes_with_action D) Δ := by
  obtain ⟨c, differential_system_pairing⟩ := differential_system_pairing D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero exi_122.ne'
  refine ⟨((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ differential_anticommutes_with_action D, fun j n P u li => (differential_system_pairing D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (coordinate_factor_ne_zero_1 (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (rho_single y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => matrix_transform_bound_mono_1 j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((polynomial_differential_condition_15.K.period_comparison_family D).pow_mem (hz i) (b * j)) (polynomial_differential_condition_15.K.differentiable_germ_eval (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (bound_succ_of_transfer y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end finite_scale_index.polynomial_differentiation_condition_1.U
