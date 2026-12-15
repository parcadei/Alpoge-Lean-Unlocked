import P.FieldRangeLeOfRatiosGenerate_M76490

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
variable {n : ℕ} {D : IsHypersurfacePresentation}

theorem base_change_matrix_eq (γ : matrix_transformation_group n) : bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem over_mul (A B : transform_compatible n ℚ) : bifiltration_and_deriv_compatibility_of_over (A * B) = bifiltration_and_deriv_compatibility_of_over A * bifiltration_and_deriv_compatibility_of_over B := matrix_transform_mul_1 A B

theorem factorial_cardinality_bound {Γ : Subgroup (matrix_transformation_group D.n)} {Y : ℕ} (v : Sig_100 D Γ Y) : ∃ R : Finset (matrix_transformation_group D.n), R.card ≤ Y ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ δ ∈ R,
    δ ∈ D.norm_kronecker_eq_mul 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3))
  exact ⟨Finset.univ.image fun q : D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.norm_kronecker_eq_mul 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem exists_matrix_action_bound (w : adjoint_differential_measure_condition) : valuation_derivation_principle fun c D X => 0 < c ∧ ∀ Z y, WronskianValuationBounds D Z y → ∃ P, matrix_action_bound D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [pullback_eq_cast_transpose_row, ← quadratic_form_eq_neg_dot_product]
      exact (a i).trans (pow_le_restrict_scalars Y c.le_succ)⟩⟩⟩

theorem aeval_vanishes_iff_of_ordered_iso (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (transform_compatible D.n ℚ × complex_coordinate_condition D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (eval_product_coeff_relation n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.OrderedFamilyIso D α → rational_matrix_bound_2 B α →
      aeval_eq_zero_iff_of_prime_relation α x = x → matrix_action_bound D x P T → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ p ∈ s, p.1 * pairing_condition_of_abs_det_le γ = pairing_condition_of_abs_det_le γ * α ∧ aeval_eq_zero_iff_of_prime_relation p.1 p.2 = p.2 ∧ SubspaceDivisorData D (1 / B) p.2 (arithmeticAction_1 γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := exists_multiple_of_eigenvalue_mem l t (A := {p : (transform_compatible D.n ℚ × complex_coordinate_condition D.n ℝ) × matrix_transformation_group D.n × ℕ // matrix_action_bound D p.1.2 p.2.1 T ∧ N.ProductFieldAutomorphism D (bifiltration_and_deriv_compatibility_of_over p.1.1) ∧
      bifiltration_and_deriv_compatibility_of_over p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (exists_common_pullback_ring a.1.2.1).repr ((a.1.2.2 : ℝ) • bifiltration_and_deriv_compatibility_of_over a.1.1.1 *ᵥ exists_common_pullback_ring a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (exists_common_pullback_ring a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (eval_product_coeff_relation n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := sq_le_pow_add_of_le_pow t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact norm_bound_operator_action t k (by omega)
      · have := quadratic_form_map_mul_vec a x (exists_common_pullback_ring P i) (exists_common_pullback_ring P i)
        rw [e] at this
        exact norm_bound_operator_action t (s.scalar_tower_polynomial_comparison l ((approximate_quadratic_form_smul_diag _ _).trans_le (zero_free_polydisc_mul t k (this.trans_le (s.tendsto_of_flat_valuation_transfer i)) ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _))) j) (by omega)
      · exact norm_bound_operator_action t (s.field_range_le_of_ratios_generate l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, bracket_quadratic_form_le, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact zero_free_polydisc_mul t le_rfl (shifted_power_le_power t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (finite_family_of_ordered_iso_1 a).1, e, (Nat.cast_le.2 bracket_quadratic_form_le).trans b, d⟩
  dsimp only at v
  have r := finite_family_of_congruent_lift v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((over_mul _ _).trans
    (.trans ?_ (over_mul _ _).symm)), e', s'.1, (quotient_mk_eq_of_eventually_eq _ _ _).ge.trans (quadratic_form_sub_le (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [base_change_matrix_eq]
    refine toLin'.injective ((exists_common_pullback_ring P).ext fun i => (exists_common_pullback_ring P').ext_elem fun j => ?_)
    have shifted_commutator_sandwich_eq_zero : (q' : ℝ) = q := eq_of_integral_dist_lt_one ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have mul_106 := eq_of_integral_dist_lt_one (exists_integral_basis_coordinate (smul_mul_vec_mem_laurent_space d' (coordinate_mem_field_1 i)) j) (exists_integral_basis_coordinate (smul_mul_vec_mem_laurent_space d (coordinate_mem_field_1 i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, shifted_commutator_sandwich_eq_zero] at mul_106
    simp only [toLin'_apply, ← mulVec_mulVec, pullback_ring_congr, repr_change_basis_apply]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') mul_106
  · rw [arithmeticAction_1, repr_change_basis_apply]
    exact k (2, i, i)
  · have constantZero_1 : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le bracket_quadratic_form_le)
    rw [← pullback_ring_congr (P := P), quadratic_form_map_mul_vec r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos constantZero_1 2), ← pow_mul]
    exact (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t constantZero_1.le (b.trans_eq (pow_one T).symm)) (o097893 l t ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _) (s.tendsto_of_flat_valuation_transfer i))
      (mul_nonneg (sq_nonneg _) ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _))).trans (pow_le_restrict_scalars t (by omega))

theorem lie_102 (w : adjoint_differential_measure_condition) : intermediate_field_valuation_extension_property := fun n => by
  classical
  obtain ⟨c, w⟩ := exists_matrix_action_bound w n
  refine ⟨1 + c * (e2 n + (eval_product_coeff_relation n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have exi_122 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := aeval_vanishes_iff_of_ordered_iso l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := factorial_cardinality_bound v
  refine ⟨(R ×ˢ S).image fun p => (pairing_condition_of_abs_det_le p.1 * p.2.1 * pairing_condition_of_abs_det_le p.1⁻¹, arithmeticAction_1 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := finite_family_of_congruent_lift g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ spe_100, ?_⟩
  · show exists_congruent_lift_of_small_coordinates ℚ δ * p.1 * exists_congruent_lift_of_small_coordinates ℚ δ⁻¹ * exists_congruent_lift_of_small_coordinates ℚ (δ * γ) = exists_congruent_lift_of_small_coordinates ℚ (δ * γ) * α
    rw [mul_assoc, ← lift_mul_eq_lift_add, inv_mul_cancel_left, lift_mul_eq_lift_add, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show bifiltration_and_deriv_compatibility_of_over _ *ᵥ exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ p.2 = exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ p.2
    rw [over_mul, over_mul, base_change_matrix_eq, base_change_matrix_eq, mulVec_mulVec, mul_assoc, (lift_mul_inv_and_inv_mul δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← quotient_mk_eq_of_eventually_eq, ← quadratic_form_map_mul_vec r.1, mulVec_sub] at finite_prime_condition_of_max_valuation_diff
    rw [← quotient_mk_eq_of_eventually_eq, local_approximation_bound.matrix_mul_action_eq_comp_apply]
    exact finite_prime_condition_of_max_valuation_diff

theorem valuation_extension_of_derivative_bound : valuation_extension_of_local := fun _ => lie_102

end finite_scale_index.polynomial_differentiation_condition_1.U
