import P.EventuallyConstantAdjoinOfUltralimit_M44693
import P.ExistsUniformValuationBoundOfIsAlgebra_M69830
import P.MemOfCoordinateExtension_M41291
import P.AutomorphyFactorAction_M72960

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation finite_scale_index.fib_100.InvariantSubmodule
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation)
open analytic_matrix_data.ProjectiveCoordinates (mapped_relation_iff_coeff_eq_zero)
variable {D : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {t : complex_coordinate_condition D.n ℚ} {γ : matrix_transformation_group D.n} {δ : transform_compatible D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def weighted_norm_bound (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem weighted_norm_bound.analytic_at_matrix_of : weighted_norm_bound fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem weighted_norm_bound.algebraic_relation_of_cofinite_specializations (a : ℕ) : weighted_norm_bound fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem weighted_norm_bound.add (a : weighted_norm_bound f) (b : weighted_norm_bound g) : weighted_norm_bound fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem weighted_norm_bound.mul (a : weighted_norm_bound f) (b : weighted_norm_bound g) : weighted_norm_bound fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem weighted_norm_bound.pow (a : weighted_norm_bound f) (k : ℕ) : weighted_norm_bound fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem weighted_norm_bound.le (a : weighted_norm_bound f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := exists_simple_lie_algebra_realization p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem sandwiched_adjoint_mem : D.dyadic_quadratic_valuation_bound U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem ideal_bound_of_field_conditions (h : D.Hom D δ) (d : polynomial_ideal_point_set_condition N δ) : D.OrderedFamilyIso D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem eval_algebra_map_commutes (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : centralizes_rational_vector D x t) : aeval_eq_zero_iff_of_prime_relation δ x = x := by
  exact (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio δ).mulVecLin .id)).2 (fun b m => (lifted_matrix_mul_vec δ b).trans (congrArg cartier_operator_of_perfect_field (h b m)))
    (analytic_matrix_data.ProjectiveCoordinates.local_bound_matrix_image.2 x k)
theorem complex_matrix_eq_map_real_1 (δ : transform_compatible D.n ℚ) : polynomial_differentiation_condition_1.com_124 δ = (exists_positive_trace_ratio δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem affine_relation_arithmetic_action (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (h : D.OrderedFamilyIso D δ) (d : polynomial_ideal_point_set_condition N δ) (g : γ ∈ D.norm_kronecker_eq_mul (3 * N ^ 2)) :
    ∃ γ' ∈ D.norm_kronecker_eq_mul 3, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ'.1 * δ = δ * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.norm_kronecker_eq_mul (3 * N ^ 2), ∃ T : transform_compatible D.n ℤ, ConjugatePeriodLattice 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * exists_congruent_lift_of_small_coordinates ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : exists_congruent_lift_of_small_coordinates ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * exists_congruent_lift_of_small_coordinates ℚ γ * u' * exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ * δ⁻¹ + δ * (lift_mul_inv_and_inv_mul (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨analytic_matrix_data.K.transformation_condition_of_mem cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := mapped_relation_iff_coeff_eq_zero.1 h
  rw [show exists_congruent_lift_of_small_coordinates ℝ _ = exists_positive_trace_ratio ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, matrix_transform_mul_1, matrix_transform_mul_1,
    ← inv_eq_right_inv (analytic_matrix_data.K.trace_ratio_mul_inverse h)]
  exact analytic_on_complex_ball.G.differential_height_family_condition.mul (analytic_on_complex_ball.G.differential_height_family_condition.mul r (mapped_relation_iff_coeff_eq_zero.1 ((lv D 1).2 γ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g)))) ((cn D).2.1 _ r).1
theorem bounded_transcendence_of_action (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (g : γ ∈ D.norm_kronecker_eq_mul 3) (o : D.lie_subspace_compatible V y)
    (h : BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) (V.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) d) : BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) V y d := by
  obtain ⟨-, a, b⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g) o
  have g' := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem g)
  rw [BoundedTranscendenceData, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((uniform_bound_self_adjoint_integral_matrix D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [analytic_on_complex_ball.height_estimate_of_quartic_duplication, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn g' (local_approximation_bound.aeval_mem_valuation_subring_2 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.norm_kronecker_eq_mul M' ≤ D.norm_kronecker_eq_mul M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, conjugate_period_lattice_of_dvd_1 a h.2⟩
theorem bounded_transcendence_mono {M' d' : ℕ} (h : BoundedTranscendenceData D (D.norm_kronecker_eq_mul M') V y d) (a : M ∣ M') (b : d ≤ d') : BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) V y d' := by
  exact fun k => differential_independence_3.local_bound_mono (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem exists_map_of_aeval_eq_zero_iff {S : DerivationEmbeddingInvariance} (exists_rational_intertwiner_of_weight_vanishing : polynomial_differentiation_condition_1.even_theta_size_condition S) (c : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D) : ∃ w r z Δ, TaggedMatrixPreservation D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := exists_rational_intertwiner_of_weight_vanishing D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) 3 c.cut.exists_limit_polynomial_system.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) trace_ratio_one).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (o : D.lie_subspace_compatible U y) (m : E.conjugate_orbit_condition D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.exists_common_valuation_denominator U := by
  have option_equiv_left_rename_some := (count_le_succ_height_mul_pi D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.exists_common_valuation_denominator U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (mem_matrix_centralizer_iff.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, exi_145⟩ := (count_le_succ_height_mul_pi D (U ⊔ D.exists_common_valuation_denominator U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [ad_add_3, add_mulVec, mulVec_add (ad D.L ℚ a'), ad_mul_vec_eq_neg_swap a' b, mem_matrix_centralizer_iff.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (option_equiv_left_rename_some.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [perfect_field_map_add, mulVec_add, derivation_residue_sup]
    exact Submodule.add_mem_sup (o.2.2 a p) (option_equiv_left_rename_some.2.2 a' q)⟩).1
  obtain ⟨v, complex_coordinate_components⟩ := exists_homogeneous_metric_data_1 exi_145
  have z := fun b p q => inf_coordinate_kernel_le_bot complex_coordinate_components (x := b) ⟨p, q⟩
  obtain ⟨is_compatible_lie_extension, pj⟩ := sub_mul_vec_mem_coordinate_space.1 complex_coordinate_components
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.exists_common_valuation_denominator U) (st a h b k)
  rw [E.conjugate_orbit_condition] at m
  generalize U ⊔ D.exists_common_valuation_denominator U = W at *
  generalize fib_100.pairing_condition_of_abs_det_le v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ coordinate_eq_zero_of_single_mem_span D W, ad D.L ℚ a *ᵥ b ∈ coordinate_eq_zero_of_single_mem_span D W := fun a h b k => mem_killing_orthogonal_iff.2 fun w q =>
    (ad_skew_adjoint a b w).trans (neg_eq_zero.2 (mem_killing_orthogonal_iff.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : transform_compatible D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : transform_compatible D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : transform_compatible D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (nat_smul_mem_iff_of_pos is_compatible_lie_extension).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem conjugate_projector_intertwining (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (o : D.lie_subspace_compatible U x) {a : complex_coordinate_condition D.n ℤ} (p : fib_100.ComplexVectorPairData D U a x) (smul_aeval_mem_of_integral : D.lie_subspace_compatible V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0) (h : V ≤ U ⊔ D.exists_common_valuation_denominator U) : D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) x = D.analytic_sequence_of_auxiliary_hypotheses V x ∧ D.dyadic_quadratic_valuation_bound (D.exists_common_valuation_denominator U) x = D.dyadic_quadratic_valuation_bound V x := by
  have option_equiv_left_rename_some := (count_le_succ_height_mul_pi D U x o).2.2.2.1
  have le : D.exists_common_valuation_denominator U ≤ V := fun b m => (z b).2 (mem_matrix_centralizer_iff.1 m _ p.1)
  obtain ⟨s, t⟩ := (polynomial_continuity_2 D _ x option_equiv_left_rename_some).2.1 V smul_aeval_mem_of_integral fun w m => ⟨m.1, derivation_residue_set_le_iff.2 le m.2⟩
  have k : D.dyadic_quadratic_valuation_bound V x ≤ D.dyadic_quadratic_valuation_bound (D.exists_common_valuation_denominator U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (ad_sq_eq_neg o.1 m.2 ▸ ad_mem_of_mem_derivation_residue option_equiv_left_rename_some.2.2 _ (ad_mem_of_mem_derivation_residue (fun b q => ?_) w m.1))
    obtain ⟨u, bracket_quadratic_form_le, v, definable_formula_exists_arrays, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [perfect_field_map_add, mulVec_add, p.2 u bracket_quadratic_form_le (by
      rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le definable_formula_exists_arrays)).1 q), zero_add]
    exact option_equiv_left_rename_some.2.2 v definable_formula_exists_arrays, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem theta_differential_of_height (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (S : DerivationEmbeddingInvariance) :
    differential_polynomial_condition_1 S := by
  intro exists_rational_intertwiner_of_weight_vanishing exists_factorial_unit_bound el fx sum_vanishes_iff_on_uniqueness_sets D cr
  obtain ⟨w, r, z, Δ, E⟩ := exists_map_of_aeval_eq_zero_iff exists_rational_intertwiner_of_weight_vanishing cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C separating_coordinates_smul using fun P => exists_quadratic_lattice_bound (D := D) separating_coordinates_smul P c0
  obtain ⟨c1, exists_factorial_unit_bound⟩ := exists_factorial_unit_bound D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (scaled_mul_mem_filtration D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, self_adjoint_lie_projection_reindex⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ weighted_norm_bound Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow⟩
  obtain ⟨e, he⟩ := weighted_norm_bound.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ curve_point_vanishing_of_fiber_hypotheses)
    (by repeat' first | exact self_adjoint_lie_projection_reindex | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow)
  refine ⟨e, fun y U B M o de bifiltration_and_deriv_compatibility_of_over M0 lie_word_functional_list => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ
  refine bounded_transcendence_of_action cn uniform_bound_self_adjoint_integral_matrix lv lie_compatible_arithmetic_action hγ (count_le_succ_height_mul_pi D U y o).2.2.2.1 ?_
  replace o := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1
  replace de := local_approximation_bound.matrix_condition_map g de
  replace bifiltration_and_deriv_compatibility_of_over : finite_scale_index.E.conjugate_orbit_condition D (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := bifiltration_and_deriv_compatibility_of_over.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
    rw [← valuation_compatible_homogeneous g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [valuation_compatible_homogeneous g]
  generalize U.map (inv_height_bound_iff_mul_mem γ).mulVecLin = U at o de bifiltration_and_deriv_compatibility_of_over
  generalize arithmeticAction_1 γ y = y at o hr
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := gen count_le_succ_height_mul_pi o bifiltration_and_deriv_compatibility_of_over
  obtain ⟨t, x, m, p, n, b⟩ := exists_factorial_unit_bound U y _ _ G o (bounded_integral_flat_relation.mono (separating_coordinates_smul P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -, eight_mul_sq_le_add_three_cube⟩ := (el x m.1 t _ (exists_bounded_annihilating_polynomials p)).2 (norm_sq_mul_pow_le_sum_of_squares b fun i => norm_sq_mul_pow_le_sum_of_squares (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := polynomial_bound_by_sixth_power.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eval_algebra_map_commutes (fun b => (eight_mul_sq_le_add_three_cube b).2) (exists_bounded_annihilating_polynomials p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ fixes_complex_span (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [fixes_complex_span, sub_mulVec, sub_eq_zero]) (eight_mul_sq_le_add_three_cube b)
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := conjugate_projector_intertwining count_le_succ_height_mul_pi polynomial_continuity_2 ((polynomial_continuity_2 D U y o).1 x m).1 p (lie_compatible_of_small_range (d2 0).1) z fun b q => lift_compatibility_of_intertwining _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [BoundedTranscendenceData, ← l1, ← exists_square_decomposition_of_quartic] at k
  rw [Fin.sum_univ_one] at d1
  refine bounded_transcendence_mono (sum_vanishes_iff_on_uniqueness_sets D w r _ Δ M _ y x _ E M0 lie_word_functional_list (count_le_succ_height_mul_pi D U y o).2.2.2.1 ⟨m.1, derivation_residue_set_le_iff.2 (derivation_space_le le_rfl) m.2⟩
    (bounded_transcendence_mono k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
