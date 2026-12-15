import P.ExistsQuarticDuplicationMatrix_M76206
import P.ExistsSpanningFamiliesOfPowerBound_M34913

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.IntegralMatrixPolynomials
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2)
theorem exists_bounded_level_multiplier (D D' : IsHypersurfacePresentation) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : valuative_differential_condition D) (s' : valuative_differential_condition D') (b : bounded_presentation_embedding D' D p N N)
    (k' : |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.norm_kronecker_eq_mul (M * q), ∃ γ ∈ D.norm_kronecker_eq_mul (3 * M), pairing_condition_of_abs_det_le γ * p = p * pairing_condition_of_abs_det_le γ' := by
  obtain ⟨q, q0, bracket_quadratic_form_le, hq⟩ := projection_denominator_iff.1 b.1
  choose P component_mul_projection_apply using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : IsHypersurfacePresentation, (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun D z => killing_det_ne_zero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, exists_valuation_witnesses⟩ : ∃ d, d = (scaled_mul_mem_filtration D.L ℤ).det * (scaled_mul_mem_filtration D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (exists_valuation_witnesses ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [exists_valuation_witnesses, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have minpoly_eq_of_monic_irreducible : ∀ {n} (A B : transform_compatible n ℤ), fib_100.pairing_condition_of_abs_det_le (A * B) = fib_100.pairing_condition_of_abs_det_le A * fib_100.pairing_condition_of_abs_det_le B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have bracket_quadratic_form_le : ∀ {n}, fib_100.pairing_condition_of_abs_det_le (1 : transform_compatible n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : transform_compatible n ℤ), fib_100.pairing_condition_of_abs_det_le (1 + t • A) = 1 + t • fib_100.pairing_condition_of_abs_det_le A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.norm_kronecker_eq_mul (M * (3 * d.natAbs)), ∃ G, ConjugatePeriodLattice (3 * M) G 1 ∧ fib_100.pairing_condition_of_abs_det_le G * p = p * pairing_condition_of_abs_det_le γ' ∧ ∀ ω ∈ matrix_sequence_congruence D, ω * fib_100.pairing_condition_of_abs_det_le G = fib_100.pairing_condition_of_abs_det_le G * ω := fun γ' h => by
    choose Z z using (((canonical_heights D' _).1 γ').1 h).2
    have e : pairing_condition_of_abs_det_le γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • fib_100.pairing_condition_of_abs_det_le (of Z) :=
      (congrArg fib_100.pairing_condition_of_abs_det_le (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, fib_100.conjugate_period_lattice_refl, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := ext s' (s := fib_100.pairing_condition_of_abs_det_le (of Z)) fun ω w => (fib_100.analytic_growth_of_local_bounds (Nat.pos_of_ne_zero M0)).1 (by
      have := commute_of_commute_ad ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [exists_positive_trace_ratio] using congrArg (Rat.cast : ℚ → ℝ) (component_mul_projection_apply i j)) t1 t2
    have g : fib_100.pairing_condition_of_abs_det_le (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← exists_valuation_witnesses, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := A γ' h
  obtain ⟨G', -, f2, map_ring_bifiltration_exp_mul_exp⟩ := A _ (inv_mem h)
  have weighted_projectors_mul_inverse := (((canonical_heights D' _).1 γ').1 h).1
  have sum_imaginary_smul_eq := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := sum_imaginary_smul_eq ((minpoly_eq_of_monic_irreducible ..).trans ((lift_unique_of_jacobian b (fun ω w => by rw [← mul_assoc, lift_compatibility_of_intertwining ω w, mul_assoc, map_ring_bifiltration_exp_mul_exp ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show pairing_condition_of_abs_det_le γ' * pairing_condition_of_abs_det_le γ'⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans bracket_quadratic_form_le.symm))
  let γ : matrix_transformation_group D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.SurjectiveParabolicLieEndomorphism D.L (fib_100.pairing_condition_of_abs_det_le G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (fib_100.pairing_condition_of_abs_det_le G) ∘ₗ matrix_to_derivation_polynomial D.L ℚ)
      (LinearMap.mulRight ℚ (fib_100.pairing_condition_of_abs_det_le G) ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ (fib_100.pairing_condition_of_abs_det_le G).mulVecLin)) fun ω w x => by
    change fib_100.pairing_condition_of_abs_det_le G * ad D.L ℚ _ = ad D.L ℚ (fib_100.pairing_condition_of_abs_det_le G *ᵥ _) * fib_100.pairing_condition_of_abs_det_le G
    rw [mulVec_mulVec _ _ ω, ← lift_compatibility_of_intertwining ω w, ← mulVec_mulVec, (conjugate_commutation_criterion w).ad, (conjugate_commutation_criterion w).ad, ← mul_assoc, ← lift_compatibility_of_intertwining ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (lift_unique_of_jacobian b (fun ω w => by rw [← mul_assoc, lift_compatibility_of_intertwining ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, lift_compatibility_of_intertwining ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show pairing_condition_of_abs_det_le γ' * _ = _ from mul_ad_eq_ad_mul weighted_projectors_mul_inverse x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.SurjectiveParabolicLieEndomorphism D.L G := fun x => sum_imaginary_smul_eq ((minpoly_eq_of_monic_irreducible ..).trans (Eq.trans (by
    rw [show fib_100.pairing_condition_of_abs_det_le (ad D.L ℤ x) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) from fib_100.map_ad_integral_lie_bracket D.L (Int.castRingHom ℚ) x, hm, ← fib_100.int_mul_vec_cast_rat]
    exact congrArg (· * _) (fib_100.map_ad_integral_lie_bracket D.L (Int.castRingHom ℚ) _).symm) (minpoly_eq_of_monic_irreducible ..).symm))
  have frame_residual : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : matrix_transformation_group D.n) (g' : matrix_transformation_group D'.n), L.SurjectiveParabolicLieEndomorphism D.L g.1 → pairing_condition_of_abs_det_le g * p = p * pairing_condition_of_abs_det_le g' → g' ∈ D'.norm_kronecker_eq_mul (M * (3 * d.natAbs)) → arithmeticAction_1 g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : matrix_transformation_group n), exists_positive_trace_ratio (pairing_condition_of_abs_det_le g) = exists_congruent_lift_of_small_coordinates ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : arithmeticAction_1 g (aeval_eq_zero_iff_of_prime_relation p D'.y₀) = aeval_eq_zero_iff_of_prime_relation p (arithmeticAction_1 g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show exists_congruent_lift_of_small_coordinates ℝ g * exists_positive_trace_ratio p = exists_positive_trace_ratio p * exists_congruent_lift_of_small_coordinates ℝ g' by
      simpa only [matrix_transform_mul_1, r] using congrArg exists_positive_trace_ratio e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (exists_congruent_lift_of_small_coordinates ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ frame_residual, u⟩ (Set.forall_mem_image.2 fun _ c => L.SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension (fun x => ?_) (lift_mul_inv_and_inv_mul g).1 (mem_homogeneous_system_1 c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((canonical_heights D' _).1 g').1 m).1.2.le ⟨_, frame_residual, rfl⟩))).symm
    rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg fib_100.ResidueMatrixSubmodule.projective_line_zero_count (a (Pi.single i 1))
    rw [map_mul, map_mul, fib_100.ResidueMatrixSubmodule.map_ad_int_eq_real, fib_100.ResidueMatrixSubmodule.map_ad_int_eq_real, fib_100.ResidueMatrixSubmodule.coordinate_map_mul_vec, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← one_matrix_action D.X, ← mul_inv_cancel γ, matrix_mul_action_eq_comp_apply]
    exact Set.image_mono (mv γ⁻¹ _ (hz.exi_104 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end finite_scale_index.is_adjoint_weight_basis.IntegralMatrixPolynomials
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness valuative_differential_condition bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation Int)
open analytic_on_complex_ball (smooth_continuity_condition_2 local_parameter wit_100)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open Z.PolynomialDifferentials_2 (lift_satisfies_family_condition product_automorphism_of_real_1 real_pair_transform_of_mul_vec)
theorem differential_integrality_reduction (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) (red : valuation_reduction_principle) (witt_linear_map : F.multivariate_polynomial_data_condition) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (sl : analytic_on_complex_ball.analytic_matrix_condition) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type)
    (fg : differential_integrality_1) (exists_adic_lift_of_saturated : paired_core_condition_1) (D H : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : valuative_differential_condition D) (s' : valuative_differential_condition H) (b : bounded_presentation_embedding H D φ N X) :
    ∃ j : complex_coordinate_condition H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.OrthogonalTripotentDecomposition M w f → ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ M', ∀ γ' ∈ H.norm_kronecker_eq_mul M',
      pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → ∀ y ∈ H.X, j (arithmeticAction_1 γ' y) ^ w * f (exists_positive_trace_ratio φ *ᵥ arithmeticAction_1 γ' y) =
        H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (exists_positive_trace_ratio φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.norm_kronecker_eq_mul M', ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ') →
      D.OrthogonalTripotentDecomposition M w f → H.OrthogonalTripotentDecomposition M' (D.n / H.n * w) fun y => j y ^ w * f (aeval_eq_zero_iff_of_prime_relation φ y)) ∧ ∀ M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ M' k f,
        TaggedMatrixPreservation D M w z Δ → 0 < M' → H.OrthogonalTripotentDecomposition M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (aeval_eq_zero_iff_of_prime_relation φ y) := by
  obtain ⟨h, e0, -⟩ := centralizer_vanishing_criterion s' s b
  obtain ⟨u, u1, ⟨-, SeparatingPolynomialData, eventually_one_le_weighted_norm_sq, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := exists_quartic_duplication_matrix s' s b cn k split_frame_polynomial_bound
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.norm_kronecker_eq_mul M' → γ ∈ D.norm_kronecker_eq_mul M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.OrthogonalTripotentDecomposition M w f → ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ M', ∀ γ' ∈ H.norm_kronecker_eq_mul M', pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → ∀ y ∈ H.X,
      u (arithmeticAction_1 γ' y) ^ w * f (exists_positive_trace_ratio φ *ᵥ arithmeticAction_1 γ' y) = H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ (e * w) * (u y ^ w * f (exists_positive_trace_ratio φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (triple_sub_one_mul_eq_zero y m).2.1 γ (lm d g) γ' (((canonical_heights H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (exists_positive_trace_ratio φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have exists_valuation_comparison_family : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.norm_kronecker_eq_mul M', ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ') → D.OrthogonalTripotentDecomposition M w f →
      H.OrthogonalTripotentDecomposition M' (e * w) fun y => u y ^ w * f (aeval_eq_zero_iff_of_prime_relation φ y) := fun M M' w f d l a => ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition H).mul_mem (pow_mem u1 w)
        (h.affine_pullback_mem k a.1)) fun y _ => by simp [aeval_eq_zero_iff_of_prime_relation, exists_positive_trace_ratio], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (triple_sub_one_mul_eq_zero y m).1, law, exists_valuation_comparison_family, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, FreeGradedGenerators, lie_word_functional_list, wei_121, -⟩ := E.pos
  obtain ⟨c, exists_adic_lift_of_saturated⟩ := exists_adic_lift_of_saturated D.n
  obtain ⟨q, q0, -, exists_adic_lift_of_saturated⟩ := exists_adic_lift_of_saturated D H φ (N + X + (scaled_mul_mem_filtration H.L ℤ).det.natAbs) le_rfl s s' ⟨Int_101.matrix_condition_mono b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (AnalyticMatrixFamilies.field_tower_polynomial_criterion (mul_pos FreeGradedGenerators q0) (lie_word_functional_list.mul_right q)) (mul_pos e0 wei_121) (fun i => PolynomialRelations_8.filtered_section_one_iff.2 (exists_valuation_comparison_family M _ w _ lie_word_functional_list
    (fun γ' g => (exists_adic_lift_of_saturated M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.exists_valuation_comparison_family i))) fun k f F => ?_).2 _ _ k f
      (AnalyticMatrixFamilies.field_tower_polynomial_criterion (mul_pos three_pos M0) (dvd_mul_right _ _)) (PolynomialRelations_8.filtered_section_one_iff.2 (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := exists_bounded_stabilizer_lift s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := chart_fiber_eq s' s b
  obtain ⟨𝒞, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := analytic_on_complex_ball.Y.exists_finite_compact_cover red witt_linear_map cn h_loc_2298 bp D (M * K) _ _ (mul_pos FreeGradedGenerators K0) n
  rw [ws] at f2 map_ring_bifiltration_exp_mul_exp
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, exists_positive_trace_ratio φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (exists_positive_trace_ratio φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, com_109, extend_with_witnesses, ε, ε0, G2⟩ := map_ring_bifiltration_exp_mul_exp a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((exists_positive_trace_ratio φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (exists_positive_trace_ratio φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.exists_finite_valuation_cover_2.1
    have c2 : (exists_positive_trace_ratio φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, eta_pos, O, -, finite_witnesses_for_derivation_defect_drop, -, analytic_subfield_condition⟩ := matrix_lattice_of_coprime_level H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := analytic_subfield_condition _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((hypersurface_analytic_matrix_condition H).1 _ exists_bounded_polynomial_coefficients).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) finite_witnesses_for_derivation_defect_drop))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := entry_le_of_scaled_matrix (E.int _ k₀ _ (mul_pos FreeGradedGenerators K0) (polynomial_differential_condition_15.K.orthogonal_decomposition_pow extend_with_witnesses w))
    refine ⟨|T| * ((|SeparatingPolynomialData| * (1 + |R|) ^ eventually_one_le_weighted_norm_sq) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, deformed_anticommutator, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have exists_transformed_matrix_data := (trace_ratio_eq s' s b m).1 (p1 ▸ tr :)
    have evr_100 := G2 _ x1 _ _ i0 tr
    have blm_100 := congrArg norm ((div_eq_iff (triple_sub_one_mul_eq_zero x deformed_anticommutator).1).2 ((triple_sub_one_mul_eq_zero x deformed_anticommutator).2.2 a a' _ _ y p1 (p2 i0) exists_transformed_matrix_data))
    have def_100 : ‖(u x)⁻¹‖ ≤ |SeparatingPolynomialData| * (1 + |R|) ^ eventually_one_le_weighted_norm_sq := (mem_subfield_of_algebraic_sequence x deformed_anticommutator).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have par_102 := hC _ tr.1
    rw [← t2 x deformed_anticommutator (finite_witnesses_for_derivation_defect_drop ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 eta_pos).trans_le (p2 i0 j)) exists_transformed_matrix_data, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← blm_100, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have complex_block_matrix := norm_nonneg (D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) (exists_positive_trace_ratio φ *ᵥ x))
    generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous _ _‖ = J at evr_100 complex_block_matrix ⊢
    have auxiliary_height_bound : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (exists_positive_trace_ratio φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ com_109.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) com_109.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) evr_100 w).trans ((norm_pow _ _).ge.trans (par_102.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [SiegelGeometry.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left auxiliary_height_bound (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) def_100 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((canonical_heights H 3).1 _).1 g').1
  have := (hC a ha _ (analytic_on_complex_ball.Y.arithmetic_action_mem_of_mem i m) (((triple_sub_one_mul_eq_zero y m).2.1 γ (lm (lie_word_functional_list.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ (e * w) • u y ^ w • z (exists_positive_trace_ratio φ *ᵥ y) from funext fun j =>
    law M w _ lie_word_functional_list (E.exists_valuation_comparison_family j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn i m).1)) k)
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
