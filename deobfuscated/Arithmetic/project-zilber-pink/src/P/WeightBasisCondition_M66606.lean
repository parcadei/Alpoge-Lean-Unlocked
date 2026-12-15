import P.ExistsSpanningFamiliesOfPowerBound_M34913
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M27617
import P.MatrixCongruenceDegreeBound_M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.IntegralMatrixPolynomials
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2)
variable {D D' : IsHypersurfacePresentation} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : transform_compatible D.n ℝ}
theorem weight_basis_condition : bounded_level_intertwining_lift := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, bracket_quadratic_form_le, hq⟩ := projection_denominator_iff.1 b.1
  choose P component_mul_projection_apply using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : IsHypersurfacePresentation, (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun D z => killing_det_ne_zero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, exists_valuation_witnesses⟩ : ∃ d, d = (scaled_mul_mem_filtration D.L ℤ).det * (scaled_mul_mem_filtration D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq exists_valuation_witnesses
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
    obtain ⟨_, c⟩ := matrix_congruence_degree_bound s' (s := fib_100.pairing_condition_of_abs_det_le (of Z)) fun ω w => (fib_100.analytic_growth_of_local_bounds (Nat.pos_of_ne_zero M0)).1 (by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.exi_104 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩
end finite_scale_index.is_adjoint_weight_basis.IntegralMatrixPolynomials
