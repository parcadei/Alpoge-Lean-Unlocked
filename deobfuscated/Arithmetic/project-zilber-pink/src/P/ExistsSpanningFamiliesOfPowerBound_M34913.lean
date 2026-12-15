import P.PairedCoreCondition_M99833
import P.ZeroFreePolydiscIffRingBifiltration_M62294
import P.CoordinateMapMulVec_M02392
import P.MapRingBifiltrationExpMulExp_M82651
import P.ExistsUniformAdjointResidualBound_M70619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.IntegralMatrixPolynomials
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2)

theorem translated_fraction_normalization {n : ℕ} {A : transform_compatible n ℝ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  have k := map_isIntegral_int (algebraMap ℝ ℂ).mapMatrix h
  rw [← isIntegral_algebraMap_iff (B := ℂ), show algebraMap ℝ ℂ A.trace = ((algebraMap ℝ ℂ).mapMatrix A).trace from by simp [trace],
    trace_eq_sum_roots_charpoly]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun μ m => ?_
  obtain ⟨P, a, b⟩ := k
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval ((algebraMap ℝ ℂ).mapMatrix A) P = 0 from b] at this
  exact ⟨P, a, by_contra fun z => spectrum.mem_iff.1 this (by
    rw [sub_zero]; exact (Ne.isUnit ((Polynomial.eval_map _ μ).trans_ne z)).map _)⟩
theorem is_integral_idempotent_mul {R : Type} [Ring R] {e A : R} (i : e * e = e) (c : Commute e A) (h : IsIntegral ℤ A) : IsIntegral ℤ (e * A) := by
  obtain ⟨P, a, b⟩ := h
  have k : ∀ P : Polynomial ℤ, e * Polynomial.aeval (e * A) P = e * Polynomial.aeval A P := fun P => by
    simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, mul_smul_comm, c.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
  refine ⟨Polynomial.X * P, Polynomial.monic_X.mul a, (map_mul (Polynomial.aeval (e * A)) _ _).trans ?_⟩
  rw [Polynomial.aeval_X, congrArg (· * _) c.eq, mul_assoc, k, show Polynomial.aeval A P = 0 from b, mul_zero, mul_zero]
def LabelledRowArray {l m : Type} (A : Matrix l m ℝ) : Prop := ∀ i j, A i j ∈ integralClosure ℤ ℝ
theorem LabelledRowArray.mul {l m o : Type} [Fintype m] {A : Matrix l m ℝ} {B : Matrix m o ℝ} (h : LabelledRowArray A) (k : LabelledRowArray B) : LabelledRowArray (A * B) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem labelled_rows_of_integral_transform {l m : Type} (A : Matrix l m ℤ) : LabelledRowArray (A.map (Int.cast : ℤ → ℝ)) := fun _ _ => intCast_mem _ _
variable {D D' : IsHypersurfacePresentation} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : transform_compatible D.n ℝ}
theorem labelled_rows_of_lie_transform (a : lie_coordinate_transform D e) : LabelledRowArray (scaled_mul_mem_filtration D.L ℝ * e) := fun i j => by
  have z : ∀ i, ad D.L ℝ (Pi.single i 1) = (D.L.c i).map (Int.castRingHom ℝ) := fun i => by simp [ad, Pi.single_apply]
  rw [show (scaled_mul_mem_filtration D.L ℝ * e) i j = Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ e *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply],
    dot_killing_mul_vec_eq_trace_2, a.1.ad, ← mul_assoc, a.1, mul_assoc]
  refine translated_fraction_normalization (is_integral_idempotent_mul a.2.1 (Commute.mul_right (a.1 _).symm (a.1 _).symm) ?_)
  rw [z, z, ← Matrix.map_mul]
  exact map_isIntegral_int (Int.castRingHom ℝ).mapMatrix (Matrix.isIntegral _)
theorem exists_spanning_families_of_power_bound (D : IsHypersurfacePresentation) : (scaled_mul_mem_filtration D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * scaled_mul_mem_filtration D.L ℝ = ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) • 1 := by
  have := congrArg (Int.castRingHom ℝ).mapMatrix (adjugate_mul (scaled_mul_mem_filtration D.L ℤ))
  rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at this
  exact this
theorem scaled_form_intertwine {π s} (a : lie_coordinate_transform D e) (S : Sc D' D π e s) : scaled_mul_mem_filtration D'.L ℝ * s = πᵀ * scaled_mul_mem_filtration D.L ℝ := by
  have k : scaled_mul_mem_filtration D'.L ℝ * (s * π) = πᵀ * scaled_mul_mem_filtration D.L ℝ * π := exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec v (_ * scaled_mul_mem_filtration D.L ℝ), ← mulVec_mulVec _ πᵀ, dotProduct_mulVec u πᵀ, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, S.ad, S.ad,
      S.pm.1.ad, ← Matrix.mul_assoc _ _ s, trace_mul_comm _ s]
    simp only [← Matrix.mul_assoc]
    rw [← S.pm.1 u, Matrix.mul_assoc _ s π, Matrix.mul_assoc _ s π, mul_assoc _ (s * π) (s * π), S.pm.2.1]
  rw [← S.matrix_transform_bound_mono_1, ← S.zero_free_polydisc_iff_ring_bifiltration, ← Matrix.mul_assoc s, ← Matrix.mul_assoc, k, Matrix.mul_assoc, S.zero_free_polydisc_iff_ring_bifiltration, Matrix.mul_assoc, ← a.1.scaled_mul_mem_filtration, ← Matrix.mul_assoc,
    ← transpose_mul, S.f670928]
theorem den (s : valuative_differential_condition D) (s' : valuative_differential_condition D') (b : bounded_presentation_embedding D' D p N X) {q : ℕ} {P : Matrix _ _ ℤ} (component_mul_projection_apply : P.map (Int.cast : ℤ → ℝ) = (q : ℝ) • exists_positive_trace_ratio p) {T : transform_compatible D.n ℚ} {Z : transform_compatible D'.n ℤ}
    (h : T * p = p * fib_100.pairing_condition_of_abs_det_le Z) (c : ∀ ω ∈ matrix_sequence_congruence D, ω * T = T * ω) : ∃ B, fib_100.pairing_condition_of_abs_det_le B = ((scaled_mul_mem_filtration D.L ℤ).det * (scaled_mul_mem_filtration D'.L ℤ).det * q ^ 2 : ℤ) • T := by
  obtain ⟨r, e, σ, a, e1, -, S, -⟩ := lifted_constraint_subspace s' s b
  have h' : exists_positive_trace_ratio T * exists_positive_trace_ratio p = exists_positive_trace_ratio p * Z.map (Int.cast : ℤ → ℝ) := by
    rw [← matrix_transform_mul_1, h, matrix_transform_mul_1]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have k : (((scaled_mul_mem_filtration D.L ℤ).det : ℝ) * (scaled_mul_mem_filtration D'.L ℤ).det * q ^ 2) • exists_positive_trace_ratio T = ∑ i, (scaled_mul_mem_filtration D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (scaled_mul_mem_filtration D.L ℝ * e i) *
      P.map (Int.cast : ℤ → ℝ) * Z.map (Int.cast : ℤ → ℝ) * (scaled_mul_mem_filtration D'.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (P.map (Int.cast : ℤ → ℝ))ᵀ * (scaled_mul_mem_filtration D.L ℝ * e i) := by
    rw [← mul_one (exists_positive_trace_ratio T), ← e1, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (map _ _) (scaled_mul_mem_filtration D.L ℝ), exists_spanning_families_of_power_bound, component_mul_projection_apply, transpose_smul, Matrix.mul_assoc _ _ (scaled_mul_mem_filtration D.L ℝ * e i), Matrix.smul_mul _ (exists_positive_trace_ratio p)ᵀ, ← (a i).1.scaled_mul_mem_filtration,
      ← Matrix.mul_assoc (exists_positive_trace_ratio p)ᵀ, ← transpose_mul, ← scaled_form_intertwine (a i) (S i)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, one_mul]
    rw [← Matrix.mul_assoc _ (scaled_mul_mem_filtration D'.L ℝ), exists_spanning_families_of_power_bound, ← Matrix.mul_assoc (exists_positive_trace_ratio p), ← h', Matrix.mul_assoc, ← Matrix.mul_assoc (e i), commutes_of_sequence_commutes c (a i).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_assoc (exists_positive_trace_ratio T), ← Matrix.mul_assoc (e i), (S i).zero_free_polydisc_iff_ring_bifiltration]
    exact congrArg (· • _) (by ring)
  choose B hB using fun i j => IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℝ)
    (x := (((scaled_mul_mem_filtration D.L ℤ).det * (scaled_mul_mem_filtration D'.L ℤ).det * q ^ 2 : ℤ) • T) i j)).1 (by
      have := sum_mem (t := Finset.univ) fun l _ => ((((((labelled_rows_of_integral_transform (scaled_mul_mem_filtration D.L ℤ).adjugate).mul (labelled_rows_of_lie_transform (a l))).mul (labelled_rows_of_integral_transform P)).mul (labelled_rows_of_integral_transform Z)).mul
        (labelled_rows_of_integral_transform (scaled_mul_mem_filtration D'.L ℤ).adjugate)).mul (labelled_rows_of_integral_transform Pᵀ)).mul (labelled_rows_of_lie_transform (a l)) i j
      rw [← Matrix.sum_apply, transpose_map, ← k] at this
      convert (mem_integralClosure_iff ..).1 this using 1
      simp [exists_positive_trace_ratio, -zsmul_eq_mul]; simp))
  exact ⟨of B, Matrix.ext hB⟩
open fib_100.ResidueMatrixSubmodule in
theorem commute_of_commute_ad {γ : matrix_transformation_group D.n} (d : 3 ∣ M) (h : γ ∈ D.norm_kronecker_eq_mul M) : ∀ ω ∈ matrix_sequence_congruence D, ω * pairing_condition_of_abs_det_le γ = pairing_condition_of_abs_det_le γ * ω := fun ω w => by
  obtain ⟨a, b⟩ := ((canonical_heights D M).1 γ).1 h
  obtain ⟨t, z, -, t0, specialize_integer_variables, -⟩ := fib_100.exists_common_positive_denominator ω ω
  have minpoly_eq_of_monic_irreducible : ∀ A B : transform_compatible D.n ℤ, fib_100.pairing_condition_of_abs_det_le (A * B) = fib_100.pairing_condition_of_abs_det_le A * fib_100.pairing_condition_of_abs_det_le B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have k : ∀ z, FiniteReductionBounds (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := conjugate_period_lattice_criterion fib_100.map_ring_bifiltration_exp_mul_exp (fiber_matrix_pos_def D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => fib_100.conjugate_period_lattice_refl) (fun _ _ => γ.mul_inv ▸ fib_100.conjugate_period_lattice_refl) (fib_100.conjugate_period_lattice_of_dvd_1 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨transpose_mul_eq_mul (projector_commutes_ad c) _, _, fun x => ?_, k z⟩) z (fun x =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ((minpoly_eq_of_monic_irreducible ..).trans (Eq.trans ?_ (minpoly_eq_of_monic_irreducible ..).symm))) _ (k z)
  · refine (fib_100.analytic_growth_of_local_bounds t0).1 ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, ← specialize_integer_variables]
    refine (minpoly_eq_of_monic_irreducible z γ.1).symm.trans (Eq.trans (congrArg _ ?_) (minpoly_eq_of_monic_irreducible γ.1 z))
    conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.SurjectiveParabolicLieEndomorphism.exi_104 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
  · rw [specialize_integer_variables, show fib_100.pairing_condition_of_abs_det_le (ad D.L ℤ x) = _ from fib_100.map_ad_integral_lie_bracket D.L (Int.castRingHom ℚ) x, smul_mul_assoc, mul_smul_comm, w]

theorem exists_adic_lift_of_saturated : paired_core_condition_1 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.exi_104 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩

end finite_scale_index.is_adjoint_weight_basis.IntegralMatrixPolynomials
