import P.FinrankAdjoinLeCardOfGaloisLabels_M12319
import P.LinearMapMemOfSpan_M74927
import P.AlgebraicRelationOfCofiniteSpecializat_M15755
import P.MapAevalEqZeroOfKerLe_M85267
import P.ExistsBoundedIntegerKernelGenerators_M39599

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.MatrixPolynomialSpectrum
open Matrix Polynomial finite_scale_index.L finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open finitary_prime_condition (EquivariantProjection)
open finitary_prime_condition.Adj_101 (aeval_preserves_congruence valuation_bound_of_canonical_data sub_mem_of_equal_images torsion_valuation_of_unit_order rat_cast_mem_iff linear_map_mem_of_span coordinate_estimate_bound matrix_ext_of_spanning_vectors)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}

abbrev commuting_span_involution_bound {n : ℕ} (a : complex_coordinate_condition n ℚ) : complex_coordinate_condition n ℂ := Rat.castHom ℂ ∘ a
theorem exists_bounded_ad_polynomial (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : complex_coordinate_condition D.n ℤ) (B : ℕ), fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → |a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ a| ≤ B →
    ∃ (P : ℚ[X]) (N : ℕ), N ≤ (B + 2) ^ c ∧ D.Hom D (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) P) ∧ polynomial_ideal_point_set_condition N (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) P) ∧
      aeval (0 : ℂ) P = 1 ∧ Set.InjOn (aeval · P) (GermExpressionBound ((ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.cast : ℚ → ℂ))) := by
  obtain ⟨c, E⟩ := exists_separating_polynomial_data a2 (1 + D.n + D.n)
  obtain ⟨c', b⟩ := fib_100.bounded_integral_flat_relation.exists_simple_lie_algebra_realization ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H k => ?_⟩
  have bracket_quadratic_form_le : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = pairing_condition_of_abs_det_le (ad D.L ℤ a) := (analytic_matrix_data.ProjectiveCoordinates.map_matrix_ad (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    bracket_quadratic_form_le ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := AlgebraicFunctions.map_aeval_eq_zero_of_ker_le (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(mul_vec_eq_zero_of_det_ne_zero μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (mul_vec_eq_zero_of_det_ne_zero μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (norm_eigenvalue_le (t := B) (fiber_matrix_pos_def (mem_homogeneous_system_1 hx)) (is_term_fintype_sum hx H) (by
    rw [← dot_killing_mul_vec_eq_trace_2, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ a : ℤ) by
      simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_rat_cast_2, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, triple_sub_one_mul_eq_zero, -, u4, -, h_loc_20248⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_loc_20248
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (is_term_eval_section P q z₀) = 1 := by rw [(aeval_rational_section P q z₀ 0).1, u.zero (.inl rfl), ← (aeval_rational_section P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨ist_101, ite_101, -⟩ := symplectic_similitude_product_transport hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (aeval_rational_section P q z₀ 0).2] at this
    rw [(aeval_rational_section P q z₀ _).1, (aeval_rational_section P q z₀ _).1, (aeval_rational_section P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (pairing_condition_of_abs_det_le M) (is_term_eval_section P q z₀) := fun M => by
    rw [aeval_section_eq_inv_smul, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), ist_101.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_loc_20248) 2, (isUnit_det_of_right_inverse ite_101).ne_zero, _, _, bracket_quadratic_form_le ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv ite_101, bracket_quadratic_form_le, pairing_condition_of_abs_det_le, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(aeval_rational_section P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le triple_sub_one_mul_eq_zero.1), Finset.sum_range]
  exact fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (fun i => triple_sub_one_mul_eq_zero.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)

theorem exists_bounded_ad_complexity_open (integral_field_realization_norm_of_coords : intermediate_field_condition_46) (D : IsHypersurfacePresentation) : ∃ κ, ∀ a, ∃ Q : MvPolynomial (Fin D.n) ℚ, Q.totalDegree ≤ κ ∧ MvPolynomial.eval a Q ≠ 0 ∧
    ∀ t, MvPolynomial.eval t Q ≠ 0 → matrix_complexity (ad D.L ℂ (commuting_span_involution_bound a)) ≤ matrix_complexity (ad D.L ℂ (commuting_span_involution_bound t)) := by
  choose 𝒬 h using integral_field_realization_norm_of_coords D.n
  choose s s1 s2 using fun m => exists_finite_vanishing_test (𝒬 m)
  obtain ⟨φ, e⟩ : ∃ φ : MvPolynomial (Fin D.n × Fin D.n) ℤ → MvPolynomial (Fin D.n) ℚ, ∀ a Q, MvPolynomial.eval a (φ Q) = 0 ↔
      MvPolynomial.aeval (fun i => ad D.L ℂ (commuting_span_involution_bound a) i.1 i.2) Q = 0 := ⟨MvPolynomial.aeval fun i => ad D.L _ MvPolynomial.X i.1 i.2, fun a Q => by
    rw [← Rat.cast_eq_zero (α := ℂ), show commuting_span_involution_bound a = (Rat.castHom ℂ).comp (MvPolynomial.eval a) ∘ MvPolynomial.X from
      funext fun i => by simp, ← valuation_bound_of_canonical_data]
    exact Eq.congr_left (MvPolynomial.comp_aeval_apply _ ((Rat.castHom ℂ).comp (MvPolynomial.eval a)).toIntAlgHom Q)⟩
  refine ⟨(Finset.range D.n).sup fun m => (s m).sup fun Q => (φ Q).totalDegree, fun a => ?_⟩
  rcases k : matrix_complexity (ad D.L ℂ (commuting_span_involution_bound a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h m ℂ _).2 (s2 m _ p))).not_gt m.lt_succ_self
    rw [Classical.not_imp] at p
    exact ⟨φ Q, (Finset.le_sup (f := fun Q => (φ Q).totalDegree) p.1).trans (Finset.le_sup (f := fun m => (s m).sup fun Q =>
      (φ Q).totalDegree) (Finset.mem_range.2 (k.ge.trans (spectrum_ncard_le _)))), mt (e a Q).1 p.2,
      fun t n => not_le.1 fun l => n ((e t Q).2 ((h m ℂ _).1 l Q (s1 m p.1)))⟩

def PairedRepresentationBounds (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) (B : ℕ) : Prop := ∃ t, ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, fib_100.ComplexVectorPairData D U t x ∧ |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ B ∧
  (∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → b ∈ U) ∧ ∀ a ∈ U, matrix_complexity (ad D.L ℂ (commuting_span_involution_bound a)) ≤ matrix_complexity (ad D.L ℂ (commuting_span_involution_bound (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))
theorem adjoin_generator_comparison (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ) (o : D.lie_subspace_compatible U y) {B : ℕ}
    (h : PairedRepresentationBounds D (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) B) : PairedRepresentationBounds D U y B := by
  obtain ⟨t, x, m, p, b, k, l⟩ := h
  rw [← (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).2.1] at m
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨t, rfl⟩ : ∃ s, exists_congruent_lift_of_small_coordinates ℤ γ *ᵥ s = t := ⟨exists_congruent_lift_of_small_coordinates ℤ γ⁻¹ *ᵥ t, by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]⟩
  have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_congruent_lift_of_small_coordinates ℤ γ *ᵥ t) = exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t := aeval_preserves_congruence (Int.castRingHom ℚ) _ _
  have i {R : Type} [CommRing R] {a b : complex_coordinate_condition D.n R} (h : exists_congruent_lift_of_small_coordinates R γ *ᵥ a = exists_congruent_lift_of_small_coordinates R γ *ᵥ b) : a = b := by
    rw [← one_mulVec a, ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, h, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).2, one_mulVec]
  have u {a} (h : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a ∈ U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) : a ∈ U := h.elim fun b q => i (R := ℚ) q.2 ▸ q.1
  have v (a) : matrix_complexity (ad D.L ℂ (commuting_span_involution_bound (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a))) = matrix_complexity (ad D.L ℂ (commuting_span_involution_bound a)) := by
    rw [show commuting_span_involution_bound (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a) = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ commuting_span_involution_bound a from (aeval_preserves_congruence _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _)),
      SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (mul_ad_eq_ad_mul g) (lift_mul_inv_and_inv_mul γ).1]
    exact congrArg Set.ncard (spectrum.units_conjugate (u := ⟨_, _, (lift_mul_inv_and_inv_mul γ).1, (lift_mul_inv_and_inv_mul γ).2⟩))
  rw [fib_100.ComplexVectorPairData, e] at p
  rw [e] at k l
  refine ⟨t, x, m, ⟨u p.1, fun a q z => i ?_⟩, ?_, fun b z => u (k _ (by rw [← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul g), z, mulVec_zero])),
    fun a q => by simpa only [v] using l (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a) ⟨a, q, rfl⟩⟩
  · have := p.2 (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a) ⟨a, q, rfl⟩ (by rw [← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul g), z, mulVec_zero])
    rw [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul g), mulVec_zero, ← this, ← lifted_matrix_mul_vec]
    exact congrArg _ (congrFun (local_approximation_bound.action_matrix_mul_vec γ) _).symm
  · rwa [← transpose_mul_form_mul_eq_1 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem separating_levels_of_arithmetic_bounds (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (exists_factorial_unit_bound : finite_matrix_compatibility) (integral_field_realization_norm_of_coords : intermediate_field_condition_46) (D : IsHypersurfacePresentation) :
    ∃ c : ℕ, ∀ y U (B : ℕ), D.lie_subspace_compatible U y → D.subalgebra_compatibility U B → InvolutionPreservingRepresentation D U → PairedRepresentationBounds D U y ((B + 2) ^ c) := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose K separating_coordinates_smul using fun P => fib_100.InvariantSubmodule.exists_quadratic_lattice_bound (D := D) separating_coordinates_smul P c0
  obtain ⟨c1, exists_factorial_unit_bound⟩ := exists_factorial_unit_bound D
  obtain ⟨κ, integral_field_realization_norm_of_coords⟩ := exists_bounded_ad_complexity_open integral_field_realization_norm_of_coords D
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (scaled_mul_mem_filtration D.L ℤ p.1 p.2).natAbs
  obtain ⟨e, he⟩ := fib_100.bounded_integral_flat_relation.exists_simple_lie_algebra_realization (C D.n * ((C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y U B o de homogeneous_relation_matrix => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ
  refine adjoin_generator_comparison lv lie_compatible_arithmetic_action g o ?_
  replace o := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1
  replace de := local_approximation_bound.matrix_condition_map g de
  replace homogeneous_relation_matrix : InvolutionPreservingRepresentation D (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := homogeneous_relation_matrix.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (inv_height_bound_iff_mul_mem γ).mulVecLin = U at o de homogeneous_relation_matrix
  generalize arithmeticAction_1 γ y = y at o hr
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := gen count_le_succ_height_mul_pi o (homogeneous_relation_matrix.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (homogeneous_relation_matrix.elim fun a h b k => h.2 b (mem_matrix_centralizer_iff.1 k a h.1))] at lift_compatibility_of_intertwining
  obtain ⟨_, ⟨a, m, rfl⟩, h_arg_13368⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => matrix_complexity (ad D.L ℂ (commuting_span_involution_bound a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact spectrum_ncard_le _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := integral_field_realization_norm_of_coords a
  obtain ⟨t, x, m, p, n, b⟩ := exists_factorial_unit_bound U y _ _ _ o (fib_100.bounded_integral_flat_relation.mono (separating_coordinates_smul P U y B hr o de).1 (Nat.mul_le_mul_right _ (Finset.le_sup hP)))
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 bracket_quadratic_form_le)) (exists_rescaled_parameter_bounds g2 ⟨a, m, definable_formula_exists_arrays⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((PP.sup K * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares b fun i => fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), lift_compatibility_of_intertwining _ p.1 n.1, fun a' m' => (h_arg_13368 ⟨a', m', rfl⟩).trans (eva_104 _ n.2)⟩

theorem exi_111 {n : ℕ} {L : IntegralLieBracket n} {𝔱 : RootCorootAxioms n} (R : EquivariantProjection L (exists_uniform_bound_of_small_sq_integral 𝔱)) : n ≤ R.m + Module.finrank ℚ 𝔱 := by
  have b := Module.finBasis ℚ 𝔱
  simpa using finrank_le_of_span_eq_top (R := ℂ) (v := Sum.elim R.z fun k => commuting_span_involution_bound (b k).1) (top_unique fun y _ => coordinate_estimate_bound R (linear_map_mem_of_span fun a m => by
    rw [show Rat.castHom ℂ ∘ a = ∑ k, (b.repr ⟨a, m⟩ k : ℂ) • commuting_span_involution_bound (b k).1 from funext fun i => by
      simpa [-Module.Basis.sum_repr] using congrArg (fun z : 𝔱 => (z.1 i : ℂ)) (b.sum_repr ⟨a, m⟩).symm]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)) fun j => .inr (Submodule.subset_span ⟨.inl j, rfl⟩))

theorem compatibility_of_iteration (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (exists_factorial_unit_bound : finite_matrix_compatibility) (integral_field_realization_norm_of_coords : intermediate_field_condition_46) (weierstrass_invariants_and_torsion_mem : integral_polynomial_hypothesis.nonempty_equivariant_projection_of_commuting) : matrix_submodule_stability := by
  intro D
  obtain ⟨c, h⟩ := separating_levels_of_arithmetic_bounds lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action re separating_coordinates_smul exists_factorial_unit_bound integral_field_realization_norm_of_coords D
  obtain ⟨c', el⟩ := exists_bounded_ad_polynomial a2 D
  refine ⟨(c + 2) * c', fun y U B am de homogeneous_relation_matrix => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (lie_compatible_of_small_range am) de homogeneous_relation_matrix
  obtain ⟨P, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := el x m.1 t _ (fib_100.InvariantSubmodule.exists_bounded_annihilating_polynomials p) b
  rw [fib_100.ComplexVectorPairData] at p
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = t at *
  obtain ⟨𝔱, e, h_arg_1877⟩ : ∃ 𝔱 : RootCorootAxioms D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (commuting_span_involution_bound a) := valuation_bound_of_canonical_data (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (h_arg_1877 t).2 (ad_mul_vec_self_1 t)
  have hd (a) (q : a ∈ 𝔱) : fib_100.centralizes_rational_vector D x a := p.2 a (k a ((h_arg_1877 a).1 q)) (by rw [ad_mul_vec_eq_neg_swap, (h_arg_1877 a).1 q, neg_zero])
  have affine_combination_mem_target (s) : s ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ↔ ad D.L ℂ (commuting_span_involution_bound t) *ᵥ s = 0 := ⟨fun q => linear_map_mem_of_span (V := LinearMap.ker (ad D.L ℂ (commuting_span_involution_bound t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (commuting_span_involution_bound t) *ᵥ commuting_span_involution_bound a = 0 by rw [← valuation_bound_of_canonical_data, ← aeval_preserves_congruence, (h_arg_1877 a).1 q, torsion_valuation_of_unit_order]) q, fun q => mem_cell_iff_scaled_bounds.2 fun φ => (h_arg_1877 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := map_coefficients_of_algebra_compatibility (B := ad D.L ℂ (commuting_span_involution_bound a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (commuting_span_involution_bound t) * ad D.L ℂ (commuting_span_involution_bound a) = ad D.L ℂ (commuting_span_involution_bound a) * ad D.L ℂ (commuting_span_involution_bound t) :=
    sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, (affine_combination_mem_target _).1 (rat_cast_mem_iff.2 q), ad_zero_2])
  have on (a) (q : a ∈ 𝔱) := tendsto_of_flat_valuation_transfer (cm a q) fun s => by
    rw [← ad_smul_of_comm_ring, ← ad_add_3, show commuting_span_involution_bound t + (s : ℂ) • commuting_span_involution_bound a = commuting_span_involution_bound (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((h_arg_1877 a).1 q))))
  have norm_bound_operator_action (a) (q : a ∈ 𝔱) : ∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ad D.L ℂ (commuting_span_involution_bound a) *ᵥ s = 0 := dg a q _ (fun s w => (affine_combination_mem_target _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (affine_combination_mem_target s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : commuting_span_involution_bound a = 0
    · rw [a0, ad_zero_2, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((affine_combination_mem_target v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((affine_combination_mem_target _).1 (rat_cast_mem_iff.2 q)).trans (zero_smul ℂ _).symm, (ad_mul_vec_self_1 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := weierstrass_invariants_and_torsion_mem _ D.L ℂ (exists_uniform_bound_of_small_sq_integral 𝔱) ⟨_, D.mem⟩ (fun s w => linear_map_mem_of_span (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ commuting_span_involution_bound a = 0 by rw [ad_mul_vec_eq_neg_swap, norm_bound_operator_action a q s w, neg_zero]) fun s w => (affine_combination_mem_target s).2 (dg t tt ((exists_uniform_bound_of_small_sq_integral 𝔱).comap (ad D.L ℂ (commuting_span_involution_bound t)).mulVecLin)
      (fun u r => show ad D.L ℂ (commuting_span_involution_bound t) *ᵥ ad D.L ℂ (commuting_span_involution_bound t) *ᵥ u ∈ exists_uniform_bound_of_small_sq_integral 𝔱 by rw [(affine_combination_mem_target (ad D.L ℂ (commuting_span_involution_bound t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (affine_combination_mem_target (ad D.L ℂ (commuting_span_involution_bound t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (rat_cast_mem_iff.2 tt)))
  have specialize_integer_variables (a) (q : a ∈ 𝔱) (j) := ((R.isolate_weight_component _ (rat_cast_mem_iff.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (commuting_span_involution_bound t))) P := by
    have z (j) : R.α j (commuting_span_involution_bound t) ≠ 0 := fun z => (R.proj_comp_smul_add j).1 ((R.proj_comp_smul_add j).2.1.symm.trans ((R.proj_comp_smul_add j).2.2.2 _ ((affine_combination_mem_target _).2 (by
      rw [specialize_integer_variables t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (commuting_span_involution_bound t)) ∈ GermExpressionBound ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.proj_comp_smul_add j).1, .inl (A t ▸ specialize_integer_variables t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := mixed_sum_le_cube (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (linear_map_mem_of_span (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.proj_comp_smul_add i).1, specialize_integer_variables t tt i, specialize_integer_variables a w i⟩ ⟨_, (R.proj_comp_smul_add j).1, specialize_integer_variables t tt j, specialize_integer_variables a w j⟩ q)))]
  have d0 (s) (w : s ∈ exists_uniform_bound_of_small_sq_integral 𝔱) := fib_100.ProjectivePolynomials.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((affine_combination_mem_target s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := fib_100.ProjectivePolynomials.ev (A := ad D.L ℚ t) (A t ▸ specialize_integer_variables t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have definable_coordinate_bounds {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := fib_100.ProjectivePolynomials.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ map_aeval_eq_zero_of_ker_le D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have h_mem_1071 : 𝔱 ≤ U := fun a q => k a ((h_arg_1877 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ analytic_matrix_data.ProjectiveCoordinates.local_bound_matrix_image.1, e ▸ analytic_matrix_data.ProjectiveCoordinates.local_bound_matrix_image.2 x (hd t tt)⟩, le_antisymm (fun a q => (h_arg_1877 a).2 (mem_matrix_centralizer_iff.1 q t tt))
    fun a q => mem_matrix_centralizer_iff.2 fun s w => sub_mem_of_equal_images (Rat.castHom ℂ) (by rw [aeval_preserves_congruence, valuation_bound_of_canonical_data, norm_bound_operator_action s w _ (rat_cast_mem_iff.2 q), torsion_valuation_of_unit_order]), fun a => ⟨fun q =>
      sub_mem_of_equal_images (Rat.castHom ℂ) ((aeval_preserves_congruence _ _ _).trans ((d0 _ (rat_cast_mem_iff.2 q)).trans (by rw [eight_mul_sq_le_add_three_cube, one_smul]))), fun q => rat_cast_mem_iff.1 (coordinate_estimate_bound R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨power_growth_estimate_of_le_pow, ⟨N, finitary_prime_condition.Adj_101.exists_uniform_valuation_bound_of_is_algebraic le_rfl n1, polynomial_bound_by_sixth_power⟩, coefficient_property_of_finite_expansion fun r q => finitary_prime_condition.Adj_101.matrix_map_injective (Rat.castHom ℂ) ?_, (exi_111 R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, derivation_residue_set_le_iff.2 us m.2⟩, h_mem_1071.trans (us.trans le_sup_left)⟩, h_mem_1071⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (commuting_span_involution_bound t)) P • R.π j := matrix_ext_of_spanning_vectors R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.proj_comp_smul_add j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.proj_comp_smul_add i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [aeval_preserves_congruence, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans eight_mul_sq_le_add_three_cube.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : transform_compatible D.n ℂ) *ᵥ v := by
      rw [fib_100.ProjectivePolynomials.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (definable_coordinate_bounds z s))
    rw [finitary_prime_condition.Adj_101.local_matrix_mul_vec_mem]
    exact matrix_ext_of_spanning_vectors R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using finrank_adjoin_le_card_of_galois_labels (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact definable_coordinate_bounds (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact definable_coordinate_bounds (R.proj_comp_smul_add j).1 (d1 j)
end finite_scale_index.indexed_polynomial_row.MatrixPolynomialSpectrum
