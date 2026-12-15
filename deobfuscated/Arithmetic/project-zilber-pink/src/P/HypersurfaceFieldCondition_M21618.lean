import P.DistLeOfRareResidueError_M13224
import P.ExistsNonzeroMinorAndLargerVanish_M82421

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Polynomial Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {n : ℕ} {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}
theorem hypersurface_field_condition : PolynomialMethods.number_field_polynomial_bound.hypersurface_size_condition_1 := by
  intro D valuation_filtration_piece definable_vector_combination sz ⟨c, _, E⟩
  have := sz.1
  obtain ⟨s, _, hs⟩ : ∃ s ≤ valuation_filtration_piece, ∀ p : Fin D.n × Fin D.n × Fin D.n, (D.L.c p.1 p.2.1 p.2.2).natAbs ≤ s := ⟨valuation_filtration_piece, le_rfl, fun p => sz.2 _ _ _⟩
  obtain ⟨c', block_diagonal_adjoint, b⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b block_diagonal_adjoint
  refine ⟨c', block_diagonal_adjoint.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun x hx a B H => ?_⟩
  have bracket_quadratic_form_le : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = pairing_condition_of_abs_det_le (ad D.L ℤ a) := (analytic_matrix_data.ProjectiveCoordinates.map_matrix_ad (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    bracket_quadratic_form_le ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := map_aeval_eq_zero_of_ker_le (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(mul_vec_eq_zero_of_det_ne_zero μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (mul_vec_eq_zero_of_det_ne_zero μ m).2⟩
  have I := fun {t P q m z₀} (u : SeparatingPolynomialData c t (GermExpressionBound ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (is_term_eval_section P q w) = 1 := by rw [(aeval_rational_section P q w 0).1, u.zero (.inl rfl), ← (aeval_rational_section P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (symplectic_similitude_product_transport hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (aeval_rational_section P q w 0).2] at this
      rw [(aeval_rational_section P q w _).1, (aeval_rational_section P q w _).1, (aeval_rational_section P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (eigenvalue_norm_le_dimension_mul_bound (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -, h_loc_20248, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : transform_compatible D.n ℤ), (∀ μ ∈ GermExpressionBound ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (polynomial_action_on_eigenvector P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, h_loc_20248, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨triple_sub_one_mul_eq_zero.1.trans l1, fun i => (triple_sub_one_mul_eq_zero.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (aeval_entry_bounds u1 mem_subfield_of_algebraic_sequence t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.exists_glued_residue_data μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.exists_glued_residue_data μ m).2]
      module
    · rw [← aeval_section_eq_inv_smul, ← bracket_quadratic_form_le]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (norm_eigenvalue_le (t := B) (fiber_matrix_pos_def (mem_homogeneous_system_1 hx)) (is_term_fintype_sum hx H) (by
    rw [← dot_killing_mul_vec_eq_trace_2, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ a : ℤ) by
      simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_rat_cast_2, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, triple_sub_one_mul_eq_zero, -, u4, -, h_loc_20248⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_loc_20248
  obtain ⟨i0, ist_101, ite_101, ite_102⟩ := I u _ n
  have d : ∀ M : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (pairing_condition_of_abs_det_le M) (is_term_eval_section P q z₀) := fun M => by
    rw [aeval_section_eq_inv_smul, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), ist_101.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_loc_20248) 2, (isUnit_det_of_right_inverse ite_101).ne_zero, _, _, bracket_quadratic_form_le ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv ite_101, bracket_quadratic_form_le, pairing_condition_of_abs_det_le, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, ite_102 v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le triple_sub_one_mul_eq_zero.1), Finset.sum_range]
    exact fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (fun i => triple_sub_one_mul_eq_zero.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : GermExpressionBound _ => aeval μ.1 (is_term_eval_section P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(aeval_rational_section P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := eventually_span_le_adjoin ((analytic_matrix_data.ProjectiveCoordinates.aeval_preserves_congruence (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (eventually_span_le_adjoin (fib_100.ProjectivePolynomials.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← analytic_matrix_data.ProjectiveCoordinates.aeval_preserves_congruence] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)
end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
namespace finite_scale_index.indexed_polynomial_row.MatrixPolynomialSpectrum
open Matrix Polynomial finite_scale_index.L finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open finitary_prime_condition (EquivariantProjection)
open finitary_prime_condition.Adj_101 (aeval_preserves_congruence valuation_bound_of_canonical_data sub_mem_of_equal_images torsion_valuation_of_unit_order rat_cast_mem_iff linear_map_mem_of_span coordinate_estimate_bound matrix_ext_of_spanning_vectors)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}
theorem exists_rational_norm_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (D : IsHypersurfacePresentation) (_ : D.n ≤ valuation_filtration_piece) (el : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_2 (1 + D.n + D.n) c) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h => exists_bounded_ad_polynomial h D) c := by
  obtain ⟨c, _, E⟩ := el
  obtain ⟨c', block_diagonal_adjoint, b⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b block_diagonal_adjoint
  refine ⟨c', block_diagonal_adjoint.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun x hx a B H k => ?_⟩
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
theorem exists_uniform_reduction_bound (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (integral_field_realization_norm_of_coords : PolynomialMethods.ArithmeticLinearRelations.ad_complexity_at_twice_dimension_sq) (D : IsHypersurfacePresentation) {valuation_filtration_piece : ℕ} (derivation_eq_on_transcendence_basis : PolynomialMethods.number_field_polynomial_bound.ReductionBounds D valuation_filtration_piece) :
    ∃ c ≤ PolynomialMethods.A 20 valuation_filtration_piece, ∀ y U (B : ℕ), D.lie_subspace_compatible U y → D.subalgebra_compatibility U B → InvolutionPreservingRepresentation D U → PairedRepresentationBounds D U y ((B + 2) ^ c) := by
  have definable_vector_combination := derivation_eq_on_transcendence_basis.exi_138
  have := derivation_eq_on_transcendence_basis.sz.1
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  obtain ⟨c, PP, re, -, separating_coordinates_smul, -⟩ := PolynomialMethods.number_field_polynomial_bound.B.dist_le_of_rare_residue_error derivation_eq_on_transcendence_basis.red
  obtain ⟨c1, _, exists_factorial_unit_bound⟩ := derivation_eq_on_transcendence_basis.exists_bounded_coordinate_translates
  obtain ⟨κ, _, integral_field_realization_norm_of_coords⟩ : ∃ κ ≤ PolynomialMethods.A 3 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h => exists_bounded_ad_complexity_open h D) κ := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, integral_field_realization_norm_of_coords D⟩
  obtain ⟨s, _, hs⟩ := PolynomialMethods.number_field_polynomial_bound.B.exists_uniform_structure_bound definable_vector_combination derivation_eq_on_transcendence_basis.sz
  obtain ⟨e, el, he⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial (C D.n * ((C valuation_filtration_piece * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C valuation_filtration_piece * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun y U B o de homogeneous_relation_matrix => ?_⟩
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
  obtain ⟨t, x, m, p, n, b⟩ := exists_factorial_unit_bound U y _ _ _ o (separating_coordinates_smul P hP U y B hr o de).1
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 bracket_quadratic_form_le)) (exists_rescaled_parameter_bounds g2 ⟨a, m, definable_formula_exists_arrays⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((valuation_filtration_piece * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares b fun i => fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), lift_compatibility_of_intertwining _ p.1 n.1, fun a' m' => (h_arg_13368 ⟨a', m', rfl⟩).trans (eva_104 _ n.2)⟩
theorem matrix_estimate_of_weierstrass (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weierstrass_invariants_and_torsion_mem : integral_polynomial_hypothesis.nonempty_equivariant_projection_of_commuting) : PolynomialMethods.number_field_polynomial_bound.matrix_submodule_stability := by
  intro integral_field_realization_norm_of_coords D valuation_filtration_piece derivation_eq_on_transcendence_basis eval_sum_smul_basis
  have definable_vector_combination := derivation_eq_on_transcendence_basis.exi_138
  obtain ⟨c, _, h⟩ := exists_uniform_reduction_bound lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action integral_field_realization_norm_of_coords D derivation_eq_on_transcendence_basis
  obtain ⟨c', _, el⟩ := exists_rational_norm_bound definable_vector_combination D derivation_eq_on_transcendence_basis.sz.1 eval_sum_smul_basis
  refine ⟨(c + 2) * c', by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y U B am de homogeneous_relation_matrix => ?_⟩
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
