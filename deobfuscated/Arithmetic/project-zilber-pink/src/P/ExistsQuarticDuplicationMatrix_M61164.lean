import P.ExistsBranchedFibersAndPullback_M62045
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def LatticeSpanningWitness (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, auxiliary_matrix_minor W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem differential_elimination_bound (u : IsUnit ψ.det) (u' : IsUnit χ.det) (polynomial_differentiation_condition_1 : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (adjoin_bound_of_polynomial_relation : auxiliary_matrix_minor W A) (pulled_back_operator_condition : auxiliary_matrix_minor W B) (bounded_polynomial_projection : auxiliary_matrix_minor W C) (exists_continuous_polynomial_divided_difference : auxiliary_matrix_minor W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (scaled_matrix_product_expansion : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (total_degree_aeval_le_sq : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    LatticeSpanningWitness (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, exi_122, evr_100, blm_100⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro adjoin_bound_of_polynomial_relation (And.intro pulled_back_operator_condition (And.intro bounded_polynomial_projection exists_continuous_polynomial_divided_difference))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((blm_100 i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast polynomial_differentiation_condition_1
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem transfer_lie_bounds {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem BranchedFiberData.exists_integral_regular_representation {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : BranchedFiberData W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.eventually_residue_span_bound, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.matrix_exponent_weight]; simp

theorem exists_quartic_duplication_matrix [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (exists_residue_unit_generator : PermutationTripleEncoding (R C)) (hG : BoundedMatrixComparison G) (b : matrix_pair_compatibility_1 G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (polynomial_differentiation_condition_1 : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : BranchedFiberData W χ 1 σ σ') (m' : BranchedFiberData W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (exists_square_decomposition_of_quartic : B * B ≤ T) (T1 : 1 ≤ T) (exi_119 : T ≤ W) (exists_affine_fourth_power_repr : d ≤ W)
    (count_le_succ_height_mul_pi : Fintype.card n' ≤ W) (h : BoundedMatrixComparison Q) (sj : matrix_pair_compatibility_1 (R ψ) j (-j)) (x : OrthogonalIdempotentDecomposition ψ a Q j B e) (x' : OrthogonalIdempotentDecomposition ψ a Q j B e')
    (ln : ∀ π, OrthogonalIdempotentDecomposition ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), BranchedFiberData W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : LatticeSpanningWitness ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, projection_eq_of_bracket_eq_zero, -, closed_pair_orbit_bound, -, meromorphic_data, -⟩ := thi_100 h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 exists_square_decomposition_of_quartic
  obtain ⟨π', s', q0, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, -, definable_determinant_product_equations, -, definable_exists_det_product⟩ := thi_100 h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 exists_square_decomposition_of_quartic
  have w : (2 : ℚ) ≤ W := by exact_mod_cast polynomial_differentiation_condition_1
  have tez_100 : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have analytic_tensor_entry : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have twm_100 : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans analytic_tensor_entry
  have invariant_period_coefficient : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have bounded_bilinear_relation_complexity := (x'.d.mul x.d).mono (exists_square_decomposition_of_quartic.trans exi_119)
  have d0 : ∀ {a b : Type}, auxiliary_matrix_minor (W ^ 5) (0 : Matrix a b ℚ) := (unit_denominator_iff_integral_entries.2 fun _ _ => zero_mem _).mono (by omega)
  have relation_witness_weight : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have eval_annihilator_eq_zero_iff : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (exists_idempotent_of_prime_components h (x.sq_le_sum_norm_pow_sq h k sj) (x'.sq_le_sum_norm_pow_sq h k sj) (relation_mul.symm.trans (congrArg R x.i)) (relation_mul.symm.trans (congrArg R x'.i))).1
    rw [← relation_mul, trace_transport] at this
    rw [relation_witness_weight, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have h_loc_9411 : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have matrix_difference_condition : R (e' * e) * j = j * R (e' * e) := by rw [relation_mul]; exact (Commute.mul_right x'.exists_alg_equiv_of_fixed_values x.exists_alg_equiv_of_fixed_values).symm
  have dg : ∀ A A' : Matrix n n ℚ, auxiliary_matrix_minor (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      LatticeSpanningWitness ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack => differential_elimination_bound u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (identity_auxiliary_minor.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [le_one_sub_inv_mul]) iterate_two_pow_le_ack (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (count_le_succ_height_mul_pi.trans tez_100))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (bounded_bilinear_relation_complexity.mono tez_100) (by rw [closed_pair_orbit_bound, finite_evaluation_comparison z, sub_zero]) h_loc_9411 matrix_difference_condition (eval_annihilator_eq_zero_iff.trans (Nat.cast_le.2 tez_100))
  obtain ⟨K, Y, t, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, BranchedFiberData W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.exists_integral_regular_representation.1]
  have f1 := (f y p1).trans y.exists_integral_regular_representation.1
  have f2 := (f y projection_eq_of_bracket_eq_zero).trans (Matrix.zero_mul _)
  have map_ring_bifiltration_exp_mul_exp := (f y' bracket_quadratic_form_le).trans y'.exists_integral_regular_representation.1
  have lie_bracket_matrix_intertwine := (f y' eva_104).trans (Matrix.zero_mul _)
  have bracket_eq_zero_of_fixed : Y * e = Y := by rw [← y.exists_integral_regular_representation.2, Matrix.mul_assoc, p2]
  have bracket_map_of_fixed_vector : π' * (e' * e) = 0 := by rw [← mul_assoc, definable_formula_exists_arrays, definable_exists_finite_coefficient_data]
  have trace_matrix_mul_vec_eq_zero : Y' * (e' * e) = 0 := by rw [← y'.exists_integral_regular_representation.2, Matrix.mul_assoc, bracket_map_of_fixed_vector, Matrix.mul_zero]
  have measure_bound_at_eight : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, bracket_map_of_fixed_vector, sub_zero, one_mul, closed_pair_orbit_bound]
  have measure_condition_nine : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.exists_integral_regular_representation.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have bounded_relation_complexity_of_section_coordinate : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    map_aeval_eq_aeval_map_of_compatible (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (exists_residue_unit_generator.exists_real_invertible_intertwiner hG b (y2.sub_left determinant_product_equations_of_fintype) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, BranchedFiberData W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.eventually_residue_span_bound, relation_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using bounded_relation_complexity_of_section_coordinate c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, maximal_valuation_difference y.matrix_exponent_weight, Matrix.one_mul]
      have c := transfer_lie_bounds (z := R a ^ i * j) (relation_mul.symm.trans (congrArg R closed_pair_orbit_bound)) (relation_mul.symm.trans (congrArg R definable_determinant_product_equations))
        (relation_mul.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, projection_eq_of_bracket_eq_zero, sub_zero])))
        (relation_mul.symm.trans (congrArg R (by rw [sub_mul, bracket_map_of_fixed_vector, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (relation_mul.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans relation_mul)) i).mul_left matrix_difference_condition.symm)
      have := ty i
      simp only [relation_mul, lift_sub, valuation_relation_pow_1, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.exists_alg_equiv_of_fixed_values, ← x'.exists_alg_equiv_of_fixed_values, g y mixed_anticommutator_eq_scaled_delta h_le_4472, g y' map_zeta_ratio_inv_action unit_equation_ratio_height_le] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((bounded_bilinear_relation_complexity.add (y'.scaled_product_le.mul y.exists_gl_of_dyadic_inverse)).mono analytic_tensor_entry) ?_ ?_ ?_ (.trans ?_ invariant_period_coefficient)
    · rw [add_mul, mul_add, mul_add, measure_bound_at_eight, ← Matrix.mul_assoc _ K', measure_condition_nine, Matrix.mul_assoc K, trace_matrix_mul_vec_eq_zero, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.matrix_exponent_weight]
      simp [y.eventually_residue_span_bound]
    · rw [mul_add, add_mul, h_loc_9411, ← Matrix.mul_assoc, map_ring_bifiltration_exp_mul_exp, Matrix.mul_assoc, bracket_eq_zero_of_fixed]
    · rw [lift_add_1, add_mul, mul_add, matrix_difference_condition, relation_mul (A := K'), Matrix.mul_assoc, distinguished_value_2, ← Matrix.mul_assoc, ← unit_equation_ratio_height_le, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.eval_ratio_field_descent y'
    rw [relation_witness_weight] at eval_annihilator_eq_zero_iff ⊢
    simpa [c] using add_le_add eval_annihilator_eq_zero_iff this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (relation_mul.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (relation_mul.symm.trans ((congrArg R b).trans eq_zero_iff_of_rel)) i l)) i
  obtain rfl := analytic_growth_of_local_bounds (maximal_valuation_difference y.matrix_exponent_weight) (h_le_4472.symm.trans ((g f1 f2 ty).trans (bounded_relation_complexity_of_section_coordinate mixed_anticommutator_eq_scaled_delta _)))
  obtain rfl := analytic_growth_of_local_bounds (maximal_valuation_difference y'.matrix_exponent_weight) (unit_equation_ratio_height_le.symm.trans ((g map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine ty').trans (bounded_relation_complexity_of_section_coordinate map_zeta_ratio_inv_action _)))
  have h_le_6298 : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine differential_elimination_bound u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (bounded_bilinear_relation_complexity.mono tez_100) ((y'.scaled_product_le.mul m.exists_gl_of_dyadic_inverse).mono twm_100)
    ((m'.scaled_product_le.mul y.exists_gl_of_dyadic_inverse).mono twm_100) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨h_loc_9411, by rw [← Matrix.mul_assoc, map_ring_bifiltration_exp_mul_exp], by rw [Matrix.mul_assoc, bracket_eq_zero_of_fixed]⟩ ⟨matrix_difference_condition, ?_, ?_, by simp⟩
    (eval_annihilator_eq_zero_iff.trans (Nat.cast_le.2 tez_100)) ((m.eval_ratio_field_descent y').trans h_le_6298) ((y.eval_ratio_field_descent m').trans h_le_6298) (by simp)
  · rw [measure_bound_at_eight, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.matrix_exponent_weight]; simp [y.eventually_residue_span_bound]
  · rw [← Matrix.mul_assoc, measure_condition_nine]; simp
  · rw [Matrix.mul_assoc, trace_matrix_mul_vec_eq_zero]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.matrix_exponent_weight]; simp [m.eventually_residue_span_bound]
  · simp only [hU, relation_mul, ← Matrix.mul_assoc, unit_equation_ratio_height_le, Matrix.mul_assoc _ (R σ') (R σ), maximal_valuation_difference m.matrix_exponent_weight, Matrix.mul_one]
  · simp only [hU', relation_mul, Matrix.mul_assoc, distinguished_value_2, ← Matrix.mul_assoc (R τ') (R τ), maximal_valuation_difference m'.matrix_exponent_weight, Matrix.one_mul]
end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
