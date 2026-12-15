import P.SpecializeRenameEqAevalMap_M04844

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def exists_ball_eventually_regular {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ valuation_nat_eq_one_of_comap_eq x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (valuation_nat_eq_one_of_comap_eq x) (valuation_nat_eq_one_of_comap_eq y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (valuation_nat_eq_one_of_comap_eq x)) (i, j)

omit [DecidableEq ι] in
theorem trace_ratio_matrix_action (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio (exists_ball_eventually_regular P x)) = exists_positive_trace_ratio P *ᵥ valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio x) := by
  ext p
  simp [valuation_nat_eq_one_of_comap_eq, exists_positive_trace_ratio, exists_ball_eventually_regular, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem map_matrix_action (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : pairing_condition_of_abs_det_le (exists_ball_eventually_regular P x) = exists_ball_eventually_regular (pairing_condition_of_abs_det_le P) (pairing_condition_of_abs_det_le x) := by
  ext i j
  simp [valuation_nat_eq_one_of_comap_eq, pairing_condition_of_abs_det_le, exists_ball_eventually_regular, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem homogeneous_family_smul_pow (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : exists_ball_eventually_regular (c • P) x = c • exists_ball_eventually_regular P x := by
  ext i j
  exact congrFun (smul_mulVec c P (valuation_nat_eq_one_of_comap_eq x)) (i, j)

omit [DecidableEq ι] in
theorem exists_common_denominator_of_transcendental (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = pairing_condition_of_abs_det_le z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def block_diagonal_adjoint {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem matrix_action_eq_sum_blocks (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    exists_ball_eventually_regular P x i' j' = ∑ j, (block_diagonal_adjoint P j' j * x) i' j := by
  simp only [exists_ball_eventually_regular, block_diagonal_adjoint, valuation_nat_eq_one_of_comap_eq, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem commute_block_diagonal_adjoint {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : norm_sq_mul_pow_le_sum_of_squares J * P = P * norm_sq_mul_pow_le_sum_of_squares J) (j' j : ι) :
    J * block_diagonal_adjoint P j' j = block_diagonal_adjoint P j' j * J := by
  ext i' i
  simpa [norm_sq_mul_pow_le_sum_of_squares, block_diagonal_adjoint, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem finite_prime_condition_of_max_valuation_diff (valuation_bound_of_zero_free_polydisc : intermediate_field_property_2) (r1 : maximal_valuation_difference) (e1 : decode_assignment) : finitary_prime_condition := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C cont_diff_and_polynomial_of_linear_generators hE first_variable_not_mem_ideal blo_104 env => ?_⟩
  obtain ⟨W, ⟨⟨tez_100, twm_100, -⟩, -⟩, hlo_145⟩ := env.least
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := e1 _ _ W X ((valuation_bound_of_zero_free_polydisc ι E J 0).2.1 cont_diff_and_polynomial_of_linear_generators) ((valuation_bound_of_zero_free_polydisc ι E J 0).2.2.1 hE) (fun p q => by
    rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply]
    split_ifs
    exacts [blo_104 _ _, abs_zero.trans_le first_variable_not_mem_ideal]) tez_100 twm_100
  obtain ⟨e, Q, e0, hQ⟩ := exists_common_denominator_of_transcendental P
  have fix : ∀ x ∈ C, exists_ball_eventually_regular P x = x := fun x hx => mul_add_eq_iff_of_lt (Matrix.ext fun i j =>
    congrFun ((trace_ratio_matrix_action P x).trans (p2 _ ((hlo_145 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • exists_ball_eventually_regular P (pairing_condition_of_abs_det_le z) = pairing_condition_of_abs_det_le (exists_ball_eventually_regular Q z) := fun z => by rw [map_matrix_action, ← hQ, homogeneous_family_smul_pow]
  refine ⟨exists_ball_eventually_regular P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((hlo_145 _).1 (trace_ratio_matrix_action P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := projection_eq_of_bracket_eq_zero (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio x)) (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio y))
    rw [← trace_ratio_matrix_action, ← trace_ratio_matrix_action, trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc, trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc] at this
    exact_mod_cast this
  · convert closed_pair_orbit_bound (a, b) (i, j)
    simp [exists_ball_eventually_regular, valuation_nat_eq_one_of_comap_eq, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : norm_sq_mul_pow_le_sum_of_squares J * exists_positive_trace_ratio (pairing_condition_of_abs_det_le Q) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le Q) * norm_sq_mul_pow_le_sum_of_squares J := by
      have : exists_positive_trace_ratio (pairing_condition_of_abs_det_le Q) = (e : ℝ) • exists_positive_trace_ratio P := by
        rw [← hQ]
        ext p q
        simp [exists_positive_trace_ratio]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show norm_sq_mul_pow_le_sum_of_squares J * exists_positive_trace_ratio P = _ from transpose_mul_form_eq_form_mul]
    have bracket_quadratic_form_le : exists_ball_eventually_regular Q 1 = (e : ℤ) • 1 := representation_ext (by rw [← int, matrix_cast_smul, det_bound_one, fix 1 C.one_mem, Int.cast_natCast])
    have exists_monic_division_degree_bound : ∀ i j, (e : ℤ) * N ∣ (exists_ball_eventually_regular Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * block_diagonal_adjoint Q j l) i l := by
        rw [show (e : ℤ) • u = u * exists_ball_eventually_regular Q 1 by rw [bracket_quadratic_form_le, Matrix.mul_smul, mul_one], mul_apply]
        simp only [matrix_action_eq_sum_blocks, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, matrix_action_eq_sum_blocks, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (block_diagonal_adjoint Q j l) (commute_block_diagonal_adjoint c1 j l) i l)
    choose m hm using exists_monic_division_degree_bound
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← matrix_cast_smul]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end MatrixSubmoduleGeometry
