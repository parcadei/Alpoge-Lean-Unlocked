import P.HasDerivAtAffineLine_M71594
import P.DiagonalNeZeroOfValuedFamily_M86725

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def split_integer_coordinate_equiv (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem quadratic_form_add_single (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dot_mulvec_comm_of_symmetric h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem dot_coordinate_transform (h : Adj_101 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ coordinate_matrix_transform_1 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := diagonal_ne_zero_of_valued_family h i
  have e : coordinate_matrix_transform_1 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [coordinate_transform_mul_vec_apply]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dot_mulvec_comm_of_symmetric h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem theta_coordinate_factor_1 (h : Adj_101 W) (i : ν) (z : ν → ℂ) : exists_aeval_compatible_specialization W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := exists_pos_lower_bound_of_pos_def h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_lattice_exp_neg.mul_left _) fun l => theta_exponential_norm_le (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [exists_aeval_compatible_specialization, ← (split_integer_coordinate_equiv i).tsum_eq]
  refine ((split_integer_coordinate_equiv i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((split_integer_coordinate_equiv i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [split_integer_coordinate_equiv, m.2]
    · simp [split_integer_coordinate_equiv, hj]
  simp only [Function.comp_apply, e]
  rw [quadratic_form_add_single h.1, ex_add, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem period_matrix_coordinate_transform (h : Adj_101 W) (i : ν) (z : ν → ℂ) : exists_aeval_compatible_specialization W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * exists_aeval_compatible_specialization (period_matrix_first_pivot_transform i W) (coordinate_matrix_transform_1 i W *ᵥ z) := by
  have h0 := diagonal_ne_zero_of_valued_family h i
  rw [theta_coordinate_factor_1 h i, theta_coordinate_factor_1 (siegel_period_transform h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : period_matrix_first_pivot_transform i W *ᵥ x = coordinate_matrix_transform_1 i W *ᵥ W *ᵥ x := by
    have e := matrix_coordinate_update W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, coordinate_transform_mul_vec_apply]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : period_matrix_first_pivot_transform i W i i = -1 / W i i := by simp [period_matrix_first_pivot_transform]
  have spe_100 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have finite_prime_condition_of_max_valuation_diff : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ coordinate_matrix_transform_1 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [dot_coordinate_transform h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, spe_100, ← mulVec_smul, ← mulVec_add, coordinate_transform_mul_vec_apply, coordinate_transform_mul_vec_apply,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have integral_polynomial_hypothesis_of_aux_conditions := congrArg ex finite_prime_condition_of_max_valuation_diff
  rw [ex_add, ex_add] at integral_polynomial_hypothesis_of_aux_conditions
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * integral_polynomial_hypothesis_of_aux_conditions

theorem symplectic_period_transform_1 (h : Adj_101 W) (i : ν) :
    (symplectic_coordinate_map i).symplectic_period_relation W (period_matrix_first_pivot_transform i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := diagonal_ne_zero_of_valued_family h i
  refine ⟨one_div_ne_zero ?_, ⟨coordinate_matrix_transform_1 i W, ?_, coordinate_transform_mul_vec h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_coordinate_transform, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : torsion_card_le_degree_pow 2 (symplectic_coordinate_map i).mat_110 = 0 := by
      rw [show (symplectic_coordinate_map i).mat_110 = 0 from rfl]
      ext j <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier]
    have e1 : complex_of_rooted_direction_system ((symplectic_coordinate_map i).map a).1 = complex_of_rooted_direction_system a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((symplectic_coordinate_map i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [complex_of_rooted_direction_system]
      · simp [complex_of_rooted_direction_system, hj]
    have e2 : complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 W a + -(eve_101 W a i ^ 2 / W i i) =
        complex_of_rooted_direction_system ((symplectic_coordinate_map i).map a).1 ⬝ᵥ coordinate_matrix_transform_1 i W *ᵥ eve_101 W a := by
      have spe_100 : eve_101 W a i = (W *ᵥ complex_of_rooted_direction_system a.1) i + a.2 i := rfl
      rw [dot_coordinate_transform h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, spe_100, complex_of_rooted_direction_system, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, trdeg_of_independent_coordinate_polynomials, add_zero, EvenAutomorphicFunctionConditions, EvenAutomorphicFunctionConditions, coordinate_transform_mul_vec h, period_matrix_coordinate_transform h i, ← e2, ex_add]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, ex_zero_3]
    ring

end NumberFieldEmbeddings_1
