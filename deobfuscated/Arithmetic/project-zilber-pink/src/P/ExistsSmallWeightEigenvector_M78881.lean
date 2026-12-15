import P.FinrankAdjoinLeCardOfGaloisLabels_M47853
import P.AffineRelationSystem_M40106

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialCoefficients_5
open MvPolynomial Matrix Finset
open scoped Classical

theorem exists_small_weight_eigenvector : maps_to_and_image_diameter_bound := fun s ζ F R o B a n => by
  have up : ∀ {x j}, x ≤ A j R → j ≤ 9 → x ≤ F^[1] R := fun p l => o.generated_subring_le (k := 0) p l
  have local_pair_relation : 0 < R := lt_of_lt_of_le (by decide) B
  have N2 : 4004000 * R ≤ A 2 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (a := 2002) (b := 2000) B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)
  have integral_block_form : 4004000 * R + 2 ≤ A 3 R := NumberFieldPolynomials_5.ad B N2 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
  have is_compatible_lie_extension : ((4004000 * R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have bounded_polynomial_projection := fun t => AffineRelationSystem.scaled_ball_mean_le_integral (t := t) local_pair_relation
  generalize 4004000 * R = N at *
  let T := Fintype.piFinset fun _ : Fin a => (Icc (-A 3 R : ℤ) (A 3 R) ×ˢ Icc (-A 3 R : ℤ) (A 3 R) ×ˢ range 2003).filter (AffineRelationSystem N)
  refine ⟨#T, up (j := 8) ?_ (by decide), fun _ => a, fun i w j => (matrix_reduction_of_auxiliary_bounds ((T.equivFin.symm i).1 j) + ((T.equivFin.symm i).1 j).2.2 * w j) / N,
    fun i => ?_, fun p m => ?_⟩
  · have b : A 3 R + 1 + A 3 R ≤ A 5 R := NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.ad B le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))) (NumberFieldPolynomials_5.up le_rfl)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B ((card_filter_le _ _).trans ?_) (NumberFieldPolynomials_5.polynomial_sum_range_bound n)
    rw [card_product, card_product, Int.card_Icc, card_range, show ((A 3 R : ℤ) + 1 - -A 3 R).toNat = A 3 R + 1 + A 3 R by omega]
    exact NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up b) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B b (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
  · have k : ∀ j, AffineRelationSystem N ((T.equivFin.symm i).1 j) := fun j => (mem_filter.1 (Fintype.mem_piFinset.1 (T.equivFin.symm i).2 j)).2
    beta_reduce
    generalize (T.equivFin.symm i).1 = t at k ⊢
    obtain ⟨L, l, d⟩ := analytic_affine_coordinates_fderiv (fun j => matrix_reduction_of_auxiliary_bounds (t j)) (e := fun j => (t j).2.2) (fun j => Nat.cast_ne_zero.2 (k j).1.ne') is_compatible_lie_extension
    have n' := up (NumberFieldPolynomials_5.polynomial_sum_range_bound (j := 0) n) (by decide)
    refine ⟨⟨⟨n', n', a, n', _, ⟨fun x _ => (d x).1, fun i j => ⟨C (L (Pi.single j 1) i), by simp, fun x _ => by
      rw [eval_C]; exact congrArg (· (Pi.single j 1) i) (d x).2⟩⟩, fun j => ⟨_, (((((((lie_functional_bound.linear_differential_operator_identity N).mul (.X none)).fg_adjoin_and_is_transcendence_basis
        ((lie_functional_bound.linear_differential_operator_identity (t j).2.2).mul (.X (some j)))).fg_adjoin_and_is_transcendence_basis ((lie_functional_bound.int (t j).1).mono (Nat.zero_le _) le_rfl)).pow 2).add
          (((lie_functional_bound.int (t j).2.1).pow 2).mono (Nat.zero_le _) le_rfl))).residue_factors_through_zmod (up (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (j := 0) B (by decide)) (by decide))
            (up (j := 6) ?_ (by decide)), fun z => ?_, fun x _ => ?_⟩, fun j => ⟨j, fun _ _ => rfl⟩⟩, fun x _ => by rw [(d x).2]; exact l⟩,
      fun x m j => (bounded_polynomial_projection _ (k j) (m j) (m j).2).1, fun x m y m' =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (bounded_polynomial_projection _ (k j) (m j) (m' j).2).2⟩
    · rw [mul_one, mul_one]
      exact NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.ad B N2 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B ((k j).2.1.trans (by decide)))) ((k j).box.1.trans integral_block_form)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
        (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.up ((k j).box.2.trans integral_block_form)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
    · have := congrArg (eval fun o : Option (Fin a) => o.elim ((((t j).1 : ℂ) + 1) / N) 0) z
      simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, Pi.zero_apply, mul_zero, sub_zero,
        mul_div_cancel₀ _ is_compatible_lie_extension, add_sub_cancel_left, map_zero] at this
      exact (by positivity : (0 : ℤ) < 1 ^ 2 + (t j).2.1 ^ 2).ne' (by exact_mod_cast this)
    · simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, mul_div_cancel₀ _ is_compatible_lie_extension, matrix_reduction_of_auxiliary_bounds]
      linear_combination ((t j).2.1 : ℂ) ^ 2 * Complex.I_sq
  · choose t w k q e using fun j => eq_zero_of_grid_vanishing (N := N) (mul_ne_zero is_compatible_lie_extension (m j).1) (by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (m j).2)
    refine ⟨T.equivFin ⟨t, Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨?_, k j⟩⟩, w, q, funext fun j => ?_⟩
    · have := (k j).box
      have := (k j).2.1
      simp only [mem_product, mem_Icc, mem_range]
      omega
    · simp only [Equiv.symm_apply_apply, e, mul_div_cancel_left₀ _ is_compatible_lie_extension]

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialCoefficients_5
