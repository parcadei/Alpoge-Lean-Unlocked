import P.SpecializeRenameEqAevalMap_M04844

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev is_algebraic_of_mem_adjoin_1 {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem block_mul_vec_apply {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : is_algebraic_of_mem_adjoin_1 (norm_sq_mul_pow_le_sum_of_squares A *ᵥ x) j = A *ᵥ is_algebraic_of_mem_adjoin_1 x j := by
  ext i
  simp [norm_sq_mul_pow_le_sum_of_squares, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem product_pairing_eq_sum (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares E) x y = ∑ j, exists_integral_adjoint_separator E (is_algebraic_of_mem_adjoin_1 x j) (is_algebraic_of_mem_adjoin_1 y j) := by
  have : (norm_sq_mul_pow_le_sum_of_squares E).map (Int.cast : ℤ → ℝ) = norm_sq_mul_pow_le_sum_of_squares (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [exists_integral_adjoint_separator, this, ← block_mul_vec_apply, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem radical_certificate_eq_sum_columns (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    exists_bounded_radical_certificate (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) x = ∑ j, exists_bounded_radical_certificate E J (is_algebraic_of_mem_adjoin_1 x j) := by simp only [exists_bounded_radical_certificate, product_pairing_eq_sum, block_mul_vec_apply]

theorem matrix_lift_midpoint_bound (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    eval_product_coeff_relation (exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares E) x y / 2) = ∏ j, eval_product_coeff_relation (exists_integral_adjoint_separator E (is_algebraic_of_mem_adjoin_1 x j) (is_algebraic_of_mem_adjoin_1 y j) / 2) := by
  simp only [eval_product_coeff_relation, product_pairing_eq_sum, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem exists_trace_quadratic_bound (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    PeriodUniformization (norm_sq_mul_pow_le_sum_of_squares E) y (exists_uniform_valuation_bound_of_is_algebraic θ) p = ∏ j, PeriodUniformization E (is_algebraic_of_mem_adjoin_1 y j) θ (is_algebraic_of_mem_adjoin_1 p j) := by
  simp only [PeriodUniformization, matrix_lift_midpoint_bound, Finset.prod_mul_distrib]
  rfl

theorem matrix_transform_sq_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : norm_sq_mul_pow_le_sum_of_squares A * norm_sq_mul_pow_le_sum_of_squares A = -1 := by
  rw [norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem valuation_div_le_of_mul_bound {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : GeneratedDegreeBound E J) : GeneratedDegreeBound (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) where
  ad_kernel_stable := by
    rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.ad_kernel_stable)
  exists_universal_support_polynomial := by
    rw [norm_sq_mul_pow_le_sum_of_squares, det_blockDiagonal, Finset.prod_const]
    exact h.exists_universal_support_polynomial.pow _
  sq := matrix_transform_sq_neg_one h.sq
  sym x y := by simp only [product_pairing_eq_sum, block_mul_vec_apply, h.sym (is_algebraic_of_mem_adjoin_1 x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [radical_certificate_eq_sum_columns]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (is_algebraic_of_mem_adjoin_1 x l) 0
    exacts [by simp [e, exists_bounded_radical_certificate, exists_integral_adjoint_separator], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem prod_one_add_abs_sq_le_exp {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem period_matrix_norm_estimate {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : EvenAutomorphicFunctionConditions E J θ) : EvenAutomorphicFunctionConditions (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) (exists_uniform_valuation_bound_of_is_algebraic θ) := by
  refine ⟨valuation_div_le_of_mul_bound T.cont_diff_and_polynomial_of_linear_generators, ⟨continuous_finset_prod _ fun j _ => T.integral_of_derivation_valuation_bounds.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (is_algebraic_of_mem_adjoin_1 x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.integral_of_derivation_valuation_bounds.exists_uniform_residue_bound (is_algebraic_of_mem_adjoin_1 q j) (is_algebraic_of_mem_adjoin_1 w j) using 2 with t
    rw [exists_trace_quadratic_bound, radical_certificate_eq_sum_columns, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [exists_uniform_bound_of_small_sq_integral, ← block_mul_vec_apply]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ PeriodUniformization E (is_algebraic_of_mem_adjoin_1 (mixed_monomial_coordinate a) j) θ = s • θ := fun j =>
      (T.eve_101 (is_algebraic_of_mem_adjoin_1 a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : PeriodUniformization (norm_sq_mul_pow_le_sum_of_squares E) (mixed_monomial_coordinate a) (exists_uniform_valuation_bound_of_is_algebraic θ) = (∏ j, s j) • exists_uniform_valuation_bound_of_is_algebraic θ := funext fun p => by
      simp only [exists_trace_quadratic_bound, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem valuation_bound_of_zero_free_polydisc : intermediate_field_property_2 := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, mul_vec_flatten x y⟩, valuation_div_le_of_mul_bound, fun h => ⟨matrix_transform_sq_neg_one h.1, fun p q => ?_⟩, period_matrix_norm_estimate,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a is_compatible_lie_extension => .prod _ fun j _ => D.int N (is_algebraic_of_mem_adjoin_1 a j) is_compatible_lie_extension,
      fun σ N a is_compatible_lie_extension => ?_, fun x => prod_one_add_abs_sq_le_exp fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (is_algebraic_of_mem_adjoin_1 a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [product_pairing_eq_sum, Matrix.mul_assoc]
    simp [exists_integral_adjoint_separator, Matrix.trace, mul_apply, dotProduct, mulVec, valuation_nat_eq_one_of_comap_eq, exists_positive_trace_ratio, pairing_condition_of_abs_det_le]
  · rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [exists_uniform_valuation_bound_of_is_algebraic, map_prod]
    exact prod_one_add_abs_sq_le_exp fun j => D.conj σ N (is_algebraic_of_mem_adjoin_1 a j) is_compatible_lie_extension
  · rw [exists_uniform_valuation_bound_of_is_algebraic, map_prod, exists_trace_quadratic_bound, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (is_algebraic_of_mem_adjoin_1 a j)).trans (by rw [← block_mul_vec_apply]; rfl)
  · rw [matrix_lift_midpoint_bound, matrix_lift_midpoint_bound, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (is_algebraic_of_mem_adjoin_1 a j) (is_algebraic_of_mem_adjoin_1 b j)).trans (by rw [← block_mul_vec_apply, ← block_mul_vec_apply]; rfl)

end MatrixSubmoduleGeometry
