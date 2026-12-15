module
public import P.MatrixSubstitution_M39432

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.operator_compatibility

open MvPolynomial

namespace linear_substitution_comp

variable {K : Type} [Field K] {n : ℕ}

theorem matrix_substitution_linear_form (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    matrix_substitution_1 B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [matrix_substitution_1, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem matrix_substitution_comp (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    matrix_substitution_1 B (matrix_substitution_1 A f) = matrix_substitution_1 (A * B) f := by
  change (matrix_substitution_1 B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [matrix_substitution_linear_form]
  rfl

theorem matrix_substitution_one_1 (f : MvPolynomial (Fin n) K) : matrix_substitution_1 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem homogeneous_matrix_substitution_1 (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (matrix_substitution_1 A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem aeval_matrix_substitution_1 (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (matrix_substitution_1 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [matrix_substitution_1, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem eval_single_eq_pure_coeff {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have height_bound_prod : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
      if ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro d
    split_ifs with hd
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hd j hj]
    · obtain ⟨j, hj⟩ := not_forall.mp hd
      obtain ⟨hj, hdj⟩ := Classical.not_imp.mp hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hdj])
  simp only [height_bound_prod, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd eva_108
    refine ite_eq_right_iff.mpr fun szp_100 => (eva_108 ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, szp_100 j hj]
    have exists_weighted_homogeneous_monic_relation := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at exists_weighted_homogeneous_monic_relation
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at exists_weighted_homogeneous_monic_relation
    rw [hdi, exists_weighted_homogeneous_monic_relation]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end linear_substitution_comp

open linear_substitution_comp in
theorem linear_substitution_composition : linear_substitution_comp := by
  intro K _ n A B f
  refine ⟨matrix_substitution_comp A B f, matrix_substitution_one_1 f, fun m hf => homogeneous_matrix_substitution_1 A hf,
    fun L _ _ t => aeval_matrix_substitution_1 A f L t, fun m h hf => ?_⟩
  have he := aeval_matrix_substitution_1 A f K (Pi.single ⟨0, h⟩ 1)
  rw [← eval_single_eq_pure_coeff (homogeneous_matrix_substitution_1 A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end w_arith.witt_homogeneous_certificate.operator_compatibility
