import P.Value_M61093

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

private def DifferentialHeightData (n : ℕ) (P : (OrthogonalTripotentDecomposition F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem weight_zero_1 (n : ℕ) : DifferentialHeightData n (0 : (OrthogonalTripotentDecomposition F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem ad_bracket_eigenvalue_add {n : ℕ} {P Q : (OrthogonalTripotentDecomposition F)[X]} (hP : DifferentialHeightData n P) (hQ : DifferentialHeightData n Q) : DifferentialHeightData n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem differential_height_const_mul {n : ℕ} {P : (OrthogonalTripotentDecomposition F)[X]} (c : OrthogonalTripotentDecomposition F) (hc : c.IsHomogeneous 0) (hP : DifferentialHeightData n P) :
    DifferentialHeightData n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem differential_height_mul {m n : ℕ} {P Q : (OrthogonalTripotentDecomposition F)[X]} (hP : DifferentialHeightData m P) (hQ : DifferentialHeightData n Q) :
    DifferentialHeightData (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem differential_height_of_entry_bound : DifferentialHeightData 0 (1 : (OrthogonalTripotentDecomposition F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem eigenvalue_shift_of_pow {n : ℕ} {P : (OrthogonalTripotentDecomposition F)[X]} (hP : DifferentialHeightData n P) (k : ℕ) : DifferentialHeightData (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact differential_height_of_entry_bound
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact differential_height_mul ih hP

private theorem differential_height_data_x : DifferentialHeightData 1 (Polynomial.X : (OrthogonalTripotentDecomposition F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem differential_height_data_linear (A c : OrthogonalTripotentDecomposition F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    DifferentialHeightData 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem height_first_affine_coordinate (u : F) : DifferentialHeightData 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  differential_height_data_linear _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem height_second_affine_coordinate (v : F) : DifferentialHeightData 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  differential_height_data_linear _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem chart_transform_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    exists_chart_for_parameter_fiber u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [exists_chart_for_parameter_fiber, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem differential_height_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    DifferentialHeightData (s 0 + s 1 + s 2) (exists_chart_for_parameter_fiber u v (MvPolynomial.monomial s c)) := by
  rw [chart_transform_monomial]
  refine differential_height_const_mul _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := differential_height_mul (differential_height_mul (eigenvalue_shift_of_pow (height_first_affine_coordinate u) (s 0)) (eigenvalue_shift_of_pow differential_height_data_x (s 1)))
    (eigenvalue_shift_of_pow (height_second_affine_coordinate v) (s 2))
  simpa only [mul_one] using h

private theorem top_coeff_chart_transform_monomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (exists_chart_for_parameter_fiber u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (eigenvalue_shift_of_pow (height_first_affine_coordinate u) (s 0)).1
  have h1 := (eigenvalue_shift_of_pow (differential_height_data_x (F := F)) (s 1)).1
  have h2 := (eigenvalue_shift_of_pow (height_second_affine_coordinate v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (height_first_affine_coordinate u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (height_second_affine_coordinate v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [chart_transform_monomial, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem etale_chart_of_eval_ne_zero {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : CommonFormallyEtaleHypersurfaceChart 1 N (exists_full_root_presentation G u v) := by
  classical
  have hsum : exists_chart_for_parameter_fiber u v G = ∑ s ∈ G.support, exists_chart_for_parameter_fiber u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have exists_weighted_homogeneous_monic_relation : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : DifferentialHeightData N (exists_chart_for_parameter_fiber u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (DifferentialHeightData N) (fun _ _ => ad_bracket_eigenvalue_add) (weight_zero_1 N) fun s hs => ?_
    rw [← exists_weighted_homogeneous_monic_relation s hs]
    exact differential_height_monomial u v s _
  have hlead : (exists_chart_for_parameter_fiber u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← exists_weighted_homogeneous_monic_relation s hs, top_coeff_chart_transform_monomial]
  have hM : DifferentialHeightData N (exists_full_root_presentation G u v) := differential_height_const_mul _ (MvPolynomial.isHomogeneous_C _ _) hW
  have bounded_field_representation_one : (exists_full_root_presentation G u v).coeff N = 1 := by
    rw [exists_full_root_presentation, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have log_height_nat_cast_le_finrank_mul : (exists_full_root_presentation G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [bounded_field_representation_one]; exact one_ne_zero)
  refine ⟨?_, log_height_nat_cast_le_finrank_mul, fun i hi => ?_⟩
  · show (exists_full_root_presentation G u v).leadingCoeff = 1
    rw [leadingCoeff, log_height_nat_cast_le_finrank_mul, bounded_field_representation_one]
  · rw [one_mul]
    exact hM.2 i hi

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
