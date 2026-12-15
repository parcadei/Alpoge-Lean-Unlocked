module
public import P.RestrictionEstimateOfLocalBounds_M01098
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open MvPolynomial w_arith.PolynomialMeasure_10.CoreHypotheses

namespace quotient_dimension_bound

def ternary_auxiliary_polynomial (m : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (m : ℚ)

def chart_coordinate_permutation (c : Fin 3) : Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 2, 1], ![0, 1, 2]] c

def dependent (c : Fin 3) (x₀ : Fin 3 → ℤ) : Fin 9 → MvPolynomial (Fin 3) ℚ :=
  let y : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => X (chart_coordinate_permutation c i)
  ![y 0 - C (x₀ 0 : ℚ), y 1 - C (x₀ 1 : ℚ), y 2 - C (x₀ 2 : ℚ), y 0 + 1, y 1 + 1, y 2 + 1,
    y 0 - C (x₀ 0 : ℚ) + 1, y 1 - C (x₀ 1 : ℚ) + 1, y 2 - C (x₀ 2 : ℚ) + 1]

theorem rename_initial_polynomial (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (rational_quadruple m x₀ j)) X) (chart_polynomials c 0)) =
      (rename (Fin.castAdd 9) (ternary_auxiliary_polynomial m) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> simp [chart_polynomials, projective_coordinate_variables, ternary_auxiliary_polynomial, rational_quadruple] <;> ring!

theorem rename_chart_polynomial (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (j : Fin 9) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (rational_quadruple m x₀ j)) X) (chart_polynomials c j.succ)) =
      (X (Fin.natAdd 3 j) - rename (Fin.castAdd 9) (dependent c x₀ j) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> fin_cases j <;> simp [chart_polynomials, projective_coordinate_variables, dependent, chart_coordinate_permutation, rational_quadruple] <;> ring!

theorem rename_sum_eq_nested_rename (H : MvPolynomial (Fin 2) ℚ) :
    rename (fun a => finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin 10)) H =
      (rename (Fin.castAdd 9) (rename (Fin.castAdd 1) H) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  rw [rename_rename]
  congr 1

theorem dependent_point_mem_graph_intersection (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ) :
    Ideal.span (specialized_polynomial_system (chart_polynomials c) (rational_quadruple m x₀) H) =
      graph_ideal (Ideal.span {ternary_auxiliary_polynomial m} ⊔ Ideal.span {rename (Fin.castAdd 1) H}) (dependent c x₀) := by
  unfold graph_ideal
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, rename_sum_eq_nested_rename]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · induction i using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [rename_initial_polynomial]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      | succ j =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [rename_chart_polynomial]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)) (Ideal.span_le.mpr ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← rename_initial_polynomial c m x₀]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← rename_sum_eq_nested_rename]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← rename_chart_polynomial c m x₀ j]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩)

def shift_variable_index : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 2)).trans (finSuccEquiv ℚ 2)

theorem split_last_constant (q : ℚ) : shift_variable_index (C q) = Polynomial.C (C q) := by
  have h := shift_variable_index.commutes q
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h

theorem swap_variable_apply (i : Fin 3) : shift_variable_index (X i) = finSuccEquiv ℚ 2 (X (Equiv.swap 0 2 i)) := by
  rw [shift_variable_index, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]

theorem split_last_sphere_polynomial (m : ℕ) : shift_variable_index (ternary_auxiliary_polynomial m) =
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ)) := by
  have h0 : shift_variable_index (X 0) = Polynomial.C (X 1) := by
    rw [swap_variable_apply, Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have h1 : shift_variable_index (X 1) = Polynomial.C (X 0) := by
    rw [swap_variable_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
      finSuccEquiv_X_succ]
  have h2 : shift_variable_index (X 2) = Polynomial.X := by
    rw [swap_variable_apply, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  rw [ternary_auxiliary_polynomial, map_sub, map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, split_last_constant]
  simp only [map_sub, map_add, map_pow]
  ring

theorem rename_eq_constant_swap (H : MvPolynomial (Fin 2) ℚ) :
    shift_variable_index (rename (Fin.castAdd 1) H) = Polynomial.C (rename (Equiv.swap 0 1) H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, split_last_constant]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.C_add]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp, map_mul, rename_X, Polynomial.C_mul, swap_variable_apply]
    congr 1
    match i with
    | 0 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 0) = Fin.succ 1 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_left]
    | 1 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 1) = Fin.succ 0 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_right]

theorem rename_not_mem_graph_ideal (m : ℕ) (H : MvPolynomial (Fin 2) ℚ) (hH : H ≠ 0) :
    rename (Fin.castAdd 1) H ∉ Ideal.span {ternary_auxiliary_polynomial m} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  have h := map_dvd shift_variable_index hdvd
  rw [split_last_sphere_polynomial, rename_eq_constant_swap] at h
  have eva_108 : Polynomial.C (rename (Equiv.swap (0 : Fin 2) 1) H) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, map_eq_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)]
    exact hH
  have exists_weighted_homogeneous_monic_relation := Polynomial.natDegree_le_of_dvd h eva_108
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at exists_weighted_homogeneous_monic_relation
  omega

theorem graph_polynomial_irreducible (m : ℕ) : Irreducible (ternary_auxiliary_polynomial m) := by
  refine (MulEquiv.irreducible_iff shift_variable_index).mp ?_
  rw [split_last_sphere_polynomial]
  have hmonic := Polynomial.monic_X_pow_add_C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ) : MvPolynomial (Fin 2) ℚ) two_ne_zero
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [Polynomial.natDegree_X_pow_add_C])
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have h := congrArg (MvPolynomial.eval ![(m : ℚ) + 1, 0]) hr
  simp only [map_add, map_sub, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (MvPolynomial.eval ![(m : ℚ) + 1, 0] r), (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]

end quotient_dimension_bound

open quotient_dimension_bound in
theorem quotient_dimension_of_graph (drop : polynomial_dimension_condition) (exists_quotient_derivation_det : mv_polynomial_dimension_bound) (graph : polynomial_krull_dimension_condition) : quotient_dimension_bound := by
  intro c m x₀ H hH
  obtain ⟨hprime, hdim⟩ := exists_quotient_derivation_det 3 (ternary_auxiliary_polynomial m) (graph_polynomial_irreducible m)
  have h_loc_11894 := drop 3 _ _ hprime (by rw [hdim]; norm_num) (rename_not_mem_graph_ideal m H hH)
  rw [dependent_point_mem_graph_intersection]
  exact (graph 3 9 _ (dependent c x₀)).2.trans_le h_loc_11894

end w_arith.PolynomialMeasure_10.subspace_bound_condition
