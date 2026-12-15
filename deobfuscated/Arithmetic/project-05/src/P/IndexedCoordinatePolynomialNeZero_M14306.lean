module
public import P.CoordinateDerivationX_M81607

@[expose] public section

namespace w_arith.V.PolynomialFieldExtensions

open MvPolynomial AbcStatement_1

variable (k : ℕ)

noncomputable def extended_polynomial_variables : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem polynomial_at_zero_eq_one : extended_polynomial_variables k 0 = 1 := by
  simp [extended_polynomial_variables]

@[simp] theorem substitution_cast_succ_eq_var (i : Fin k) : extended_polynomial_variables k i.castSucc.succ = X i := by
  simp [extended_polynomial_variables]

@[simp] theorem last_variable_eq_neg_sum : extended_polynomial_variables k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [extended_polynomial_variables]

theorem sum_coordinate_polynomials_eq_zero : ∑ i, extended_polynomial_variables k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, polynomial_at_zero_eq_one, substitution_cast_succ_eq_var, last_variable_eq_neg_sum]
  ring

theorem coordinate_polynomial_ne_zero (i : Fin (k + 2)) : extended_polynomial_variables k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, last_variable_eq_neg_sum]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [substitution_cast_succ_eq_var]; exact X_ne_zero i

noncomputable def indexed_coordinate_polynomial_2 (i : Fin (k + 2)) : rational_function_field_over_rat k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) (extended_polynomial_variables k i)

theorem indexed_coordinate_polynomial_ne_zero (i : Fin (k + 2)) : indexed_coordinate_polynomial_2 k i ≠ 0 := by
  rw [indexed_coordinate_polynomial_2, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact coordinate_polynomial_ne_zero k i

theorem sum_indexed_coordinate_eq_zero : ∑ i, indexed_coordinate_polynomial_2 k i = 0 := by
  simp only [indexed_coordinate_polynomial_2, ← map_sum, sum_coordinate_polynomials_eq_zero, map_zero]

theorem polynomial_mem_coordinate_adjoin (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) p ∈
      IntermediateField.adjoin ℚ (Set.range (indexed_coordinate_polynomial_2 k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [indexed_coordinate_polynomial_2]

theorem adjoin_indexed_coordinates_eq_top : IntermediateField.adjoin ℚ (Set.range (indexed_coordinate_polynomial_2 k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (polynomial_mem_coordinate_adjoin k p) (polynomial_mem_coordinate_adjoin k q)

noncomputable def prod_coordinate_variables : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem coordinate_form_homogeneous : (prod_coordinate_variables k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [prod_coordinate_variables] using this

noncomputable def coefficient_field_pair : Pair where
  K := rational_function_field_over_rat k
  M := k + 1
  x := indexed_coordinate_polynomial_2 k
  x_zero := by simp [indexed_coordinate_polynomial_2]
  x_ne := indexed_coordinate_polynomial_ne_zero k
  integral_comparison_eq := adjoin_indexed_coordinates_eq_top k
  n := k
  aev_100 := coordinate_derivation_basis k
  r := 1
  g := fun _ => prod_coordinate_variables k
  deg := fun _ => k + 2
  homogeneous := fun _ => coordinate_form_homogeneous k
  proper := ⟨0, by
    simp only [prod_coordinate_variables, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => indexed_coordinate_polynomial_ne_zero k i⟩

end w_arith.V.PolynomialFieldExtensions
