import P.PrimeFieldCondition_M77375
import P.DetComplexityBound_M94200
import P.ArithmeticValuationConditionHolds_M06449
import P.LeExpandedBoundOfLevelLe_M09462

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.Pol_101
open Matrix PolynomialMethods PolynomialMethods.AckermannBounds_1

theorem inverse_entries_dependent (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : ContainsSpecialLinear_1 R) (c : n ≤ R) (h : ∀ i j, is_dependent_over_set R (P i j)) :
    is_dependent_over_set (A 9 R) P.det⁻¹ ∧ ∀ i j, is_dependent_over_set (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[12] R) P.det := PolynomialMethods.K.BoundedLieFiltration.det_complexity_bound t c' h
  have hadj : ∀ i j, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine PolynomialMethods.K.BoundedLieFiltration.det_complexity_bound t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using exists_int_eq_coordinate (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using exists_int_eq_coordinate (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : exists_uniform_valuation_bound_of_is_algebraic^[16] R ≤ A 9 R := (special_linear_small_rank b).trans (valuation_bound_mono_3 (by norm_num) R)
  have up' : exists_uniform_valuation_bound_of_is_algebraic^[12] R ≤ A 9 R := (iterate_le_iterate_of_le (by norm_num) R).trans up
  refine ⟨PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 (PolynomialMethods.K.ValuedSubfields_1.dependent_inv hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := dependent_mul (PolynomialMethods.K.ValuedSubfields_1.dependent_inv hd) (hadj i j) (t.trans (le_iterate_bounded_step 12 R))
  rw [← Function.iterate_add_apply] at m
  exact PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 m up

theorem finite_matrix_criterion_4 : matrix_dependence_condition := fun R n P b c h => inverse_entries_dependent R n P b c h

end PolynomialMethods.ArithmeticPolynomial_4.Pol_101
