import Mathlib
import P.AnalyticIndexList_M55075
import P.AnalyticComplexityBound_M58891

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.CoefficientValuation_1

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.M residue_matrix_condition_6.M.ModularMatrixPolynomials

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.M residue_matrix_condition_6.M.ModularMatrixPolynomials

theorem ternary_matrix_vanishes (p r c : Fin 3) : V ℚ p (ternary_matrix ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, raising_derivation_var, weight_derivation_var, lowering_derivation_var]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, raising_derivation_var, weight_derivation_var, lowering_derivation_var]
  have h2 : V ℚ p (2 : analytic_parameter_space_1 ℚ) = 0 := valuation_bound_mapped_linear_sum ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [ternary_matrix, ternary_matrix_1, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz, hl, ha, h2]

theorem vertical_derivation_iterated_connection_zero (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (iterated_connection_matrix j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases parabolic_automorphism_and_mul_inv : m = c
    · subst parabolic_automorphism_and_mul_inv; simp [iterated_connection_matrix]
    · simp [iterated_connection_matrix, parabolic_automorphism_and_mul_inv]
  | succ j ih =>
    intro p m c
    simp only [iterated_connection_matrix, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, vector_field_derivation_commutator, ih, ternary_matrix_vanishes, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem factorial_smul_iterate_succ (b : analytic_parameter_space_1 ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : analytic_parameter_space_1 ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : analytic_parameter_space_1 ℚ) + 1) = algebraMap ℚ (analytic_parameter_space_1 ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.M

section G
variable {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

theorem matrix_derivation_mul_1 (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map exists_continuous_polynomial_divided_difference = A.map exists_continuous_polynomial_divided_difference * B + A * B.map exists_continuous_polynomial_divided_difference := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem iterated_derivation_vanishing (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n : Fin 3 → K) (WeightedIrreducibilityBounds : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n * WeightedIrreducibilityBounds) i 2 = derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l n)) i)
    (h0 : ∀ r, WeightedIrreducibilityBounds r 0 = ![0, 1, 0] r) (h1 : ∀ r, WeightedIrreducibilityBounds r 1 = ![0, 0, 1] r) :
    (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n).map exists_continuous_polynomial_divided_difference - exists_continuous_polynomial_divided_difference l • (parameter_matrix_3 l * derivation_matrix_1 exists_continuous_polynomial_divided_difference l n) = derivation_matrix_1 exists_continuous_polynomial_divided_difference l n * WeightedIrreducibilityBounds := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, derivation_matrix_1, derivation_triple, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, derivation_matrix_1, derivation_triple, Matrix.mulVec, dotProduct]
  · show _ = (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n * WeightedIrreducibilityBounds) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, derivation_matrix_1, derivation_triple, Matrix.mulVec, dotProduct]

end G


end residue_matrix_condition_6.M.CoefficientValuation_1

namespace residue_matrix_condition_6.M

open MvPolynomial residue_matrix_condition_6.M.CoefficientValuation_1

theorem finite_polynomial_condition_8 : number_field_valuation_condition_105 := by
  intro k j
  ext m c
  simp [residue_matrix_condition_6.M.CoefficientValuation_1.vertical_derivation_iterated_connection_zero]

theorem number_field_valuation_condition_92 : local_number_field_bound := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [transform_power_series, coordinate_power_series_1, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [factorial_smul_iterate_succ b j, mul_comm]
  · simp only [coordinate_power_series_1, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [factorial_smul_iterate_succ b j, mul_comm]

theorem field_algebra_condition_15 : global_valuation_condition_18 := by
  intro exists_integral_lift_of_integer K _ _ _ exists_continuous_polynomial_divided_difference l l' n n' dif_105 hyp
  set NormalizedWeightCoordinates := derivation_matrix_1 exists_continuous_polynomial_divided_difference l n with h_loc_4948
  set h_loc_15930 := derivation_matrix_1 exists_continuous_polynomial_divided_difference l' n' with h_arg_4215
  set v := derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l n))
  have hU : IsUnit NormalizedWeightCoordinates.det := isUnit_iff_ne_zero.mpr dif_105
  let WeightedIrreducibilityBounds : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (NormalizedWeightCoordinates⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, WeightedIrreducibilityBounds r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, WeightedIrreducibilityBounds r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * WeightedIrreducibilityBounds) i 2 = (A.mulVec (NormalizedWeightCoordinates⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, WeightedIrreducibilityBounds]
  have hT : NormalizedWeightCoordinates.map exists_continuous_polynomial_divided_difference - exists_continuous_polynomial_divided_difference l • (parameter_matrix_3 l * NormalizedWeightCoordinates) = NormalizedWeightCoordinates * WeightedIrreducibilityBounds := by
    apply iterated_derivation_vanishing exists_continuous_polynomial_divided_difference l n WeightedIrreducibilityBounds _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : h_loc_15930.map exists_continuous_polynomial_divided_difference - exists_continuous_polynomial_divided_difference l' • (parameter_matrix_3 l' * h_loc_15930) = h_loc_15930 * WeightedIrreducibilityBounds := by
    apply iterated_derivation_vanishing exists_continuous_polynomial_divided_difference l' n' WeightedIrreducibilityBounds _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := h_loc_15930 * NormalizedWeightCoordinates⁻¹
  have hPN : Ps * NormalizedWeightCoordinates = h_loc_15930 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map exists_continuous_polynomial_divided_difference * NormalizedWeightCoordinates = (exists_continuous_polynomial_divided_difference l' • (parameter_matrix_3 l' * Ps) - exists_continuous_polynomial_divided_difference l • (Ps * parameter_matrix_3 l)) * NormalizedWeightCoordinates := by
    have e1 := matrix_derivation_mul_1 exists_continuous_polynomial_divided_difference Ps NormalizedWeightCoordinates
    rw [hPN] at e1
    have e2 : h_loc_15930.map exists_continuous_polynomial_divided_difference = exists_continuous_polynomial_divided_difference l' • (parameter_matrix_3 l' * h_loc_15930) + h_loc_15930 * WeightedIrreducibilityBounds := by rw [← hT']; abel
    have spe_100 : NormalizedWeightCoordinates.map exists_continuous_polynomial_divided_difference = exists_continuous_polynomial_divided_difference l • (parameter_matrix_3 l * NormalizedWeightCoordinates) + NormalizedWeightCoordinates * WeightedIrreducibilityBounds := by rw [← hT]; abel
    rw [spe_100, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps NormalizedWeightCoordinates WeightedIrreducibilityBounds, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (parameter_matrix_3 l') Ps NormalizedWeightCoordinates, hPN,
      Matrix.mul_assoc Ps (parameter_matrix_3 l) NormalizedWeightCoordinates]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * NormalizedWeightCoordinates⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end residue_matrix_condition_6.M
