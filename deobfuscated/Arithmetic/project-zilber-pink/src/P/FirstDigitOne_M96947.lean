module
public import P.SumFiltrationIncrementsCongr_M91076
public import P.PolynomialExpressionBoundMapOfMonomial_M23163
public import P.FinitePolynomialSystemEstimate_M68863
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ResidueMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime]

def projective_lift_matrix (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem is_unit_projective_lift (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (projective_lift_matrix n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [projective_lift_matrix, Matrix.det_fin_two_of]
  | coe s => simp [projective_lift_matrix, Matrix.det_fin_two_of]

theorem projective_first_row_combination {n : ℕ} (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials (projective_lift_matrix n v 0) ![E₁, E₂] = projective_linear_combination E₁ E₂ v := by
  rw [PrimeMeasureIndependence.two_generator_linear_combination]
  cases v with
  | infty => funext ω; simp [projective_lift_matrix, projective_linear_combination]
  | coe s => funext ω; simp [projective_lift_matrix, projective_linear_combination]

theorem projective_second_row_cases {n : ℕ} (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials (projective_lift_matrix n v 1) ![E₁, E₂] = projective_cases E₁ E₂ v := by
  rw [PrimeMeasureIndependence.two_generator_linear_combination]
  cases v with
  | infty => funext ω; simp [projective_lift_matrix, projective_cases]
  | coe s => funext ω; simp [projective_lift_matrix, projective_cases]

theorem first_digit_one {n : ℕ} (hn : 1 ≤ n) : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [admissible_ray_of_local_bounds, ZMod.val_one]

theorem reduce_val_prime_power {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : admissible_ray_of_local_bounds p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold admissible_ray_of_local_bounds
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem local_ray_zero {n : ℕ} : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [admissible_ray_of_local_bounds]

theorem initial_residue_cast {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : admissible_ray_of_local_bounds p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact reduce_val_prime_power hn s

theorem first_row_digit_eq_projective {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    linear_combination_digit i (projective_lift_matrix n v 0) ![E₁, E₂] = projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_lift_matrix, projective_linear_combination, Fin.sum_univ_two, first_digit_one hn, initial_residue_cast hn, local_ray_zero]
  | coe s => simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_lift_matrix, projective_linear_combination, Fin.sum_univ_two, first_digit_one hn, initial_residue_cast hn, local_ray_zero]

theorem second_row_digit_cases {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    linear_combination_digit i (projective_lift_matrix n v 1) ![E₁, E₂] = projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_lift_matrix, projective_cases, Fin.sum_univ_two, first_digit_one hn, initial_residue_cast hn, local_ray_zero]
  | coe s => simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_lift_matrix, projective_cases, Fin.sum_univ_two, first_digit_one hn, initial_residue_cast hn, local_ray_zero]

end com_125.Cone.ResidueMeasure_2
