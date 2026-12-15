import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M

open MvPolynomial

noncomputable section

def ternary_matrix_1 {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def ternary_matrix : Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 k) := ternary_matrix_1 (weierstrass_index_1 k) (weierstrass_coordinate_data k)

def V : Fin 3 → Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k) := ![e k, h k, admissible_weight_valuation_bound_1 k]

def triple_index_map_2 : Fin 3 → Fin 5 := ![2, 3, 4]

def analytic_parameter_matrix : Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 k) := Matrix.of fun m i => V k m (X (triple_index_map_2 i))

end Ring

def transform_power_series (δ : Derivation ℚ (analytic_parameter_space_1 ℚ) (analytic_parameter_space_1 ℚ)) (u : PowerSeries (analytic_parameter_space_1 ℚ)) : PowerSeries (analytic_parameter_space_1 ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def coordinate_power_series_1 (b : analytic_parameter_space_1 ℚ) : PowerSeries (analytic_parameter_space_1 ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def iterated_connection_matrix : ℕ → Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 ℚ)
  | 0 => 1
  | j + 1 => (iterated_connection_matrix j).map (D ℚ) + iterated_connection_matrix j * ternary_matrix ℚ

def subspace_weight : Matrix (Fin 3) (Fin 3) (PowerSeries (analytic_parameter_space_1 ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • iterated_connection_matrix j m k

def analytic_independence_hypothesis : Prop := ∀ (k : Type) [CommRing k] (b : analytic_parameter_space_1 k), D k (e k b) - e k (D k b) = weierstrass_coordinate_data k * h k b

def lifted_coordinate_equivariance_up_to_scalar : Prop := ∀ (k : Type) [CommRing k] (b : analytic_parameter_space_1 k),
  D k (h k b) - h k (D k b) = -2 * weierstrass_index_1 k * e k b + 2 * weierstrass_coordinate_data k * admissible_weight_valuation_bound_1 k b

def rational_coordinates_det_ne_zero : Prop := ∀ (k : Type) [CommRing k] (b : analytic_parameter_space_1 k), D k (admissible_weight_valuation_bound_1 k b) - admissible_weight_valuation_bound_1 k (D k b) = -(weierstrass_index_1 k * h k b)

def analytic_span_condition_2 : Prop := ∀ (k : Type) [CommRing k], (analytic_parameter_matrix k).det = 24 * real_regularity_at k

def lifted_coordinate_det_and_transformation : Prop := ∀ (k : Type) [CommRing k], D k (tendsto_inv_pow_at_top_zero k) = -2 * weierstrass_index_1 k * (2 * weierstrass_coordinates k - 1) * tendsto_inv_pow_at_top_zero k

def intermediate_field_polynomial_condition_77 : Prop :=
  subspace_weight.map (PowerSeries.derivative (R := analytic_parameter_space_1 ℚ)) =
    subspace_weight.map (transform_power_series (D ℚ)) + subspace_weight * (ternary_matrix ℚ).map (PowerSeries.C (R := analytic_parameter_space_1 ℚ))

def intermediate_field_polynomial_bound_2 : Prop := subspace_weight.map (PowerSeries.derivative (R := analytic_parameter_space_1 ℚ)) = (ternary_matrix ℚ).map coordinate_power_series_1 * subspace_weight

def field_generation_condition_4 : Prop := ∀ (k : Fin 3) (b : analytic_parameter_space_1 ℚ),
  transform_power_series (V ℚ k) (coordinate_power_series_1 b) = ∑ m : Fin 3, subspace_weight m k * coordinate_power_series_1 (V ℚ m b)

def field_relation_condition_2 : Prop :=
  PowerSeries.coeff 0 (subspace_weight 0 2) = 0 ∧ PowerSeries.coeff 1 (subspace_weight 0 2) = 0 ∧
    PowerSeries.coeff 2 (subspace_weight 0 2) = weierstrass_index_1 ℚ ^ 2

def FreeGradedGenerators : Prop := analytic_independence_hypothesis ∧ lifted_coordinate_equivariance_up_to_scalar ∧ rational_coordinates_det_ne_zero ∧ analytic_span_condition_2 ∧ lifted_coordinate_det_and_transformation ∧ intermediate_field_polynomial_condition_77 ∧ intermediate_field_polynomial_bound_2 ∧ field_generation_condition_4 ∧ field_relation_condition_2

section SmoothHomogeneousPresentation

variable {exists_integral_lift_of_integer K : Type*} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

def parameter_matrix_3 (l : K) : Matrix (Fin 3) (Fin 3) K := ternary_matrix_1 (residue_matrix_condition_6.a l) (1 / 2)

def SmoothHomogeneousPresentation (s : K) (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) : Prop :=
  Transcendental exists_integral_lift_of_integer s ∧ Module.Finite (IntermediateField.adjoin exists_integral_lift_of_integer {s}) K ∧
    exists_continuous_polynomial_divided_difference l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def derivation_triple (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => exists_continuous_polynomial_divided_difference (n i) - exists_continuous_polynomial_divided_difference l * Matrix.mulVec (parameter_matrix_3 l) n i

def derivation_matrix_1 (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, derivation_triple exists_continuous_polynomial_divided_difference l n, derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l n)] : Fin 3 → Fin 3 → K) j i

def IsUltrametricSeminorm (d : Derivation exists_integral_lift_of_integer K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (triple_index_map_2 i)) =
    d (y 0) * aeval y (D ℤ (X (triple_index_map_2 i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (triple_index_map_2 i)))

end SmoothHomogeneousPresentation

def lie_word_functionals : Prop :=
  ∀ (exists_integral_lift_of_integer K : Type) [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]
    (s : K) (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l l' : K), SmoothHomogeneousPresentation s exists_continuous_polynomial_divided_difference l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map exists_continuous_polynomial_divided_difference = exists_continuous_polynomial_divided_difference l' • (parameter_matrix_3 l' * Ψ) - exists_continuous_polynomial_divided_difference l • (Ψ * parameter_matrix_3 l) → Ψ 0 2 = 0

def lie_word_functional_list : Prop :=
  ∀ (exists_integral_lift_of_integer K : Type) [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]
    (s : K) (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K), SmoothHomogeneousPresentation s exists_continuous_polynomial_divided_difference l →
    ∀ n : Fin 3 → K, n ≠ 0 → (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n).det ≠ 0

end

end residue_matrix_condition_6.M
