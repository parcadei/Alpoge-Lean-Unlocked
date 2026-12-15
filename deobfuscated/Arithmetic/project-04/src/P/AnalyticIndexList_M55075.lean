import Mathlib
import P.IntegralMatrixWitness_M45796
import P.SmoothHomogeneousPresentation_M77948
import P.DifferentialGeneratingSystem_M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M

open MvPolynomial residue_matrix_condition_6.E residue_matrix_condition_6.G

noncomputable section

def number_field_valuation_condition_105 : Prop := ∀ (k : Fin 3) (j : ℕ), (iterated_connection_matrix j).map (V ℚ k) = 0

def local_number_field_bound : Prop := ∀ b : analytic_parameter_space_1 ℚ,
  transform_power_series (D ℚ) (coordinate_power_series_1 b) = PowerSeries.derivative (R := analytic_parameter_space_1 ℚ) (coordinate_power_series_1 b) ∧
    PowerSeries.derivative (R := analytic_parameter_space_1 ℚ) (coordinate_power_series_1 b) = coordinate_power_series_1 (D ℚ b)

def global_valuation_condition_18 : Prop :=
  ∀ (exists_integral_lift_of_integer K : Type) [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K] (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l l' : K)
    (n n' : Fin 3 → K), (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n).det ≠ 0 →
    (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n).det • derivation_triple exists_continuous_polynomial_divided_difference l' (derivation_triple exists_continuous_polynomial_divided_difference l' (derivation_triple exists_continuous_polynomial_divided_difference l' n')) =
      (derivation_matrix_1 exists_continuous_polynomial_divided_difference l' n').mulVec ((derivation_matrix_1 exists_continuous_polynomial_divided_difference l n).adjugate.mulVec (derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l (derivation_triple exists_continuous_polynomial_divided_difference l n)))) →
    (derivation_matrix_1 exists_continuous_polynomial_divided_difference l' n' * (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n)⁻¹).map exists_continuous_polynomial_divided_difference =
      exists_continuous_polynomial_divided_difference l' • (parameter_matrix_3 l' * (derivation_matrix_1 exists_continuous_polynomial_divided_difference l' n' * (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n)⁻¹)) -
        exists_continuous_polynomial_divided_difference l • ((derivation_matrix_1 exists_continuous_polynomial_divided_difference l' n' * (derivation_matrix_1 exists_continuous_polynomial_divided_difference l n)⁻¹) * parameter_matrix_3 l)

def number_field_valuation_condition_35 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (real_regularity_at ℤ) ≠ 0 → ∃! n : Fin 3 → K, IsUltrametricSeminorm d y n

def cyclotomic_coordinates_mem_differential_system : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]
    (η : Fin 10 → CyclotomicBaseField) (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (i : Fin 10),
    1024 ≤ δ → coordinate_polynomial_relations x z δ ξ lam mu m → cyclotomic_coordinate_condition z δ ξ m η → eva_110 z lam m η ≠ 0 →
    i.val < z → derivation_coordinate_condition z η d i →
      (∀ n : Fin 3 → CyclotomicBaseField, IsUltrametricSeminorm d (cyclotomic_coordinate_map lam η) n → ∀ k, n k ∈ DifferentialGeneratingSystem z δ lam m η 1) ∧
        ∀ n' : Fin 3 → CyclotomicBaseField, IsUltrametricSeminorm d (cyclotomic_coordinate_vector lam η) n' → ∀ k, n' k ∈ DifferentialGeneratingSystem z δ lam m η 1

def analytic_index_list_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Num_100 y → Num_100 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m →
    ∀ (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField),
    cyclotomic_coordinate_condition z δ ξ m η → aeval (cyclotomic_coordinate_map lam η) (tendsto_inv_pow_at_top_zero ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (cyclotomic_coordinate_map lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → IsUltrametricSeminorm (d i) (cyclotomic_coordinate_map lam η) 0) →
      residue_matrix_condition_6.Core.IntegralMatrixWitness y (δ ^ 14)

def valued_number_field_extension_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Num_100 y → Num_100 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m →
    ∀ (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField),
    cyclotomic_coordinate_condition z δ ξ m η → aeval (cyclotomic_coordinate_map lam η) (tendsto_inv_pow_at_top_zero ℤ) = 0 ∧ aeval (cyclotomic_coordinate_vector lam η) (tendsto_inv_pow_at_top_zero ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (cyclotomic_coordinate_map lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → CyclotomicBaseField,
    IsUltrametricSeminorm (d i) (cyclotomic_coordinate_map lam η) n → IsUltrametricSeminorm (d i) (cyclotomic_coordinate_vector lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π →
    0 < nu (cyclotomic_polynomial_value lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (weighted_auxiliary_polynomial (valuation_degree_cutoff δ) i')) / ((valuation_degree_cutoff δ).factorial : CyclotomicBaseField)) ≤
          (((valuation_degree_cutoff δ : ℕ) : ℤ) : WithTop ℤ)

end

end residue_matrix_condition_6.M
