module
public import P.GenericPointDegreeComparison_M58773
public import P.ControlledDifferential_M72641
public import P.ExistsCombinedThetaData_M77173
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.EvenHeightInequalities_M59099
import P.JointComplexityCardBound_M14036
import P.FiltrationEstimateOfIndep_M80739

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

private theorem exists_bounded_column_map : complex_pair_condition.finite_family_condition_3 := by
  intro J PrimeAdicLiftingHypotheses Kg _ _ _ σ η blo_104 hη
  obtain ⟨col, hf, h⟩ := FiniteModularConfigurations.valuation_bound_near_unity (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kg := Kg) blo_104 η
  exact ⟨col, FiniteModularConfigurations.lie_word_functional_mono hf (FiniteModularConfigurations.cubic_product_le_quintic hη), h⟩

theorem finite_family_complexity_estimate (T η : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]
    (blo_104 : card J ≤ 2 ^ (2 * η)) :
    joint_complexity_bound (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card PrimeAdicLiftingHypotheses + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card PrimeAdicLiftingHypotheses + η + 1)) (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Q × Bool × modular_matrix_space η) (J := Fin 3 × modular_matrix_space η) (PrimeAdicLiftingHypotheses := Fin η) (Kv := Kv)) :=
  complex_pair_condition.adic_lifting_complexity_bound exists_bounded_column_map T η Q J PrimeAdicLiftingHypotheses Kv blo_104

theorem joint_complexity_of_power_bound (T N : ℕ) (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (blo_104 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card PrimeAdicLiftingHypotheses + T) ^ 8 ≤ 2 ^ T) :
    joint_complexity_bound (100 * N * (card Kv + (card PrimeAdicLiftingHypotheses + T) ^ 12)) (N * (card PrimeAdicLiftingHypotheses + T) ^ 10) (100 * N * (card Kv + card PrimeAdicLiftingHypotheses + T))
      (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Fin 3) (J := Fin (16 * N)) (PrimeAdicLiftingHypotheses := Fin T) (Kv := Kv)) :=
  complex_pair_condition.joint_complexity_card_bound exists_bounded_column_map T N J PrimeAdicLiftingHypotheses Kv hT blo_104 h1 h2

end
end Ari_102.PolynomialEliminationData
