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

theorem exists_bounded_column_map (J PrimeAdicLiftingHypotheses Kg : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg] (σ η : ℕ) (blo_104 : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J × Fin η → F,
      Mie_100 (10 ^ 12 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 5) col ∧ ∀ c, lifting_coefficient_condition (fun j k => c (j, .inl k)) →
        (∀ i j, compatible_rows (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, operator_family_lipschitz_bound, h⟩ := FiniteModularConfigurations.valuation_bound_near_unity (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kg := Kg) blo_104 η
  ⟨col, FiniteModularConfigurations.lie_word_functional_mono operator_family_lipschitz_bound (FiniteModularConfigurations.cubic_product_le_quintic hη), h⟩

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
