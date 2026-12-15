module

public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.DifferentialMembershipIff_M13608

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


theorem exists_independent_configuration {𝓛 : FiniteAdditiveEncoding} {P : IndexedFrame} {k nR coordinate_not_mem G q₀ u x : ℕ} {linear_independence_field_intersection : Bool → ℕ}
    {E : (𝓛.differential_family_bound → F) → DifferentialHeightData}
    {f : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData} (h : finite_lattice_configuration P k P.σ nR coordinate_not_mem G q₀ u linear_independence_field_intersection E
      fun w : 𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' → BoundedLatticePairs (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : linear_independence_field_intersection false ≤ card 𝓛.fin_200) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : coordinate_not_mem ≤ G * (𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.EvenHeightInequalities ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (abv_100 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h_loc_9582 : x ≤ 2 ^ 𝓛.T) :
    ∃ IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x, ∀ L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, (∀ y, LieSupportProjector 0 P.i₀ (L y)) →
      ∑ y, isi_100 P.DifferentialGeneratingSystem.D (L y) ≤ 2 ^ P.c →
      congruent_at_prime (2 * k / 2 ^ P.DifferentialGeneratingSystem.s) (local_derivation_defect_le P.DifferentialGeneratingSystem.H P.i₀ (∑ y, L y * f y))
        (local_derivation_defect_le P.DifferentialGeneratingSystem.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, algebraic_independent_of_adjoin_eq_top (IntegralFieldRealization.good κ) * (IntegralFieldRealization.exists_bounded_multiplicities κ).val E (𝓛.indexed_lattice_pair y))) := by
  obtain ⟨R, FiniteComparisonData, _, _, scaled_pair_sum, V, hR, h_loc_5131, h_loc_13634, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, h_le_4685⟩ := square_corner_polynomial_order_condition.hilbert_growth_and_card_bound hA.symm
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := square_corner_polynomial_order_condition.exists_dyadic_parameters hA1 (by omega) (h7.trans h_loc_9582)
  have pre_100 : card (modular_matrix_space 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨bounded_weighted_family_estimate, c0, c1⟩ := square_corner_polynomial_order_condition.exists_normalized_weighted_family (FiniteComparisonData := FiniteComparisonData) (CompatibleLevelOperators := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨separating_coordinates_smul, tg, hF, hc, hw⟩ := hS false _ _ _ (square_corner_polynomial_order_condition.option_function_embedding (square_corner_polynomial_order_condition.generated_algebra_equiv 𝓛)) bounded_weighted_family_estimate _ q _
    (square_corner_polynomial_order_condition.option_embedding_none _) c0 h1 h_le_4685 (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ modular_matrix_space 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [pre_100]; omega)
  obtain ⟨exists_bounded_multiplicities, h_loc_2816, pairing_neg_left⟩ := square_corner_polynomial_order_condition.tag_representation_count
    (PairedRepresentationBounds := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ dedekind_bound_1.Num_100 P.σ scaled_pair_sum fun r => κ (e r))
    c0 c1 (hF.exists_polynomial_lift_with_support fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (modular_matrix_space 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [pre_100]; omega : card (modular_matrix_space 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => exists_bounded_multiplicities (Function.uncurry κ), fun κ hκ => (h_loc_2816 _ hκ).1,
    (pairing_neg_left.residue_basis_lifts_of_injective_matrix (Mie_100.lie_word_functional_of_index_bounds e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [pre_100, pow_succ]; omega))).le
      ((square_corner_polynomial_order_condition.complexity_sum_le_pow (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.card_extended_indices_le (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert square_corner_polynomial_order_condition.finite_matrix_family_bound hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, algebraic_independent_of_adjoin_eq_top]
  split_ifs with hκ
  · rw [(h_loc_2816 κ hκ).2]
  · simp

end
end Ari_102.PolynomialEliminationData
