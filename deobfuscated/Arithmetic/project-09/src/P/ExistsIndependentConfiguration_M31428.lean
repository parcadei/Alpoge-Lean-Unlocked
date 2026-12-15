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

theorem exists_independent_configuration {𝓛 : FiniteAdditiveEncoding} {P : IndexedFrame} {k nR coordinate_not_mem G q₀ u x : ℕ} {linear_independence_field_intersection : Bool → ℕ} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData}
    {f : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData} (h : finite_lattice_configuration P k P.σ nR coordinate_not_mem G q₀ u linear_independence_field_intersection E
      fun w : 𝓛.PadicComplexValuation × modular_matrix_space 𝓛.T' → BoundedLatticePairs (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : linear_independence_field_intersection false ≤ card 𝓛.fin_200) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : coordinate_not_mem ≤ G * (𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.EvenHeightInequalities ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (abv_100 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction + (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h_loc_9582 : x ≤ 2 ^ 𝓛.T) :
    ∃ IntegralFieldRealization : AdmissibleIndexSplitting 𝓛 x, ∀ L : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, (∀ y, LieSupportProjector 0 P.i₀ (L y)) → ∑ y, isi_100 P.DifferentialGeneratingSystem.D (L y) ≤ 2 ^ P.c →
      congruent_at_prime (2 * k / 2 ^ P.DifferentialGeneratingSystem.s) (local_derivation_defect_le P.DifferentialGeneratingSystem.H P.i₀ (∑ y, L y * f y))
        (local_derivation_defect_le P.DifferentialGeneratingSystem.H (P.i₀ + k) (∑ y, L y * ∑ κ, algebraic_independent_of_adjoin_eq_top (IntegralFieldRealization.good κ) * (IntegralFieldRealization.exists_bounded_multiplicities κ).val E (𝓛.indexed_lattice_pair y))) := by
  obtain ⟨R, FiniteComparisonData, _, _, scaled_pair_sum, V, h_loc_15886, hR, h_le_1198, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.complex_parameter_condition_1 * (u + card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := square_corner_polynomial_order_condition.hilbert_growth_and_card_bound hA
  obtain ⟨h_loc_21562, hN, rat_norm_inv_two_le_one, hk⟩ := square_corner_polynomial_order_condition.exists_dyadic_parameters hA1 (by omega) (h7.trans h_loc_9582)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨bounded_weighted_family_estimate, c0, c1⟩ := square_corner_polynomial_order_condition.exists_normalized_weighted_family (FiniteComparisonData := FiniteComparisonData) (CompatibleLevelOperators := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨separating_coordinates_smul, tg, hF, hc, hw⟩ := hS false 𝓛.fin_200 _ _ (square_corner_polynomial_order_condition.option_function_embedding (square_corner_polynomial_order_condition.generated_algebra_equiv 𝓛)) bounded_weighted_family_estimate (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (square_corner_polynomial_order_condition.option_embedding_none _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ modular_matrix_space 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let PairedRepresentationBounds := fun κ : modular_matrix_space 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ dedekind_bound_1.Num_100 P.σ scaled_pair_sum fun r => κ (e r)
  obtain ⟨exists_bounded_multiplicities, p1, p2⟩ := square_corner_polynomial_order_condition.tag_representation_count (PairedRepresentationBounds := PairedRepresentationBounds) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.exists_polynomial_lift_with_support e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV h_loc_21562
    (by rw [Fintype.card_fin]; omega) h4
  have submodule_size_bound : card (modular_matrix_space 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have projection_eq_of_bracket_eq_zero := p2.residue_basis_lifts_of_injective_matrix (Mie_100.lie_word_functional_of_index_bounds e (w := 2 * 𝓛.T + 1) P.σ h_loc_15886.1 (by rw [submodule_size_bound, pow_succ]; omega))
  refine ⟨⟨fun κ => PairedRepresentationBounds fun p => κ p.1 p.2, fun κ => exists_bounded_multiplicities fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    projection_eq_of_bracket_eq_zero.le ?_ fun _ => rfl⟩, fun L l1 exists_square_decomposition_of_quartic => ?_⟩
  · refine (square_corner_polynomial_order_condition.complexity_sum_le_pow (by omega) (by omega) ?_ (hV.card_extended_indices_le (by omega))).trans hx
    rw [submodule_size_bound, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert square_corner_polynomial_order_condition.finite_matrix_family_bound h_loc_15886 hQ e L l1 exists_square_decomposition_of_quartic using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = algebraic_independent_of_adjoin_eq_top (PairedRepresentationBounds κ) * (exists_bounded_multiplicities κ).val E _
    by_cases g : PairedRepresentationBounds κ
    · rw [(p1 κ g).2]
    · rw [indicator_eq_zero_of_not g, zero_mul, zero_mul]

end
end Ari_102.PolynomialEliminationData
