import P.ResidueEqZeroOfDivisorLe_M72921

section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace ExplicitBounds_1.plane_coordinate_type

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem graded_relative_derivation {x : F} (hx : valuation_tuple_condition k x) : LevelIndexedCoordinateFamily (relative_derivation_at k x) := by
  obtain ⟨ω, hω, -⟩ := functional_eq_finsum_residues hx
  exact hω.iff_exists_bounded_block_data

theorem derivation_dimension_eq {x : F} (hx : valuation_tuple_condition k x) :
    (relative_derivation_at k x).degree = 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 ∧ lie_residual_commutes (relative_derivation_at k x) = prime_matrix_condition_of_siegel_geometry k F :=
  (graded_relative_derivation hx).finrank_adjoin_le_card_of_galois_labels

theorem finrank_power_span {x : F} (hx : valuation_tuple_condition k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) :
    (Module.finrank k (power_span_1 k x n) : ℤ) = (2 * n - 1) * ((prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1) := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, -⟩ := derivation_dimension_eq hx
  have h_loc_5812 := graded_relative_derivation hx ((n : ℤ) • relative_derivation_at k x)
  have hsub : relative_derivation_at k x - (n : ℤ) • relative_derivation_at k x = (1 - (n : ℤ)) • relative_derivation_at k x := by
    rw [sub_smul, one_smul]
  have hneg : (relative_derivation_at k x - (n : ℤ) • relative_derivation_at k x).degree < 0 := by
    rw [hsub, map_zsmul, exists_weighted_homogeneous_monic_relation, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 := by omega
    nlinarith
  have house_zero_2 : lie_residual_commutes (relative_derivation_at k x - (n : ℤ) • relative_derivation_at k x) = 0 := by
    rw [lie_residual_commutes, space_eq_bot_of_negative_degree hneg, finrank_bot]
  rw [house_zero_2, map_zsmul, exists_weighted_homogeneous_monic_relation, smul_eq_mul] at h_loc_5812
  change (lie_residual_commutes ((n : ℤ) • relative_derivation_at k x) : ℤ) = _
  push_cast at h_loc_5812
  linear_combination h_loc_5812

end ExplicitBounds_1.plane_coordinate_type

end

end
