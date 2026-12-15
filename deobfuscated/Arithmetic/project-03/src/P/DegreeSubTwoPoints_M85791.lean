module
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem degree_sub_two_points {D : Isr_100 k F} (hD : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + 1 ≤ D.degree) (P Q : PadicComplexValuation k F) :
    (lie_residual_commutes (D - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate Q) : ℤ) = lie_residual_commutes D - 2 := by
  obtain ⟨ω, W, hW⟩ := exists_prescribed_valuation_values (k := k) (F := F)
  have hC := hW.iff_exists_bounded_block_data
  have h_le_1 := hC.finrank_adjoin_le_card_of_galois_labels.1
  have key : ∀ E : Isr_100 k F, 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < E.degree →
      (lie_residual_commutes E : ℤ) + prime_matrix_condition_of_siegel_geometry k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : lie_residual_commutes (W - E) = 0 := by
      rw [lie_residual_commutes, space_eq_bot_of_negative_degree (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (field_range_le_of_ratios_generate P : Isr_100 k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (field_range_le_of_ratios_generate Q : Isr_100 k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end IntermediateFieldArithmetic
