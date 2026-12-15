import P.IndependentResidueFamily_M00897
import P.ExistsUniformValuationBoundOfIsAlgebra_M65082
set_option autoImplicit false
open UniformPoints_1.W Fintype in
theorem UniformPoints_1.ValuationBasis.V.primrec_homogeneous_vanishing_bound (pow : UniformBounds_1.differential_span_height_comparison) : UniformPoints_1.V.modular_matrix_hypothesis_1 := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => has_normalized_inverse_data.mono (j := 4) (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.resolution_step_of_smooth .measure_singleton_eq_zero)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_valuation_comparison_family ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := UniformPoints_1.ValuationBasis.V.valuation_extension_specialization pow h_loc_11233 exists_valuation_comparison_family.fg tb exists_valuation_comparison_family.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, exists_valuation_comparison_family.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι exists_uniform_valuation_bound_of_is_algebraic).1, (b I A L ι exists_uniform_valuation_bound_of_is_algebraic).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
