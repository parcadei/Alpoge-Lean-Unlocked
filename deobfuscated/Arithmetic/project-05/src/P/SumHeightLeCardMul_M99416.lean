module
public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

namespace number_field_ideal_class_condition

theorem sum_height_le_card_mul {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ (Fintype.card ζ : ℝ) * H := by
  calc ∑ i, ht (z i) ≤ ∑ _i : ζ, H := Finset.sum_le_sum fun i _ => hz i
    _ = (Fintype.card ζ : ℝ) * H := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end number_field_ideal_class_condition

theorem ideal_class_condition_12 : number_field_ideal_class_condition := by
  intro witt_variable_renaming_of_polynomial_bounds ideal d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ, ?_⟩
  intro F _ _ hd z H _ hz t h_loc_19864
  obtain ⟨I, hI, hden, hnorm, -⟩ := ideal F ζ z
  have hle : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    calc Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := hnorm
      _ ≤ (finrank ℚ F : ℝ) ^ 2 * ((Fintype.card ζ : ℝ) * H) :=
        mul_le_mul_of_nonneg_left (number_field_ideal_class_condition.sum_height_le_card_mul z H hz) (by positivity)
      _ = (d : ℝ) ^ 2 * Fintype.card ζ * H := by rw [hd]; ring
      _ ≤ _ := h_loc_19864
  obtain ⟨u, hu, hu0, hsize⟩ := witt_variable_renaming_of_polynomial_bounds F I hI t hle
  refine ⟨u, hu0, hden u hu, fun v => ?_⟩
  have h := hsize v
  rwa [hd] at h

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
