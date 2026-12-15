import P.MeasureBoundCondition_M96749

open MeasureTheory
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace number_field_norm_bound_1

theorem step_eq_on_unit_interval {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hl : weighted_atlas_transform.is_bounded_integral_filtration y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem integral_step_on_unit_interval {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hl : weighted_atlas_transform.is_bounded_integral_filtration y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.finrank_adjoin_le_card_of_galois_labels (y.step a) = -A.finrank_adjoin_le_card_of_galois_labels (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [step_eq_on_unit_interval hl l ha], setIntegral_const]
  simp

end number_field_norm_bound_1

theorem number_field_norm_estimate_1 : number_field_norm_bound_1 := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.finrank_adjoin_le_card_of_galois_labels (y.step a) := fun a => neg_nonneg.2 (A.growth_filtration_nonpos (hy.2 a))
  calc -A.finrank_adjoin_le_card_of_galois_labels (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.finrank_adjoin_le_card_of_galois_labels (y.step a) :=
        (number_field_norm_bound_1.integral_step_on_unit_interval hl l).symm
    _ ≤ ∫ a, -A.finrank_adjoin_le_card_of_galois_labels (y.step a) := setIntegral_le_integral (A.integrable_step_of_parity hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [MaskedCoefficientBounds.D, integral_neg]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
