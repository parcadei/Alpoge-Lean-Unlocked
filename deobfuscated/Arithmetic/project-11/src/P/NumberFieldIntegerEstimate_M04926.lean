import P.PrimeDegreeCondition_M47634
import P.IdealRepPowEqSpan_M99130

section

noncomputable section
open NumberField Module CountingFields_1

namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition

theorem number_field_integer_estimate : auxiliary_bound_statement := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (NumberFieldIdeals_1.ArithmeticModel.adic_power_class_reduction.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using NumberFieldIdeals_1.ArithmeticModel.adic_power_class_reduction.derivative_transcendental_generator_ne_zero l c,
        NumberFieldIdeals_1.ArithmeticModel.adic_power_class_reduction.class_generator_valuation_condition _ l c⟩)
    (fun i j h => NumberFieldIdeals_1.ArithmeticModel.adic_power_class_reduction.class_eq_of_generators_mod_powers l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
