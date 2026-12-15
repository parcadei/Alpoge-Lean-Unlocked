module
public import P.BivariateLift_M08967

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField IsDedekindDomain

namespace integral_fraction_condition

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_norm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem finite_place_polynomial_weight_nonneg (g : (𝓞 F)[X]) (x : F) : 0 ≤ polynomial_local_size g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => log_abs_norm_nonneg v) (Nat.cast_nonneg _)

theorem number_field_log_bound_nonneg : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
  unfold w_arith.translated_modular_norm.number_field_log_bound
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem exists_ratio_of_linear_combinations (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end integral_fraction_condition

theorem integral_fraction_criterion : integral_fraction_condition := fun _ _ _ =>
  ⟨integral_fraction_condition.finite_place_polynomial_weight_nonneg, integral_fraction_condition.number_field_log_bound_nonneg, integral_fraction_condition.exists_ratio_of_linear_combinations⟩

end w_arith.FinitePolynomialEstimates
