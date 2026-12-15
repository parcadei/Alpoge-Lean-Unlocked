import P.FinrankNormalClosureLePow_M35401

namespace ind_102

open NumberField IsDedekindDomain Module Real

noncomputable def algebraic_dependence_over_tower (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def height_one_prime_weight {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem schur_entry_recursion : algebraic_dependence_over_tower F = log (discr F).natAbs := by rw [algebraic_dependence_over_tower, Nat.cast_natAbs, Int.cast_abs]

theorem one_le_nat_abs_discr : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem tower_dependence_nonneg : 0 ≤ algebraic_dependence_over_tower F := schur_entry_recursion (F := F) ▸ log_natCast_nonneg _

theorem finite_place_weight_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ height_one_prime_weight v := log_natCast_nonneg _

end ind_102
