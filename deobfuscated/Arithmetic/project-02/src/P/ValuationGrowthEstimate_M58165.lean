module
public import P.BoundedDegreeRamificationEstimate_M09764

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module

theorem valuation_growth_estimate : nonarchimedean_valuation_growth_condition := by
  intro G G' blo_104 g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, exh_100⟩ := nonarchimedean_valuation_growth_condition.bounded_degree_ramification_estimate (F := F) V hV
  obtain ⟨hg, h_le_6811, hT⟩ := nonarchimedean_valuation_growth_condition.degree_cost_le_iterate blo_104 (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at exh_100
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := exh_100
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_6811) hDF)
    _ = _ := by ring

end Corollaries_1.LogCotangent_1
