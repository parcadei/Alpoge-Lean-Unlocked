import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436
import P.WeightedSeriesTerm_M01456
import P.GammaFactorRealComplexDecomposition_M59294

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem archimedean_place_count_formula {K : Type} [Field K] [NumberField K] (c : IdealCharacterData K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.ideal_character_series s * c.ideal_character_series_1 s) s =
      Core.weighted_series_term_1 0 (nrRealPlaces K - c.real_places.card + nrComplexPlaces K)
        (c.real_places.card + nrComplexPlaces K) 1 s - LSeries c.ideal_character_coefficient s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have bounded_relation_complexity_comp : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have h_diff_57 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (bounded_relation_complexity_comp h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have h_loc_24996 : (fun s => c.ideal_character_series s * c.ideal_character_series_1 s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.real_places.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.real_places.card + nrComplexPlaces K)) * c.ideal_character_series_1 s := by
    funext z
    rw [gamma_factor_real_complex_decomposition]
  rw [h_loc_24996]
  have n746359 := pow_ne_zero (nrRealPlaces K - c.real_places.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have power_bounds_of_rank_le := pow_ne_zero (c.real_places.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (bounded_relation_complexity_comp h0).pow (nrRealPlaces K - c.real_places.card + nrComplexPlaces K)
  have h_le_1636 := h_diff_57.pow (c.real_places.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.real_places.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.real_places.card + nrComplexPlaces K))
      (g := c.ideal_character_series_1) s (mul_ne_zero n746359 power_bounds_of_rank_le) (IdealCharacterData.ideal_character_series_ne_zero_1 c hs) (dA.mul h_le_1636)
      (IdealCharacterData.differentiable_at_ideal_character_series c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.real_places.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.real_places.card + nrComplexPlaces K))
      s n746359 power_bounds_of_rank_le dA h_le_1636, logDeriv_fun_pow (bounded_relation_complexity_comp h0), logDeriv_fun_pow h_diff_57]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.ideal_character_series_1 s = -LSeries c.ideal_character_coefficient s := by
    rw [logDeriv_apply, ← IdealCharacterData.neg_log_deriv_eq_lseries c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.weighted_series_term_1, sub_eq_add_neg]

end

end is_admissible_shift
end Deduction_1
