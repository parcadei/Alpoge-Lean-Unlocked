module
public import P.ExistsUniformAuxiliaryParameters_M69481
public import P.BoundedMultiplierOfCellBounds_M65344

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace ProjectiveKobayashiChain
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem prime_family_estimate_rescaled_profile {ω : indexed_polynomial_family_parameter_condition} {S l : ℝ} (hS : 1 ≤ S) (h_le_110 : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : profile_scale_condition l e) :
    prime_family_estimate ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold profile_sequence
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold profile_sequence
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold profile_sequence
    simp
  · unfold profile_sequence
    dsimp only
    rw [if_neg (by omega)]
  · unfold profile_sequence
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using h_le_110 P hP⟩

theorem measure_condition_of_log_bound {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G l : ℝ} (hreg : UltrafilterScale ω S G)
    (h_le_110 : ∀ P ∈ ω.S, Real.log P ≤ S) : ultrafilter_size_condition w ω S G l := by
  intro e q q' _ _ B err he hq hq' hlo_172 hB hlo_101 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg (prime_family_estimate_rescaled_profile hS1 h_le_110 he) (by simp; linarith [hreg.1]) hq hq' (fun _ => hlo_172) hB hlo_101 h
  refine base_change_compatibility_mono w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end ProjectiveKobayashiChain
end com_125
