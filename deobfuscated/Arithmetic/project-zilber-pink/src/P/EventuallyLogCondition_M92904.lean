module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsThresholdForLogBound_M24021
public import P.ExistsFiniteCongruenceRepresentatives_M49982
public import P.EmbeddingComparisonOfLocalBounds_M73990
public import P.ExistsAdjointOrbitApproximation_M56202
public import P.PairingSingletonEqIntegral_M10549

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem eventually_log_condition_1 : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.uniform_scale_condition extension_set_of_finset := by
  obtain ⟨C, hC⟩ := GaloisAction_3.exists_disjoint_prime_bound h
  refine ⟨C, fun extension_set_of_finset extension_size_le => ?_⟩
  intro S₀ R B κ δ J I' h_loc_5334 h_loc_2841 blo_104 hB h_loc_8792 hR hB0 hκ h_le_1469 hδ h_loc_10344
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have h_le_7763 : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have h_loc_12057 : scale_radius_condition_1 S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := h_loc_2841
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨Adj_101, ⟨h_arg_14486, h_arg_4089, K, hK, hKI⟩, h_arg_1721, h_arg_35, stable_subspace_of_commuting_span⟩ :=
    GaloisAction_3.exists_adjoint_orbit_approximation
      {u : h.W.M.F | h.type_a_weight_parity_condition u ∧ scale_radius_condition_1 u δ (R + 1) ∧ ∃ K : Finset prime_measure_index, PrimeLocalAnalysis.supported_on_variables K u ∧ Disjoint K I'}
      h.height_1 (fun u hu => h.lie_word_height_nonneg hu.1) ⟨h_loc_5334, h_loc_12057, J, blo_104, h_loc_8792.symm⟩ hB hs
  refine ⟨Adj_101, h_arg_14486, h_arg_4089, ⟨K, hK, hKI⟩, ?_, h_arg_1721, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist Adj_101 S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := Adj_101) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC Adj_101 R ((B + 3) / κ) δ K I' h_arg_14486 h_arg_4089 hK hKI hR h_le_7763 hδ (hinv ▸ h_loc_10344)
      (fun u hu1 hu2 hu3 => stable_subspace_of_commuting_span u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right extension_size_le hl
    nlinarith

end MaskedCoefficientBounds

end com_125.Field
