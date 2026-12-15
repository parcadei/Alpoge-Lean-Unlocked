module
public import P.FinsetSumMemCone_M52545
public import P.WeightedFiberComparison_M05796
public import P.WeightedFiberEstimate_M51880
public import P.PolarConeSmulAdd_M19620
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.FinsetSumCharacterCongr_M94857
import P.LieRepresentationOfAdjointGeneration_M09290
import P.MatrixBoundsOfEntrywiseApprox_M79006
import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k}

namespace GaloisOrbit_5

theorem bounded_polar_box_cone {Γ' : Type} (Z : characteristic_locus → Γ') : BoxCone {x : h.W.M.F | bou_100 Z x ∧ mem_polar_cone_1 x} := by
  refine ⟨⟨ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z, ?_⟩, fun c x hx => ⟨ModularMeasure_3.bounded_and_zero_smul hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨ModularMeasure_3.exists_uniform_witt_bound_1 hx.1 hy.1, h.toExt.polar_cone_smul_add.2.1 x y hx.2 hy.2⟩⟩
  exact (mem_polar_cone_iff_pairing_eq_zero (0 : h.W.M.F)).2 (by simpa using (h.toExt.kernel_projector_properties 0 0 0 1).2.2.1)

theorem dist_sum_sq_eq_sum_dist_sq (hX : joint_observable_condition h_loc_24608) {x x' : κ → h.W.M.F} (hx : ∀ k, bou_100 (h_loc_24608 k) (x k) ∧ mem_polar_cone_1 (x k))
    (hx' : ∀ k, bou_100 (h_loc_24608 k) (x' k) ∧ mem_polar_cone_1 (x' k)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.is_dense_of_hypotheses
  obtain ⟨-, hd, -, hb⟩ := independent_box_cone_estimate (W := h.W) (Z' := fun _ : characteristic_locus => ()) hX
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hX.1)) (fun k => bounded_polar_box_cone h (h_loc_24608 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)
  exact ⟨by simpa using hd, hb⟩

end GaloisOrbit_5

open GaloisOrbit_5

theorem sum_character_add (hX : joint_observable_condition h_loc_24608) (a b : κ → h.W.M.F) (ha : ∀ k, bou_100 (h_loc_24608 k) (a k) ∧ mem_polar_cone_1 (a k))
    (hb : ∀ k, bou_100 (h_loc_24608 k) (b k) ∧ mem_polar_cone_1 (b k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b = prime_power_fiber_scaling_finset_sum Finset.univ fun k => a k ⊞₂ b k := by
  exact (dist_sum_sq_eq_sum_dist_sq h hX ha hb).2

theorem dist_sum_sq_eq_sum (hX : joint_observable_condition h_loc_24608) (x x' : κ → h.W.M.F) (hx : ∀ k, bou_100 (h_loc_24608 k) (x k) ∧ mem_polar_cone_1 (x k))
    (hx' : ∀ k, bou_100 (h_loc_24608 k) (x' k) ∧ mem_polar_cone_1 (x' k)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_sum_sq_eq_sum_dist_sq h hX hx hx').1

theorem sum_character_eq_joint_condition {Δ : κ → Type} {V : ∀ k, characteristic_locus → Δ k} (hV : joint_observable_condition V) (hL : ∀ k, Loc (V k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => witt_lift_matrix_condition h.W (V k)) = witt_lift_matrix_condition h.W (fun ω k => V k ω) := by
  rw [← first_iterate_eq_joint_value h.W hV hL]
  simp [exists_iterate_close_to_constant]

end com_125.Field.Quantitative_1
