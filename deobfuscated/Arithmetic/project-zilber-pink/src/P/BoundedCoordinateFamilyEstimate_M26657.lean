module
public import P.WeightedFiberComparison_M05796
public import P.PolarConeSmulAdd_M19620
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_coordinate_family_estimate (h : MaskedCoefficientBounds L) {σ : Type} [Fintype σ] {Γ : σ → Type} {AnalyticActionHypotheses : ∀ α, characteristic_locus → Γ α} (hI : joint_observable_condition AnalyticActionHypotheses)
    {x x' : σ → h.W.M.F} (hx : ∀ α, bou_100 (AnalyticActionHypotheses α) (x α) ∧ mem_polar_cone_1 (x α))
    (hx' : ∀ α, bou_100 (AnalyticActionHypotheses α) (x' α) ∧ mem_polar_cone_1 (x' α)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') = ∑ α, matrix_family_bilinear_form (x α) (x' α) ∧
      prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.is_dense_of_hypotheses
  have hcone : ∀ α, BoxCone {y : h.W.M.F | bou_100 (AnalyticActionHypotheses α) y ∧ mem_polar_cone_1 y} := by
    intro α
    refine ⟨⟨fun g _ => pri_109 g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.polar_cone_smul_add.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.polar_cone_smul_add.2.1 y z hm hz'⟩
      rw [smul_box_add, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | bou_100 (AnalyticActionHypotheses α) y ∧ mem_polar_cone_1 y}, mem_polar_cone_1 y ∧ bou_100 (AnalyticActionHypotheses α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : bou_100 (fun _ : characteristic_locus => ()) (0 : h.W.M.F) := fun g _ => pri_109 g
  obtain ⟨-, hd, hip, height_bound_scaled_monomial⟩ := independent_box_cone_estimate (W := h.W) hI (ResidueSums.indep_const_of_loc (Loc.wei_100 hI.1)) hcone hN hx hx' h0 h0
  simp only [box_zero_eq_top, dist_self, bilinear_form_zero_right] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, height_bound_scaled_monomial⟩

end com_125.Field.Quantitative_1
