module
public import P.DistResidueMapLe_M30227
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem bounded_coordinate_family_estimate (A : DenseRationalPlaceSystem) {σ : Type} [Fintype σ] {Γ : σ → Type} {AnalyticActionHypotheses : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition AnalyticActionHypotheses)
    {x x' : σ → A.M.F} (hx : ∀ α, bou_100 (AnalyticActionHypotheses α) (x α) ∧ (x α).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hx' : ∀ α, bou_100 (AnalyticActionHypotheses α) (x' α) ∧ (x' α).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') = ∑ α, matrix_family_bilinear_form (x α) (x' α) ∧
      prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, BoxCone {y : A.M.F | bou_100 (AnalyticActionHypotheses α) y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0} := by
    intro α
    refine ⟨⟨fun g _ => pri_109 g, Mri_100.projection_eq_zero_of_galois⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [Mri_100.residue_weight_eq_succ, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_box_add, hy g hg, hz g hg]
      · rw [Mri_100.filtration_sum_projection, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | bou_100 (AnalyticActionHypotheses α) y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0}, mem_polar_cone_1 y ∧ bou_100 (AnalyticActionHypotheses α) y :=
    fun α y hy => ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩
  have h0 : bou_100 (fun _ : characteristic_locus => ()) (0 : A.M.F) := fun g _ => pri_109 g
  obtain ⟨-, hd, hip, height_bound_scaled_monomial⟩ := independent_box_cone_estimate (W := A.toNormalizedMeasureAction) h (ResidueSums.indep_const_of_loc (Loc.wei_100 h.1)) hcone hN hx hx' h0 h0
  simp only [box_zero_eq_top, dist_self, bilinear_form_zero_right] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, height_bound_scaled_monomial⟩

end com_125
