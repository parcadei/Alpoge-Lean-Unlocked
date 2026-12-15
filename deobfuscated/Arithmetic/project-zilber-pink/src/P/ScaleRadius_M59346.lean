module
public import P.DistResidueMapLe_M30227
public import P.ExistsThresholdForLogBound_M45441
public import P.ScaleRadiusOneIff_M73340

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem scale_radius {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R S : ℝ} (h : scale_radius_condition_1 y δ R) (hRS : R ≤ S) :
    scale_radius_condition_1 y δ S := by
  unfold scale_radius_condition_1 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem filtration_at_zero {L : Type} [CompleteValuedLattice L] {δ : ℝ} (hδ : 0 < δ) : scale_radius_condition_1 (0 : Mri_100 L) δ 0 := by
  unfold scale_radius_condition_1
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [Mri_100.zero_step, Mri_100.zero_step]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [Mri_100.zero_step, if_pos (by norm_num)]
  · rw [Mri_100.zero_step, if_neg (not_le.2 ha)]

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.exists_nearby_bounded_point {x : w.A.M.F} {R B e δ : ℝ} (hx : w.WeightedFiberEstimate x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.type_a_weight_parity_condition y ∧ scale_radius_condition_1 y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_loc_21451⟩ := hy₀.modular_transition w.exists_bihomogeneous_coordinates hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_loc_21451⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold scale_radius_condition_1
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem FlatUltrafilterModel.height_add_le_sum_with_log_error {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (exists_map_of_commuting_action : w.A.type_a_weight_parity_condition y)
    (finite_of_separating_valuations : w.A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ S) (hz : scale_radius_condition_1 z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.homogeneous_gradient_estimate P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) ^ 2 ≤ 8 * S * w.A.homogeneous_gradient_estimate P y z := by
  refine ⟨?_, ?_, fun P => (SubspaceDegree.gradient_square_bound w.d hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P).1⟩
  · have h := SubspaceDegree.local_divisor_weight_add_le w.d (DenseRationalPlaceSystem.LocalDivisorSpaces.triv w.A) w.exists_bihomogeneous_coordinates.box hδ hS exists_map_of_commuting_action finite_of_separating_valuations hy hz
    simpa only [SubspaceDegree.log_triv_eq_degree] using h
  · intro s
    have height_bound_scaled_monomial := w.exists_bihomogeneous_coordinates.box y z δ S hδ hS exists_map_of_commuting_action finite_of_separating_valuations hy hz
    have hsum := SubspaceDegree.summable_log_prime_weights w.d hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz
    have hD := SubspaceDegree.degree_nonneg_of_rank_zero w.d (exists_map_of_commuting_action.box finite_of_separating_valuations)
    have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.homogeneous_gradient_estimate P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.homogeneous_gradient_estimate P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (exh_100 P) (DenseRationalPlaceSystem.scale_expression_nonneg P y z))
    have h2 : ∑ P ∈ s, w.A.homogeneous_gradient_estimate P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.homogeneous_gradient_estimate P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold SubspaceDegree.profile_distance at height_bound_scaled_monomial
    linarith

end com_125
