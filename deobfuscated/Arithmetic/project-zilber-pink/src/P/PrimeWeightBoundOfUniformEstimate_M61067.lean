module

public import P.DenseRationalPlaceSystemCondition_M08952
public import P.BoundedFiltration_M26432
public import P.IndependentSumMatrixEstimate_M99878

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.CoordinateFrameHypotheses
open Ari_102 Filter Topology

def place_system_condition_1 (A : DenseRationalPlaceSystem) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.arithmetic_bounds_of_common_scale

theorem rational_place_image_condition {A : DenseRationalPlaceSystem} {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : place_system_condition_1 A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem place_system_condition_1.represents_ultralimit_scalar_action {A : DenseRationalPlaceSystem} {y : A.M.F} (h : place_system_condition_1 A y) (c : ℝ) :
    place_system_condition_1 A (y.represents_ultralimit_scalar_action c) :=
  fun a => h (a - c)

theorem place_system_condition_1.modular_transition {A : DenseRationalPlaceSystem} {y : A.M.F} (h : place_system_condition_1 A y) (δ θ : ℝ) (hδ : 0 < δ) :
    place_system_condition_1 A (y.modular_transition δ θ hδ) :=
  fun a => h _

theorem place_system_condition_1.prime_weight_bound_of_uniform_estimate {A : DenseRationalPlaceSystem} {y : A.M.F} (h : place_system_condition_1 A y) (R : ℝ≥0) : place_system_condition_1 A (y.prime_weight_bound_of_uniform_estimate R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.arithmetic_bounds_of_common_scale
  split_ifs
  · exact A.top_mem_place_system
  · exact h a
  · exact A.bottom_satisfies_arithmetic_bounds

theorem exists_finite_step_approximation {A : DenseRationalPlaceSystem} (hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1) {y : A.M.F} (h : place_system_condition_1 A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ place_system_condition_1 A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (Mri_100.tendsto_dist_approx_zero (y.modular_transition (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.modular_transition (ε / 2) 0 hδ).prime_weight_bound_of_uniform_estimate n, Mri_100.finite_step_range y 0 hδ n, (h.modular_transition _ _ _).prime_weight_bound_of_uniform_estimate _, ?_⟩
  have h1 : dist y (y.modular_transition (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using Mri_100.dist_discretization_le (θ := 0) hδ y
  calc dist y ((y.modular_transition (ε / 2) 0 hδ).prime_weight_bound_of_uniform_estimate n)
      ≤ dist y (y.modular_transition (ε / 2) 0 hδ) + dist (y.modular_transition (ε / 2) 0 hδ) ((y.modular_transition (ε / 2) 0 hδ).prime_weight_bound_of_uniform_estimate n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end com_125.CoordinateFrameHypotheses
