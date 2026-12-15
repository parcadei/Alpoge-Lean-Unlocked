module
public import P.DataReindexShift_M26028
import P.MapLeOfEntrywiseLe_M90125
import P.StepEqSumShiftedSteps_M36741
import P.GaloisWeightSupportBound_M46227

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}

theorem estimate_single_depth_ge (D : Data_1 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : FixedPairDecomposition M) :
    D.exi_107.polynomial_measure_constant c / ξ ≤ c.estimate_of_single_depth_weight g (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) :=
  NumberFieldGenerationBounds.estimate_single_depth_ge (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem matrix_reduction_of_auxiliary_bounds (hM : M.paired_integrals_eq_diagonal = 1) (D : Data_1 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.uniform_polynomial_criterion (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : is_bounded_integral_filtration z' R') : let x := (D.exi_113 (-g 0 1, g 0 0)).exists_maximal_ideal_of_valuation
    isi_100 x ^ 2 / ξ - dist z'.exists_maximal_ideal_of_valuation (ξ⁻¹ • x) * isi_100 x ≤
      (D.h hM).matrix_action_weight g z' R' - z'.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  intro x
  have hlo_133 : D.exi_107.exi_113 (matrix_coordinate_pair g) = D.exi_113 (-g 0 1, g 0 0) := D.fiber_value_eq_of_criterion hoff
  have h_loc_21451 : (D.exi_107.exi_113 (matrix_coordinate_pair g)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average := D.projection_weight_eq_sum_1 hoff.1
  have key := NumberFieldGenerationBounds.valuation_projection_bound_1 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [FixedPairDecomposition.estimate_eq_of_bounded_filtration hg _ hz, h_loc_21451, hlo_133] at key
  change _ ≤ D.exi_107.matrix_action_weight g z' R' - _
  linarith
theorem finite_fiber_lattice_pair (Λ : ThresholdIndexedPath K) (D D' : Data_1 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.exi_107.exi_113 p = (Λ.q : ℝ≥0) • D.exi_107.exi_113 (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.residue_field_map_factorization_1] using
    NumberFieldGenerationBounds.projective_value_pow (NumberFieldGenerationBounds.backward_orbit_matrix_condition Λ) D D' (fun v a => (hg v a).trans (Λ.residue_field_map_factorization_1 _)) hz hp
theorem frobenius_scaling_of_pow_mem_subring (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data_1 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.exi_107.exi_113 p = ((P : ℝ≥0) ^ i) • D.exi_107.exi_113 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [NumberFieldGenerationBounds.projective_value_pow (NumberFieldGenerationBounds.prime_power_matrix_condition (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end weighted_atlas_transform
end Ari_102
