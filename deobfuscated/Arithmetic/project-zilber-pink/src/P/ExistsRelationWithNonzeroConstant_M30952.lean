module

public import P.NormalizedMomentBounds_M23576
public import P.BoundedMultiplierOfCellBounds_M26407
public import P.ExistsUniformAdjointResidualBound_M84161

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (filtration_integrability_condition mat_100 bounded_multiplier_of_cell_bounds filtration_level_condition_bounded_filtration_map)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

section smooth_action_condition_1
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
def int_109 {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  finite_point_modification p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end smooth_action_condition_1

def polynomial_bound_by_sixth_power : Fin 3 → ℕ := ![0, 2, 3]
def nonnegative_scale_1 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def nonnegative_scale_3 (η l : ℝ) : ℝ≥0 := (specialize_at_vanishing_parameter η l).toNNReal
def scale_tolerance (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def homogeneous_gluing_base_change {m : ℕ} (E₁ E₂ : characteristic_locus → ZMod m) (s : ℤ) : characteristic_locus → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def cone_interpolate {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure Tow_100 (W : prime_measure_space_2 p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (characteristic_locus → ZMod (p ^ n)) → W.M.F
  q : ℕ → (characteristic_locus → ZMod (p ^ n)) → W.M.F
  f : ℕ → (characteristic_locus → ZMod (p ^ n)) → W.M.F
  residue_sum_zero_index : ∀ E, siegel_uniformization_1 E → G 0 E = 0
  equivariant_filtration_of_le : ∀ j ≤ n, EquivariantFiltrationAssignment (G j)
  le_refl_1 : ∀ j ≤ n, Le (G j) (G j)
  neg_invariant : ∀ j ≤ n, ∀ E, siegel_uniformization_1 E → G j (fun ω => -E ω) = G j E
  congr_mod_prime_pow : ∀ j ≤ n, ∀ E E', siegel_uniformization_1 E → siegel_uniformization_1 E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  g_mono_of_inseparable_residue_comparison : ∀ j ≤ n, Le (G j) (witt_lift_matrix_condition W)
  norm_sq_and_integrability : ∀ j ≤ n, ∀ E, siegel_uniformization_1 E → isi_100 (G j E) ^ 2 = j * det_scaled_evaluations_eq_smul η ∧ filtration_integrability_condition (G j E)
  equivariant_intermediate_filtration : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, EquivariantFiltrationAssignment fun E => cone_interpolate α (G j E) (G (j + 1) E)
  weighted_le_smul_uniform : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => cone_interpolate α (G j E) (G (j + 1) E)) (witt_lift_matrix_condition W)
  interpolation_sq_bound : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, siegel_uniformization_1 E → filtration_integrability_condition (cone_interpolate α (G j E) (G (j + 1) E)) ∧
    isi_100 (cone_interpolate α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * det_scaled_evaluations_eq_smul η ∧
    dist (cone_interpolate α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * det_scaled_evaluations_eq_smul η
  transfer_eq : ∀ j < n, EquivariantFiltrationAssignment (q j)
  conjugate_diagonal_quadratic_le : ∀ j < n, Le (q j) fun E => nonnegative_scale_3 η lam • witt_lift_matrix_condition W E
  prime_measure_identity : ∀ j < n, ∀ E, siegel_uniformization_1 E → isi_100 (q j E) ≤ 2 * lam * √(n + 1)
  filtration_assignment_equivariant : ∀ j < n, EquivariantFiltrationAssignment (f j)
  valuation_eval_le_one : ∀ j < n, Le (f j) (witt_lift_matrix_condition W)
  measure_identity : ∀ j < n, ∀ E, siegel_uniformization_1 E → isi_100 (f j E) ^ 2 = Real.log p + j * det_scaled_evaluations_eq_smul η
  integrable_weighted_sum : ∀ j < n, ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) → filtration_integrability_condition (q j E₁ ⊞₂ nonnegative_scale_3 η lam • G j E₂)
  congruence_of_prime_dvd_sub : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), siegel_uniformization_1 (exi_114 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ nonnegative_scale_3 η lam • G j E₂ = q j (homogeneous_gluing_base_change E₁ E₂ s') ⊞₂ nonnegative_scale_3 η lam • G j E₂
  reduction_comparison_of_cases : ∀ j < n, ∀ (r : (characteristic_locus → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ lam.toNNReal • G j E₂
    let u := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6
    mem_polar_cone_1 u ∧ mat_100 W (nonnegative_scale_1 η lam) u = q j (homogeneous_gluing_base_change E₁ E₂ 6) ⊞₂ nonnegative_scale_3 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : characteristic_locus → Δ) (y : Fin 3 → W.M.F), Indep (exi_114 E₁ E₂) Z → (∀ v, bou_100 Z (y v)) →
      int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6
  scaled_mem_polar_cone : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, siegel_uniformization_1 E →
    mem_polar_cone_1 (bounded_multiplier_of_cell_bounds W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (bounded_multiplier_of_cell_bounds W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤
      lam ^ 2 / ρ
  uniform_scale_estimate_1 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', siegel_uniformization_1 (exi_114 E E') →
    filtration_level_condition_bounded_filtration_map E (lam.toNNReal • witt_lift_matrix_condition W (homogeneous_gluing_base_change E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  homogeneous_elimination_estimate_2 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (det_scaled_evaluations_eq_smul η) / k ≤ α → α ≤ 1 →
    siegel_uniformization_1 (exi_114 E₁ E₂) →
    let x := fun v : Fin k =>
      scale_tolerance η lam • (cone_interpolate α (G j (homogeneous_gluing_base_change E₁ E₂ (c v))) (G (j + 1) (homogeneous_gluing_base_change E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * isi_100 (x v)) ^ 2 - isi_100 (int_109 p c x s) ^ 2 ≤ 2 * k * lo η lam * (specialize_at_vanishing_parameter η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * scale_tolerance η lam)⁻¹ • int_109 p c x s)
      (cone_interpolate (α - 1 / k) (G j (homogeneous_gluing_base_change E₁ E₂ s)) (G (j + 1) (homogeneous_gluing_base_change E₁ E₂ s)) ⊞₂
        cone_interpolate (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * det_scaled_evaluations_eq_smul η) / k
  dist_interpolate_le_2 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → siegel_uniformization_1 (exi_114 E₁ E₂) →
    dist (int_109 p c (fun v => q j (homogeneous_gluing_base_change E₁ E₂ (c v)) ⊞₂ nonnegative_scale_3 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ nonnegative_scale_3 η lam • G j E₂)) ≤ 7 * lam * √(det_scaled_evaluations_eq_smul η)

def Tow_100.EquivariantPeriodMap {W : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ} (T : Tow_100 W n lam η) (j : ℕ) (α : ℝ)
    (E : characteristic_locus → ZMod (p ^ n)) : W.M.F := cone_interpolate α (T.G j E) (T.G (j + 1) E)

structure EquivariantResidueModel (OrbitChartFamily : prime_measure_space_2 p) (n : ℕ) (lam η : ℝ) where
  W : prime_measure_space_2 p
  [dense : W.IsDense]
  φ : W.M.toint_102.Hom OrbitChartFamily.M.toint_102
  eta_100 : ∀ S : W.M.Sub Unit, Fin_101.eta_100 (M := OrbitChartFamily.M) (φ.app Unit S) = Fin_101.eta_100 S
  map_smul_residue : ∀ (g : residue_coordinate_space) (y : W.M.F), Fin_101.map_mem_cone_of_maps_generators φ eta_100 (g • y) = g • Fin_101.map_mem_cone_of_maps_generators φ eta_100 y
  map_eq_orbit_chart : ∀ x : configuration_space prime_measure_index, x.EventualResidueModel → Fin_101.map_mem_cone_of_maps_generators φ eta_100 (W.F x) = OrbitChartFamily.F x
  T : Tow_100 W n lam η
attribute [instance] EquivariantResidueModel.dense
def EquivariantResidueModel.exi_102 {OrbitChartFamily : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ} (S : EquivariantResidueModel OrbitChartFamily n lam η) (y : S.W.M.F) : OrbitChartFamily.M.F :=
  Fin_101.map_mem_cone_of_maps_generators S.φ S.eta_100 y

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
