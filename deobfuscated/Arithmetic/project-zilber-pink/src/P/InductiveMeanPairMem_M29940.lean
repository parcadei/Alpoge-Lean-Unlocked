module

public import P.ProjMem_M64211
import P.SumBoolFunctionsCons_M58648
import P.InductiveMeanSucc_M86073
import P.CurveDistanceMeasureCondition_M14695

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem sum_dist_sq_antipodes_le_edges (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 :=
  cube_functional_le x
theorem dist_mean_fixed_projection {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (inductive_mean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) :=
  fixed_projection_distance_bound y n
theorem dist_proj_sq_le_1 {K : Set X} (h : NonemptyClosedConvexSet K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (proj_mem_and_sub_mem h y).2 (proj K u) (proj_mem h u)
  have h_loc_13741 := exists_hermitian_quadratic_potential u y (proj K u) (proj K y)
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa [dist_comm] using (lipschitz_with_proj h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
theorem dist_proj_inter_sq_le {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : ConvexProjectionFamily K) (y : X)
    (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have hb := h.proj_mem S T (proj (K T) y) (proj_mem (h.cc T) y)
  have h1 := dist_proj_le (h.cc (S ∩ T)) y hb
  have h2 := dist_proj_sq_le_1 (h.cc S) y (proj (K T) y)
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2
theorem two_point_test_measure_condition {γ : ℝ≥0 → X} {c : ℝ} (h : curve_growth_condition_1 γ c) : real_function_measure_condition (modular_matrix_entry γ) :=
  h.matrix_entry_measure_of_curve_growth
theorem dist_inductive_mean_le {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (inductive_mean x n) (inductive_mean y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [inductive_mean_succ, inductive_mean_succ]
    have hm := reciprocal_in_unit_interval n
    refine (dist_geodesic_le _ _ _ _ hm).trans ?_
    have a := ih fun i hi => h i (by omega)
    have b := h (n + 1) le_rfl
    nlinarith [hm.1, hm.2]
theorem inductive_mean_pair_mem {K : Set X} (hK : admissible_measure_set K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    inductive_mean x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [inductive_mean_succ]
    exact hK _ (ih fun i hi => h i (by omega)) _ (h (n + 1) le_rfl) _ (reciprocal_in_unit_interval n)
theorem isometry_inductive_mean {Y : Type*} [MetricSpace Y] [Had_100 Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (inductive_mean x n) = inductive_mean (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inductive_mean_succ, inductive_mean_succ, map_geodesic hf _ _ (reciprocal_in_unit_interval n), ih]
theorem inductive_mean_dist_sq_le {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (inductive_mean x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (inductive_mean x i) (x (i + 1)) ^ 2) :
    dist (inductive_mean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [inductive_mean] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    have hD := ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)
    have hs := interpolation_dist_sq_le_1 (reciprocal_in_unit_interval n) (h n (by omega))
    have hu := pow_le_pow_left₀ dist_nonneg (hr (n + 1) le_rfl) 2
    rw [inductive_mean_succ]
    have := quadratic_decay_step n hD (hs.trans (by gcongr))
    simpa using this
end Had_100

end Ari_102
