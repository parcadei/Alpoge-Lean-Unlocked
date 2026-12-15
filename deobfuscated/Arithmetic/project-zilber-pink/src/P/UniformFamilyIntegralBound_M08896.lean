module
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.UniformizationRowSum_M01645
public import P.LocalMeanSquareBound_M94726

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem core_map_finset_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp [c.relation_at_zero]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.map_pair_add, ih]

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem integral_span_estimate (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n a E = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n a fun o α => E α o) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt Cone.homogeneous_mem_span_of_degree_gt
  rw [core_map_finset_sum]
  congr 1
  funext α
  simp only [FlatUltrafilterModel.con_100, dif_pos hP]

theorem projection_coloring_eq_zero_1 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 fun o α => E α o) : (w.homogeneous_mem_span_of_degree_gt P n a E).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [integral_span_estimate w P hP, ((w.core P).transfer_preserves_invariants _).2]
  exact mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average ((Cone.equivariant_of_nonnegative_bounds (w.sys P hP) ha).preserved_under_nonneg_shift _ hE)

theorem uniform_family_integral_bound {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 fun o α => E α o) :
    isi_100 (w.homogeneous_mem_span_of_degree_gt P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [integral_span_estimate w P hP, ((w.core P).preserves_pairing_and_invariant _ 0).2]
  exact Cone.uniform_family_integral_bound (w.sys P hP) ha h hE

theorem cone_even_moment_bound {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.homogeneous_mem_span_of_degree_gt P n a E).exists_computable_theta_level ∧
      ∫ t, t ^ (2 * k) ∂(w.homogeneous_mem_span_of_degree_gt P n a E).exists_computable_theta_level ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * isi_100 (w.homogeneous_mem_span_of_degree_gt P n a E) ^ (2 * k) := by
  rw [integral_span_estimate w P hP, ((w.core P).transfer_preserves_invariants _).1, ((w.core P).preserves_pairing_and_invariant _ 0).2]
  exact Cone.even_moment_double_factorial_bound (w.sys P hP) ha hE k

theorem witness_update_of_weight_le {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.homogeneous_mem_span_of_degree_gt P n a E := by
  rw [integral_span_estimate w P hP, integral_span_estimate w P hP, ← Cone.witness_update_of_weight_le (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem squared_distance_eq_sum {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    dist (w.homogeneous_mem_span_of_degree_gt P n a E) (w.homogeneous_mem_span_of_degree_gt P n b E) ^ 2 = ∑ α, Cone.subspace_comparison (P : ℕ) n (a α) (b α) := by
  rw [integral_span_estimate w P hP, integral_span_estimate w P hP, (w.core P).coordinate_map_isometry.dist_eq]
  exact Cone.squared_distance_eq_sum (w.sys P hP) ha hb hE
end FlatUltrafilterModel

end com_125
