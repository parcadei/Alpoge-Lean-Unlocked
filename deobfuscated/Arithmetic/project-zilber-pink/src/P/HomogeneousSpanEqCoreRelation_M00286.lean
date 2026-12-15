module
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.UniformizationRowSum_M01645
public import P.LocalMeanSquareBound_M94726
public import P.ConeOfNonnegativeFamily_M90789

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

private theorem map_character_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp [c.relation_at_zero]
  | cons x l ih => simp [c.map_pair_add, ih]

private theorem character_sum_eq_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : prime_power_fiber_scaling_finset_sum s u = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem homogeneous_span_eq_core_relation (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n a E = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n a fun o α => E α o) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt Cone.homogeneous_mem_span_of_degree_gt
  rw [map_character_sum]
  congr 1
  funext α
  simp [FlatUltrafilterModel.con_100, hP]

theorem weighted_construction_add {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n (a + b) E = w.homogeneous_mem_span_of_degree_gt P n a E ⊞₂ w.homogeneous_mem_span_of_degree_gt P n b E := by
  rw [homogeneous_span_eq_core_relation w P hP, homogeneous_span_eq_core_relation w P hP, homogeneous_span_eq_core_relation w P hP, Cone.weighted_construction_add (w.sys P hP) ha hb hE,
    Core.map_pair_add]

theorem weighted_span_nnreal_smul {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) (t : ℝ≥0)
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n (t • a) E = t • w.homogeneous_mem_span_of_degree_gt P n a E := by
  rw [homogeneous_span_eq_core_relation w P hP, homogeneous_span_eq_core_relation w P hP, Cone.weighted_span_nnreal_smul (w.sys P hP) ha t hE, Core.map_nnreal_smul]

theorem cone_bound_zero {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [homogeneous_span_eq_core_relation w P hP]
  have h0 : Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.homogeneous_mem_span_of_degree_gt
    exact character_sum_eq_zero _ fun α => Cone.sum_filtration_increments_zero_1 (w.sys P hP) ((joint_iff_marginals_and_independence.1 hE).1 α)
  rw [h0, Core.relation_at_zero]

theorem residue_reindex_bound_1 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) (g : residue_coordinate_space)
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    g • w.homogeneous_mem_span_of_degree_gt P n a E = w.homogeneous_mem_span_of_degree_gt P n a fun α => prime_power_lift_condition_reindex g (E α) := by
  rw [homogeneous_span_eq_core_relation w P hP, homogeneous_span_eq_core_relation w P hP, ← Core.map_smul_residue]
  congr 1
  exact (Cone.equivariant_of_nonnegative_bounds (w.sys P hP) ha).eqv g _ hE

theorem sum_type_family_decomposition {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α))
    {E : σ ⊕ τ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    w.homogeneous_mem_span_of_degree_gt P n a E = w.homogeneous_mem_span_of_degree_gt P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.homogeneous_mem_span_of_degree_gt P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [homogeneous_span_eq_core_relation w P hP, homogeneous_span_eq_core_relation w P hP, homogeneous_span_eq_core_relation w P hP, Cone.sum_type_family_decomposition (w.sys P hP) ha hE,
    Core.map_pair_add]

end FlatUltrafilterModel

end com_125
