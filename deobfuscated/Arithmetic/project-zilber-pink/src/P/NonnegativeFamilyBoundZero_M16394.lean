module
public import P.RationalUltrascale_M24752
public import P.ConeOfNonnegativeFamily_M90789
public import P.ResidueWeightEqSucc_M71103
public import P.FiltrationSumProjection_M65838
public import P.WeightedFiberEstimateSmul_M14061

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem nonnegative_function_family_bound.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  unfold nonnegative_function_family_bound at *
  obtain ⟨map_tensor_action_1, ⟨Dua_101, h_le_6021⟩, directional_valuation_bounds, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨combine_algebra_blocks, ⟨block_fractional_action, h_loc_7283⟩, norm_bound_operator_action, analytic_action_of_algebraic_data⟩ := hb
  refine ⟨fun m => (map_tensor_action_1 m).add (combine_algebra_blocks m), ⟨Dua_101 + block_fractional_action, fun m μ => add_le_add (h_le_6021 m μ) (h_loc_7283 m μ)⟩,
    fun m μ => add_le_add (directional_valuation_bounds m μ) (norm_bound_operator_action m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [norm_sub_real_le_one_add_im m hm, analytic_action_of_algebraic_data m hm, add_zero]

theorem nonnegative_function_family_bound.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  unfold nonnegative_function_family_bound at *
  obtain ⟨map_tensor_action_1, ⟨Dua_101, h_le_6021⟩, directional_valuation_bounds, norm_sub_real_le_one_add_im⟩ := ha
  refine ⟨fun m => (map_tensor_action_1 m).const_smul t, ⟨t * Dua_101, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * Dua_101
    exact mul_le_mul_of_nonneg_left (h_le_6021 m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (directional_valuation_bounds m μ) (by positivity)
  · show t • a m = 0
    rw [norm_sub_real_le_one_add_im m hm, _root_.smul_zero]

private theorem nonnegative_family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n 0 := by
  unfold nonnegative_function_family_bound
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem nonnegative_family_list_sum {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, nonnegative_function_family_bound n (f i)) :
    nonnegative_function_family_bound n (l.map f).sum := by
  induction l with
  | nil => exact nonnegative_family_bound_zero_1 n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem foldr_zero_eq_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, Ari_102.MetricCone.box_zero_eq_top]

theorem Core.map_foldr_add {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.exi_102 ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.exi_102 (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.relation_at_zero
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.map_pair_add, ih, List.map_cons, List.foldr_cons]

theorem uniform_weight_fold {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, nonnegative_function_family_bound n (f i)) :
    sum_filtration_increments S n (l.map f).sum E = (l.map fun i => sum_filtration_increments S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.sum_filtration_increments_zero_1 S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.add_head_shift S (hl i List.mem_cons_self)
      (nonnegative_family_list_sum f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.cone_finset_sum (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, nonnegative_function_family_bound n (a i)) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    w.con_100 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = prime_power_fiber_scaling_finset_sum s fun i => c i • w.con_100 P n (a i) E := by
  have h_loc_24996 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold FlatUltrafilterModel.con_100
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [h_loc_24996, uniform_weight_fold (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.map_foldr_add]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.sum_filtration_increments_smul (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.map_nnreal_smul]
  · simp only [dif_neg h7, Ari_102.MetricCone.smul_zero_1]
    exact (foldr_zero_eq_zero s.toList).symm

theorem FlatUltrafilterModel.projection_weighted_sum_eq_zero {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (prime_power_fiber_scaling_finset_sum s fun i => c i • y i).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).mul_volume_ball_le_lintegral_of_circle_average = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l
    induction l with
    | nil => intro _; exact zero_filtration_projection
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end com_125
