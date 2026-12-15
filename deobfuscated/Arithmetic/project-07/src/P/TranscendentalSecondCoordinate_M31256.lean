module

public import P.ProjectivePointDetNeZero_M24947
public import P.IntegralBoundLeOne_M09622

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.AverageEstimates
open MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem one_point_factor_ne_zero (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem algebraic_independence_coefficient_bound_nonneg_1 (𝔟 : weighted_atlas_transform.SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : 0 ≤ 𝔟.coefficient_bound_of_algebraic_independence := by
  refine le_ciSup_of_le h 0 ?_
  have top : Fin_101.eta_100 (⊤ : M.Sub (Fin 0)) = 0 := by simp [Fin_101.rank_top_eq_card]
  have := Fin_101.subspace_measure_strict_mono.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem fixed_pair_coefficient_bound_nonneg (c : weighted_atlas_transform.FixedPairDecomposition M) : 0 ≤ c.coefficient_bound_of_algebraic_independence := integral_nonneg fun a => algebraic_independence_coefficient_bound_nonneg_1 _ (c.deg a)

theorem bounded_integral_filtration_zero : weighted_atlas_transform.is_bounded_integral_filtration (0 : M.F) 0 := by
  refine ⟨fun a => ?_, Mri_100.const_step_eq_top (by norm_num), Mri_100.const_step_eq_bot_of_lt (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [Mri_100.zero_step, h₀]

variable [Infinite K] (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem fiber_valuation_power_bound (D : weighted_atlas_transform.Data_1 M k) : D.PolynomialGrowthFiltration (D.h hM) = (D.h hM).polynomial_measure_constant (D.h hM) ∧ ∀ p ≠ 0,
    weighted_atlas_transform.is_bounded_integral_filtration ((D.h hM).exi_113 p) D.arithmetic_compatibility_of_three_comparisons ∧ ((D.h hM).exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average ∧
      isi_100 ((D.h hM).exi_113 p) ^ 2 = (D.h hM).polynomial_measure_constant (D.h hM) :=
  ⟨D.measure_constant_eq, fun _ hp => ⟨D.integral_filtration_at_infty hp, D.projection_weight_eq_sum_1 hp, (D.exi_107.invariant_eq_square hp).symm⟩⟩

abbrev transcendental_second_coordinate : weighted_atlas_transform.FixedPairDecomposition M := (weighted_transform_data_1 c hc U).h hM

theorem action_eq_sum_valuations (s : K) : ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, val (U v) := by
  refine (((fiber_valuation_power_bound hM (weighted_transform_data_1 c hc U)).2 _ (one_point_factor_ne_zero s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => Mri_100.residual_total_eq_val (U v)

theorem measure_constant_norm_bound (s : K) : isi_100 ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ^ 2 = (transcendental_second_coordinate hM hc U).polynomial_measure_constant (transcendental_second_coordinate hM hc U) :=
  ((fiber_valuation_power_bound hM (weighted_transform_data_1 c hc U)).2 _ (one_point_factor_ne_zero s)).2.2

theorem fiber_step_zero (s : K) : ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).step 0 = ⊤ := by
  let D₀ : weighted_atlas_transform.Data_1 M k := { weighted_transform_data_1 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => bounded_integral_filtration_zero }
  have top : ((D₀.h hM).exi_113 (s, 1)).step (-(D₀.arithmetic_compatibility_of_three_comparisons : ℝ)) = ⊤ :=
    ((fiber_valuation_power_bound hM D₀).2 _ (one_point_factor_ne_zero s)).1.2.1
  have arithmetic_compatibility_of_three_comparisons : D₀.arithmetic_compatibility_of_three_comparisons = 0 := Finset.sum_const_zero
  rw [arithmetic_compatibility_of_three_comparisons, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine weighted_atlas_transform.SaturatedSiegelFamilyData.fiber_bound_mono (weighted_atlas_transform.aggregate_step_mono D₀ (weighted_transform_data_1 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)).step a
  rw [Mri_100.zero_step, Mri_100.single_step_apply]
  split_ifs <;> simp

theorem fiber_step_eq_bot (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).step a = ⊥ := by
  have scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) (weighted_transform_data_1 c hc U).arithmetic_compatibility_of_three_comparisons :=
    ((fiber_valuation_power_bound hM (weighted_transform_data_1 c hc U)).2 _ (one_point_factor_ne_zero s)).1
  have arithmetic_compatibility_of_three_comparisons : (weighted_transform_data_1 c hc U).arithmetic_compatibility_of_three_comparisons = k := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, weighted_transform_data_1]
  rw [arithmetic_compatibility_of_three_comparisons] at scaled_pair_sum
  rw [scaled_pair_sum.1, eq_bot_iff, ← scaled_pair_sum.2.2]
  refine Mri_100.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem fiber_filtration_coordinate (s : K) : isi_100 ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ^ 2 + (transcendental_second_coordinate hM hc U).coefficient_bound_of_algebraic_independence ≤
    ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) ((transcendental_second_coordinate hM hc U).exi_113 (c v, 1)) := by
  have deg : (weighted_transform_data_1 c hc U).PolynomialGrowthFiltration (transcendental_second_coordinate hM hc U) = (transcendental_second_coordinate hM hc U).polynomial_measure_constant (transcendental_second_coordinate hM hc U) :=
    (fiber_valuation_power_bound hM (weighted_transform_data_1 c hc U)).1
  rw [measure_constant_norm_bound, ← deg, weighted_atlas_transform.Data_1.PolynomialGrowthFiltration, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [weighted_transform_data_1, projective_point_matrix_coe] using
    (weighted_atlas_transform.matrix_action_weight_le (projective_point_det_ne_zero (c v)) (transcendental_second_coordinate hM hc U) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) 1 (subspace_filtration_bound (U v))).2

theorem dist_update_bot_le_one (v : Fin k) (s : K) :
    dist ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ((transcendental_second_coordinate hM hc (Function.update U v ⊥)).exi_113 (s, 1)) ≤ 1 := by
  refine (weighted_atlas_transform.dist_eval_le_sum_dist (weighted_transform_data_1 c hc U) (weighted_transform_data_1 c hc (Function.update U v ⊥)) rfl _ (one_point_factor_ne_zero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [weighted_transform_data_1, Function.update_of_ne hw]) (by simp)]
  simpa [weighted_transform_data_1, Mri_100.residual_bot, isi_100] using integral_bound_le_one (L := M.Sub Unit) hM (U v)

theorem off_exceptional_set_apply {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (transcendental_second_coordinate hM hc (Function.update U v ⊥)).exi_113 (s, 1) =
      (transcendental_second_coordinate hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).exi_113 (s, 1) := by
  have := weighted_atlas_transform.data_reindex_shift (weighted_transform_data_1 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (weighted_transform_data_1 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [weighted_transform_data_1]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [weighted_transform_data_1, Mri_100.residual_bot]

theorem fiber_distance_le_two {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ((transcendental_second_coordinate hM hc' U').exi_113 (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := dist_update_bot_le_one hM hc U v s
  have h₂ := dist_update_bot_le_one hM hc' U' v s
  have aeval_tower_eq_eval_map : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have log_104 : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [off_exceptional_set_apply] at h₁ h₂
  simp only [aeval_tower_eq_eval_map, log_104] at h₂
  linarith [dist_triangle_right ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ((transcendental_second_coordinate hM hc' U').exi_113 (s, 1))
    ((transcendental_second_coordinate hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).exi_113 (s, 1))]

end Ari_102.PrimeLocalAnalysis.AverageEstimates
