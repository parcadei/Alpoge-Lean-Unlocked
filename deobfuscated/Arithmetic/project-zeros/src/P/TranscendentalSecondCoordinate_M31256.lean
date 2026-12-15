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

theorem algebraic_independence_coefficient_bound_nonneg_1 (𝔟 : weighted_atlas_transform.SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : 0 ≤ 𝔟.coefficient_bound_of_algebraic_independence := 𝔟.algebraic_independence_coefficient_bound_nonneg

theorem fixed_pair_coefficient_bound_nonneg (c : weighted_atlas_transform.FixedPairDecomposition M) : 0 ≤ c.coefficient_bound_of_algebraic_independence := c.algebraic_independence_coefficient_bound_nonneg

theorem bounded_integral_filtration_zero : weighted_atlas_transform.is_bounded_integral_filtration (0 : M.F) 0 := weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion

variable [Infinite K] (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem fiber_valuation_power_bound (D : weighted_atlas_transform.Data_1 M k) : D.PolynomialGrowthFiltration (D.h hM) = (D.h hM).polynomial_measure_constant (D.h hM) ∧ ∀ p ≠ 0,
    weighted_atlas_transform.is_bounded_integral_filtration ((D.h hM).exi_113 p) D.arithmetic_compatibility_of_three_comparisons ∧ ((D.h hM).exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average ∧
      isi_100 ((D.h hM).exi_113 p) ^ 2 = (D.h hM).polynomial_measure_constant (D.h hM) :=
  ⟨D.measure_constant_eq, fun _ hp => ⟨D.integral_filtration_at_infty hp, D.projection_weight_eq_sum_1 hp, (D.exi_107.invariant_eq_square hp).symm⟩⟩

abbrev transcendental_second_coordinate : weighted_atlas_transform.FixedPairDecomposition M := (weighted_transform_data_1 c hc U).h hM

theorem action_eq_sum_valuations (s : K) : ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, val (U v) := by
  exact ((fiber_valuation_power_bound hM (weighted_transform_data_1 c hc U)).2 _ (one_point_factor_ne_zero s)).2.1.trans
    (by simp [weighted_transform_data_1, Mri_100.residual_total_eq_val])

theorem measure_constant_norm_bound (s : K) :
    isi_100 ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ^ 2 = (transcendental_second_coordinate hM hc U).polynomial_measure_constant (transcendental_second_coordinate hM hc U) :=
  ((fiber_valuation_power_bound hM _).2 _ (one_point_factor_ne_zero s)).2.2

theorem fiber_step_zero (s : K) : ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).step 0 = ⊤ := by
  let E := weighted_transform_data_1 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := weighted_transform_data_1 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.exi_107.exi_113 (s, 1) = 0 := by
    have := weighted_atlas_transform.data_reindex_shift E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => Mri_100.residual_bot) (s, 1) 1 one_ne_zero
    simpa [weighted_atlas_transform.fiber_value_eq_zero E₀ _ (one_point_factor_ne_zero s)] using this
  have le : (E.exi_107.exi_113 (s, 1)).step 0 ≤ ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).step 0 :=
    weighted_atlas_transform.SaturatedSiegelFamilyData.fiber_bound_mono (weighted_atlas_transform.aggregate_step_mono E (weighted_transform_data_1 c hc U) rfl (fun v a => by
      simp only [E, weighted_transform_data_1, Mri_100.single_step_apply]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, Mri_100.zero_step] at le
  exact top_le_iff.1 (by simpa using le)

theorem fiber_step_eq_bot (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)).step a = ⊥ := by
  have hI := (weighted_transform_data_1 c hc U).integral_filtration_at_infty (one_point_factor_ne_zero s)
  have hR : (weighted_transform_data_1 c hc U).arithmetic_compatibility_of_three_comparisons = k := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, weighted_transform_data_1]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((Mri_100.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem fiber_filtration_coordinate (s : K) : isi_100 ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ^ 2 + (transcendental_second_coordinate hM hc U).coefficient_bound_of_algebraic_independence ≤
    ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) ((transcendental_second_coordinate hM hc U).exi_113 (c v, 1)) := by
  have exists_weighted_homogeneous_monic_relation : (transcendental_second_coordinate hM hc U).polynomial_measure_constant (transcendental_second_coordinate hM hc U) = ∑ v, (transcendental_second_coordinate hM hc U).matrix_action_weight
      (weighted_atlas_transform.projective_point_matrix (c v : OnePoint K)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) 1 - (transcendental_second_coordinate hM hc U).coefficient_bound_of_algebraic_independence :=
    (weighted_transform_data_1 c hc U).measure_constant_eq.symm
  have node : ∀ v, (transcendental_second_coordinate hM hc U).matrix_action_weight (weighted_atlas_transform.projective_point_matrix (c v : OnePoint K)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) 1 ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) ((transcendental_second_coordinate hM hc U).exi_113 (c v, 1)) := fun v => by
    simpa [projective_point_matrix_coe] using
      (weighted_atlas_transform.matrix_action_weight_le (projective_point_det_ne_zero (c v)) (transcendental_second_coordinate hM hc U) _ 1 (subspace_filtration_bound (U v))).2
  linarith [measure_constant_norm_bound hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem dist_update_bot_le_one (v : Fin k) (s : K) :
    dist ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ((transcendental_second_coordinate hM hc (Function.update U v ⊥)).exi_113 (s, 1)) ≤ 1 := by
  refine (weighted_atlas_transform.dist_eval_le_sum_dist (weighted_transform_data_1 c hc U) (weighted_transform_data_1 c hc (Function.update U v ⊥)) rfl _
    (one_point_factor_ne_zero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [weighted_transform_data_1, Function.update_of_ne hw])
    (by simp)]
  simp only [weighted_transform_data_1, Function.update_self]
  have sq : dist (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (Mri_100.algebraic_independent_of_adjoin_eq_top ⊥) ^ 2 ≤ 1 := by
    rw [dist_sq_eq_symm_integral, Mri_100.sq_eq_val, Mri_100.sq_eq_val, Mri_100.bilinear_residual_eq_val_inf, inf_bot_eq, CompleteValuedLattice.val_bot, ← hM]
    have wed_100 : val (U v) ≤ M.paired_integrals_eq_diagonal := Mri_100.val_le_total (U v)
    linarith
  nlinarith [dist_nonneg (x := Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (y := Mri_100.algebraic_independent_of_adjoin_eq_top ⊥)]

theorem off_exceptional_set_apply {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (transcendental_second_coordinate hM hc (Function.update U v ⊥)).exi_113 (s, 1) =
      (transcendental_second_coordinate hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).exi_113 (s, 1) := by
  have := weighted_atlas_transform.data_reindex_shift (weighted_transform_data_1 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (weighted_transform_data_1 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [weighted_transform_data_1]⟩)
    (fun w => by simp [weighted_transform_data_1]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [weighted_transform_data_1, Mri_100.residual_bot]

theorem fiber_distance_le_two {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ((transcendental_second_coordinate hM hc' U').exi_113 (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have sta_101 : (transcendental_second_coordinate hM hc (Function.update U v ⊥)).exi_113 (s, 1) =
        (transcendental_second_coordinate hM hc' (Function.update U' v ⊥)).exi_113 (s, 1) := by
      rw [off_exceptional_set_apply, off_exceptional_set_apply]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have nonproportional_of_distinct_unit_residues : dist ((transcendental_second_coordinate hM hc (Function.update U v ⊥)).exi_113 (s, 1)) ((transcendental_second_coordinate hM hc' U').exi_113 (s, 1))
        ≤ 1 := by
      rw [sta_101, dist_comm]
      exact dist_update_bot_le_one hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [dist_update_bot_le_one hM hc U v s])

end Ari_102.PrimeLocalAnalysis.AverageEstimates
