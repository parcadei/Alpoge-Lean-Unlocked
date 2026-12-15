module
public import P.NumberFieldCoordinateConditions_M73510
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FinsetSumCharacterCongr_M50030
import P.SiegelUniformizationCompEquiv_M13429
import P.BoundedAndZeroSmul_M44795

@[expose] public section
open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101.PrimeResidues
open MetricCone PrimeLocalAnalysis

section DisjointPrimeBlocks
variable {Γ Δ : Type}

private theorem indep_finite_coordinates {Z : characteristic_locus → Γ} {matrix_pair_compatible_1 : ℕ → characteristic_locus → Δ} {g : ℕ → residue_coordinate_space} (h : ResidueStabilizerSequence Z matrix_pair_compatible_1 g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => matrix_pair_compatible_1 l ω) Z := by
  induction N with
  | zero => exact (FiniteWeights_9.joint_independence_left (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (matrix_pair_compatible_1 (N + 1)) (exi_114 (fun ω (l : Fin (N + 1)) => matrix_pair_compatible_1 l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.indep_pair_reassoc ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] [Fintype Δ]

theorem parameter_corner_bound {Z : characteristic_locus → Γ} {e : characteristic_locus → Δ} (he : siegel_uniformization_1 e) (ind : Indep e Z) {Ξ x a b : W.M.F} (h_loc_23822 : bou_100 Z Ξ)
    (hx : bou_100 (exi_114 Z e) x) (hN : mem_polar_cone_1 a) (ha : bou_100 e a) (hb : bou_100 Z b) (mab_100 : SquareCornerBounds Ξ x (a ⊞₂ b))
    (adj_100 : ∀ {Θ : Type} (V : characteristic_locus → Θ), Indep V Z →
      ∃ h_arg_3910, Mri_100.compatible_ring_filtrations Ξ h_arg_3910 ∧ Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 b ∧ ∀ y, bou_100 V y → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) : isi_100 (filtration_level_condition_bounded_filtration_map Z x) ≤ isi_100 b := by
  obtain ⟨matrix_pair_compatible_1, g, rfl, h_arg_7186⟩ := WeightFiltrationSplitting.exists_residue_stabilizer_sequence he ind
  have h_loc_15927 := (orbit_average_sq_dist_le h_arg_7186 hx).2
  have h_loc_1316 := (orbit_average_sq_dist_le h_arg_7186 (WeightFiltrationSplitting.exists_uniform_witt_bound_1 (ha.mono (FiniteWeights_9.coordinate_pair_relation Z _)) (hb.mono (FiniteWeights_9.observable_relation_prime_power_zero_one Z _)))).2
  rw [filtration_add_independent ind (FiniteWeights_9.random_variable_relation_refl Z) hN ha hb, WeightFiltrationSplitting.filtration_map_eq_self hb] at h_loc_1316
  have d3 := FiniteAverages.exists_uniform_filtration_bound (Ξ := Ξ) h_loc_15927 h_loc_1316 fun N => by
    obtain ⟨h_arg_3910, h_loc_5954, h_arg_1302, keep⟩ := adj_100 _ (indep_finite_coordinates h_arg_7186 N)
    refine ⟨Ξ, h_arg_3910, h_loc_5954, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_box_add, hb _ (h_arg_7186.keep i)]
      refine (PrimeIndexedMeasures.box_cone_of_compatible_pair h_loc_5954).box _ (keep _ ?_) _ h_arg_1302
      exact (h_arg_7186.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [SquareCornerBounds, ← h_loc_23822 _ (h_arg_7186.keep i), FiniteAverages.weighted_pairing_invariant]
      exact mab_100
  exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end DisjointPrimeBlocks

section Top
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))}

theorem indep_ray_residue_error (hL : siegel_uniformization_1 L) : Indep (admissible_ray_of_local_bounds p j ∘ L) (dist_le_of_rare_residue_error p j ∘ L) :=
  (PrimeAverages.independent_disjoint_residue_coordinates hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (PrimeAverages.observable_residue_coordinate (by simp))
    (PrimeAverages.observable_residue_family fun _ _ e => (PrimeAverages.reduction_eq_iff_digits_eq j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem observable_trace_bound_1 (L : characteristic_locus → ZMod (p ^ (j + 1))) : observable_relation L (exi_114 (dist_le_of_rare_residue_error p j ∘ L) (admissible_ray_of_local_bounds p j ∘ L)) :=
  fun _ _ e => PrimeAverages.eq_of_digits_eq_2 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (PrimeAverages.reduction_eq_iff_digits_eq j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem bounded_residue_error (hL : siegel_uniformization_1 L) : bou_100 (dist_le_of_rare_residue_error p j ∘ L) (invariant_form_matrix W (j + 1) L) :=
  (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i hi => (bounded_parameter_set_of_loc (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← residue_residue le j.le_succ, ← residue_residue le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem residue_profile_pair (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hL : siegel_uniformization_1 L) :
    residue_profile_mem D (j + 1) γ L = D.indicator_transform_at_six (γ j) (admissible_ray_of_local_bounds p j ∘ L) ⊞₂ residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (PrimeAverages.siegel_uniformization_digits hL)
  rw [residue_profile_mem, PrimeAverages.character_sum_range_succ flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), binary_sum_comm]
  refine congrArg _ (PrimeIndexedMeasures.finset_sum_character_congr_1 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (ray_truncate_of_lt (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_complement_of_equivariant (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hL : siegel_uniformization_1 L) {Θ : Type} (V : characteristic_locus → Θ)
    (hV : Indep V (dist_le_of_rare_residue_error p j ∘ L)) : ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (invariant_form_matrix W (j + 1) L) h_arg_3910 ∧
      Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W (j + 1) L) h_arg_3910 (residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L)) ∧ ∀ y, bou_100 V y → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W (j + 1) L) h_arg_3910 y := by
  obtain ⟨e, he, ind⟩ := exists_independent_subset_rank_bound (ZMod p) (hV.2.1.exi_114 hV.1)
  obtain ⟨g, move, keep⟩ := FiniteWeights_9.exists_disjoint_reindexing (PrimeAverages.uniformization_reduce hL j.lt_succ_self) he (indep_ray_residue_error hL) (FiniteWeights_9.joint_independence_left ind)
  have hL' := hL.prime_power_lift_condition_reindex g
  have low : dist_le_of_rare_residue_error p j ∘ prime_power_lift_condition_reindex g L = dist_le_of_rare_residue_error p j ∘ L := keep
  have top : admissible_ray_of_local_bounds p j ∘ prime_power_lift_condition_reindex g L = e := move
  have h_loc_5378 : Indep (prime_power_lift_condition_reindex g L) V := (ind.indep_pair_reassoc hV.symm).1.mono
    (fun _ _ e => observable_trace_bound_1 (prime_power_lift_condition_reindex g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.periodic_relation_of_coefficients h_loc_5378
  obtain ⟨adj_100, -, -, the_104, h_loc_22280⟩ := compatible_pair_and_cone_bounds (D := D) hL' hB
  have sta_101 : invariant_form_matrix W (j + 1) (prime_power_lift_condition_reindex g L) = invariant_form_matrix W (j + 1) L := by
    rw [← invariant_form_equiv _ g L hL, bounded_residue_error hL g keep]
  rw [sta_101] at adj_100 the_104 h_loc_22280
  refine ⟨_, adj_100, ?_, fun y hy => h_loc_22280 y (hy.exists_common_exceptional_integer off)⟩
  have up : residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ prime_power_lift_condition_reindex g L) = _ := residue_profile_up j.le_succ hγ hL'
  rw [← low, up]
  refine the_104 _ fun i => ?_
  split_ifs
  exacts [hγ i, measurable_bounded_on_fundamental_interval.const 0]

theorem filtered_weight_le_residue_profile_weight (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hL : siegel_uniformization_1 L) {x : W.M.F} (hx : bou_100 L x)
    (mab_100 : SquareCornerBounds (invariant_form_matrix W (j + 1) L) x (residue_profile_mem D (j + 1) γ L)) :
    isi_100 (filtration_level_condition_bounded_filtration_map (dist_le_of_rare_residue_error p j ∘ L) x) ≤ isi_100 (residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L)) := by
  have top := PrimeAverages.uniformization_reduce hL j.lt_succ_self
  rw [residue_profile_pair hγ hL] at mab_100
  exact parameter_corner_bound top (indep_ray_residue_error hL) (bounded_residue_error hL) (hx.mono (observable_trace_bound_1 L)) ((D.equivariant_filtration_assignment_of_approx (hγ j)).preserved_under_nonneg_shift _ top)
    ((D.eqv _ (hγ j)).exists_base_coordinates_of_galois_stable_line top) ((residue_profile_equivariant hγ).eqv.exists_base_coordinates_of_galois_stable_line (hL.comp (residue_map_of_le j.le_succ))) mab_100
    (exists_complement_of_equivariant hγ hL)
end Top

end Ari_102.Pri_101.PrimeResidues
