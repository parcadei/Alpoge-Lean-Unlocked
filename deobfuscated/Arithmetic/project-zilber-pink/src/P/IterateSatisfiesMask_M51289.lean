module

public import P.ProjectionZeroImp_M08508
public import P.FinsetSumMemCone_M52545
public import P.IndepConstOfLoc_M06101
public import P.PolarConeParameterEstimate_M95264

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.FiniteFamilies_7
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

section

variable {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem box_cone_zero_locus : BoxCone {x : W.M.F | x.mul_volume_ball_le_lintegral_of_circle_average = 0} where
  zero := Mri_100.projection_eq_zero_of_galois
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Mri_100.residue_weight_eq_succ, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Mri_100.filtration_sum_projection, hx, hy, add_zero]

theorem dist_iterate_le {Δ : ι → Type} (Z : ∀ j, characteristic_locus → Γ j) (Z' : ∀ j, characteristic_locus → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (witt_lift_matrix_condition W (Z j)) (witt_lift_matrix_condition W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (exists_iterate_close_to_constant W Z t) (exists_iterate_close_to_constant W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold exists_iterate_close_to_constant
  refine (dist_finset_sum_le_sum_dist_1 Finset.univ _ _).trans ?_
  have h_loc_5629 : ∀ j, dist (t j • witt_lift_matrix_condition W (Z j)) (t j • witt_lift_matrix_condition W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [MetricCone.dist_smul_smul]
    have has_matrix_derivative_at_ratio : 0 ≤ dist (witt_lift_matrix_condition W (Z j)) (witt_lift_matrix_condition W (Z' j)) := dist_nonneg
    have polynomial_criterion_of_level_bounds : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have exc_101 : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • witt_lift_matrix_condition W (Z j)) (t j • witt_lift_matrix_condition W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => h_loc_5629 j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem iterate_close_pair {A : DenseRationalPlaceSystem} {Δ : ι → Type} (Z : ∀ j, characteristic_locus → Γ j) (Z' : ∀ j, characteristic_locus → Δ j)
    (hP : joint_observable_condition fun j => exi_114 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun j => exi_114 (Z j) (Z' j)) t = exists_iterate_close_to_constant A.toNormalizedMeasureAction Z t ⊞₂ exists_iterate_close_to_constant A.toNormalizedMeasureAction Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (Z j)) (fun j => t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (Z' j)) y
  have hx : ∀ y, mem_polar_cone_1 (x y) ∧ bou_100 (Sum.rec (motive := fun x => characteristic_locus → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨mem_polar_cone_of_action_eq_zero ?_, (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc (hi j).1)⟩
      rw [Mri_100.residue_weight_eq_succ, show Mri_100.mul_volume_ball_le_lintegral_of_circle_average (witt_lift_matrix_condition A.toNormalizedMeasureAction (Z j)) = 0 from
        (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨mem_polar_cone_of_action_eq_zero ?_, (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc (hi j).2.1)⟩
      rw [Mri_100.residue_weight_eq_succ, show Mri_100.mul_volume_ball_le_lintegral_of_circle_average (witt_lift_matrix_condition A.toNormalizedMeasureAction (Z' j)) = 0 from
        (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (joint_observable_of_independent_sum hP hi) hx
  unfold exists_iterate_close_to_constant
  have hb := h_loc_5357.pair_finset_sum (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine finset_sum_character_congr_1 fun j _ => ?_
  show t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 (Z j) (Z' j)) =
    t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (Z j) ⊞₂ t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (Z' j)
  rw [(independent_sum_and_orthogonality (hi j)).1, smul_metric_cone_box]

theorem iterate_satisfies_mask {A : DenseRationalPlaceSystem} (Z : ∀ j, characteristic_locus → Γ j) (int_109 : joint_observable_condition Z) (t : ι → ℝ≥0) :
    satisfies_masked_bounds A (exists_iterate_close_to_constant A.toNormalizedMeasureAction Z t) := by
  classical
  obtain ⟨g, I, hI, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  have homogeneous_component_mem_move : g • exists_iterate_close_to_constant A.toNormalizedMeasureAction Z t = exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun j => prime_power_lift_condition_reindex g (Z j)) t := by
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 fun j _ => ?_
    rw [residue_smul_comm, smul_local_observable g (int_109.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : configuration_space prime_measure_index) (J : Finset prime_measure_index), p.FiniteLeftContinuousFiltration J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (prime_power_lift_condition_reindex g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨configuration_space.exists_bounded_local_ideal_expansion, ∅, configuration_space.empty_configuration_filtration, fun _ _ => Finset.disjoint_empty_left _, A.toNormalizedMeasureAction.map_eq_zero_of_condition⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, blo_104, h_loc_17082⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => blo_104 j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, MetricCone.nnreal_zero_smul, zero_box_add_1, h_loc_17082]
      · have hon : (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g (Z a)))).FiniteLeftContinuousFiltration (I a) :=
          configuration_space.filtration_of_evaluation_condition ((depends_on_iff_kernel_condition).1 (h_linIndep_45 a))
        have h_lt_269 : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have aev_102 := hon.eval_weighted_homogeneous_scale h_lt_269
        have hd : Disjoint (I a) J := (blo_104 a ha).symm
        refine ⟨((configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g (Z a)))).eval_weighted_homogeneous_scale (t a)).add p, I a ∪ J, aev_102.add hp hd, ?_, ?_⟩
        · intro j hj
          have h_ne_28 : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI h_ne_28, hJ' j hj⟩
        · rw [A.toNormalizedMeasureAction.add _ _ _ _ aev_102 hp hd, A.toNormalizedMeasureAction.scale _ _ h0 ⟨I a, hon⟩, h_loc_17082,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, h_loc_17082⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have mat_106 : p.EventualResidueModel := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, mat_106.move (g⁻¹).2, ?_⟩
  rw [← smul_eq_move_of_eventual_residue_model (W := A.toNormalizedMeasureAction) g⁻¹ mat_106, h_loc_17082]
  have : exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun j => prime_power_lift_condition_reindex g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • witt_lift_matrix_condition A.toNormalizedMeasureAction (prime_power_lift_condition_reindex g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← homogeneous_component_mem_move, inv_smul_smul]

end

variable {A : DenseRationalPlaceSystem}

end com_125.FiniteFamilies_7
