module

public import P.Place_M18843
import P.ExistsContinuousPolynomialDividedDiffe_M64608
import P.BasePowMono_M19577

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace Ari_102.Place_1.ExtendedNonnegativeReals
open Closed_1 Closed_1.LatticeSubobjectRepresentation
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {z z' : Mri_100 𝔏}

theorem invariant_family_of_coefficient_bounds (S : 𝔏) : v.disjoint_average_norm_dist_bounds S ∈ v.T.C Unit := (v.pure S).1

theorem average_distance_le_annihilator_bound (S : 𝔏) : v.disjoint_average_norm_dist_bounds S ≤ v.T.o := pow_unit_1 v.T.o ▸ (v.pure S).2.1

theorem point_mem_unit_carrier (z : Mri_100 𝔏) : (v.filtration_point z).pt.1 ∈ v.T.C Unit := v.T.matrix_card_le _ (v.filtration_point z).pt.2

theorem filtration_step_bound (hz : (range z.step).Finite) (c : ℝ) : v.disjoint_average_norm_dist_bounds (z.step c) ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z).pt.1 := by
  have le := (transform_le_transform_iff c (v.T.iterate_mem_ratio_closure _ _ (invariant_family_of_coefficient_bounds v _)) (point_mem_unit_carrier v z)).2 ((v.finite_range_condition z hz).1 (mem_range_self c))
  rwa [← matrix_pow_prod_add_single _ _ (invariant_family_of_coefficient_bounds v _), add_neg_cancel, zero_stage_eq_self (invariant_family_of_coefficient_bounds v _)] at le

theorem filtration_point_le (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.filtration_point z).pt.1 ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-M) (v.disjoint_average_norm_dist_bounds (z.step c)) ⊔ v.T.exists_uniform_valuation_bound_of_is_algebraic (-c) v.T.o := by
  have hs := Mri_100.finite_left_step_of_finite_range hz
  obtain ⟨R, -, -, top⟩ := hs.exists_common_small_range_bound
  refine ⟨max M₀ R, le_max_left _ _, (v.finite_range_condition z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((transform_le_transform_iff _ (invariant_family_of_coefficient_bounds v _) base_mem_unit).2 (average_distance_le_annihilator_bound v _)).trans
      (span_power_bound_antitone_1 (neg_le_neg h₁) base_mem_unit)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((transform_le_transform_iff _ (invariant_family_of_coefficient_bounds v _) (invariant_family_of_coefficient_bounds v _)).2 (v.disjoint_average_norm_dist_bounds.monotone (hs.anti h₁))).trans
      (span_power_bound_antitone_1 (neg_le_neg (h₂.trans (le_max_right _ _))) (invariant_family_of_coefficient_bounds v _))).trans le_sup_left
  · rw [top β h₂, v.local_image_bot, transform_bot_1]
    exact bot_le

theorem filtration_shift_bound (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z).pt.1 ≤ v.T.exists_group_factorization φ (v.disjoint_average_norm_dist_bounds (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := filtration_point_le v hz (c - φ) c
  set S := v.disjoint_average_norm_dist_bounds (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := invariant_family_of_coefficient_bounds v _
  have ho : v.T.o ∈ v.T.C Unit := base_mem_unit
  have exists_full_root_presentation := (transform_le_transform_iff c (point_mem_unit_carrier v z) ((v.T.C Unit).sup_mem (v.T.iterate_mem_ratio_closure _ _ hS) (v.T.iterate_mem_ratio_closure _ _ ho))).2 le
  rw [transform_sup _ (v.T.iterate_mem_ratio_closure _ _ hS) (v.T.iterate_mem_ratio_closure _ _ ho), ← matrix_pow_prod_add_single _ _ hS, ← matrix_pow_prod_add_single _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at exists_full_root_presentation
  have pure := filtration_inf_eq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, zero_stage_eq_self ho, zero_stage_eq_self hS] at pure
  refine (inf_le_inf_left _ exists_full_root_presentation).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.ackermann_iterate_bound φ hφ _ ho), inf_comm, pure, exists_group_factorization, pow_unit_1]

theorem group_factorization_step_bound (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.disjoint_average_norm_dist_bounds (z.step c)) (v.T.exists_group_factorization φ (v.disjoint_average_norm_dist_bounds (z'.step (c - φ))))).toReal ≤ dist (v.filtration_point z) (v.filtration_point z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toCommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (v.filtration_point z).pt (v.filtration_point z').pt) ?_) (rel_to_real_le_dist _ _)
  calc v.T.rel (v.disjoint_average_norm_dist_bounds (z.step c)) (v.T.exists_group_factorization φ (v.disjoint_average_norm_dist_bounds (z'.step (c - φ))))
      ≤ v.T.rel (v.disjoint_average_norm_dist_bounds (z.step c)) (v.disjoint_average_norm_dist_bounds (z.step c) ⊓ v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z').pt.1) :=
        v.T.rel_antitone_right_1 _ ((inf_le_inf_right _ (average_distance_le_annihilator_bound v _)).trans (filtration_shift_bound v hz' c hφ))
    _ = v.T.rel (v.disjoint_average_norm_dist_bounds (z.step c)) (v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z').pt.1) := v.T.rel_inf_right _ _
    _ ≤ v.T.rel (v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z).pt.1) (v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z').pt.1) := v.T.rel_monotone_left (filtration_step_bound v hz c) _
    _ = v.T.rel (v.filtration_point z).pt.1 (v.filtration_point z').pt.1 := rel_transform_eq c (point_mem_unit_carrier v z) (point_mem_unit_carrier v z')

end Ari_102.Place_1.ExtendedNonnegativeReals
