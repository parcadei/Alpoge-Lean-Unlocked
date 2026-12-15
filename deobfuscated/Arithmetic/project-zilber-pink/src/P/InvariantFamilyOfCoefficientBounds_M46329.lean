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

theorem average_distance_le_annihilator_bound (S : 𝔏) : v.disjoint_average_norm_dist_bounds S ≤ v.T.o := by simpa only [Closed_1.pow_unit_1] using (v.pure S).2.1

theorem point_mem_unit_carrier (z : Mri_100 𝔏) : (v.filtration_point z).pt.1 ∈ v.T.C Unit := v.T.matrix_card_le Unit (v.filtration_point z).pt.2

theorem filtration_step_bound (hz : (range z.step).Finite) (c : ℝ) :
    v.disjoint_average_norm_dist_bounds (z.step c) ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z).pt.1 := by
  have hB := ExtendedNonnegativeReals.invariant_family_of_coefficient_bounds v (z.step c)
  rw [← zero_stage_eq_self hB, ← add_neg_cancel c, matrix_pow_prod_add_single c (-c) hB]
  exact (transform_le_transform_iff c (v.T.iterate_mem_ratio_closure _ _ hB) (point_mem_unit_carrier v z)).2 ((v.finite_range_condition z hz).1 ⟨c, rfl⟩)

theorem filtration_point_le (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.filtration_point z).pt.1 ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-M) (v.disjoint_average_norm_dist_bounds (z.step c)) ⊔ v.T.exists_uniform_valuation_bound_of_is_algebraic (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (Mri_100.finite_left_step_of_finite_range hz).exists_common_small_range_bound
  refine ⟨max M₀ R, le_max_left _ _, (v.finite_range_condition z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := ExtendedNonnegativeReals.invariant_family_of_coefficient_bounds v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, Place_1.local_image_bot, transform_bot_1, bot_le]
    refine le_sup_of_le_left (((transform_le_transform_iff _ (hB _) (hB _)).2 (v.disjoint_average_norm_dist_bounds.monotone (z.anti hc))).trans ?_)
    exact span_power_bound_antitone_1 (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((transform_le_transform_iff _ (hB _) base_mem_unit).2 (average_distance_le_annihilator_bound v _)).trans
      (span_power_bound_antitone_1 (by linarith) base_mem_unit))

theorem filtration_shift_bound (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z).pt.1 ≤ v.T.exists_group_factorization φ (v.disjoint_average_norm_dist_bounds (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := filtration_point_le v hz (c - φ) c
  have hB := ExtendedNonnegativeReals.invariant_family_of_coefficient_bounds v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.iterate_mem_ratio_closure (-M) _ hB) (v.T.iterate_mem_ratio_closure (-(c - φ)) _ base_mem_unit)
  have h1 := (transform_le_transform_iff c (point_mem_unit_carrier v z) hs).2 hle
  rw [transform_sup c (v.T.iterate_mem_ratio_closure _ _ hB) (v.T.iterate_mem_ratio_closure _ _ base_mem_unit), ← matrix_pow_prod_add_single _ _ hB,
    ← matrix_pow_prod_add_single _ _ base_mem_unit, show c + -(c - φ) = φ by ring] at h1
  have h2 := filtration_inf_eq (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, zero_stage_eq_self base_mem_unit, zero_stage_eq_self hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [Closed_1.exists_group_factorization, Closed_1.pow_unit_1, ← h2, inf_sup_assoc_of_le _ (v.T.ackermann_iterate_bound φ hφ _ base_mem_unit)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem group_factorization_step_bound (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.disjoint_average_norm_dist_bounds (z.step c)) (v.T.exists_group_factorization φ (v.disjoint_average_norm_dist_bounds (z'.step (c - φ))))).toReal
      ≤ dist (v.filtration_point z) (v.filtration_point z') := by
  have h1 := le_inf (filtration_step_bound v hz c) (average_distance_le_annihilator_bound v (z.step c))
  have h2 := inf_comm (v.T.exists_uniform_valuation_bound_of_is_algebraic c (v.filtration_point z').pt.1) v.T.o ▸ filtration_shift_bound v hz' c hφ
  refine (ENNReal.toReal_mono (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise _ _) ?_).trans (Closed_1.rel_to_real_le_dist _ _)
  exact ((RelativeSubmoduleMeasure.rel_monotone_left _ h1 _).trans (RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ h2)).trans
    ((RelativeSubmoduleMeasure.rel_inf_le_2 _ _ _ _).trans (rel_transform_eq c (point_mem_unit_carrier v z) (point_mem_unit_carrier v z')).le)

end Ari_102.Place_1.ExtendedNonnegativeReals
