module
public import P.ExistsNearbyValueWithBoundedFinset_M83498

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedSiegelFamilyData M}

theorem exists_simultaneous_residue_approximation {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.one_le_valuation_of_integral_ratios g z R j).bounded_aeval_of_common_denominator ↔ ∃ x ∈ (𝔟.exists_glued_residue_data g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (optional_place_transition z (R - i + if i < j then 1 else 0)).bounded_aeval_of_common_denominator) ∧
        w - x j ∈ (optional_place_transition z (R - j + 1)).bounded_aeval_of_common_denominator := by
  unfold SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios
  simp only [sub_mem_bounded_aeval, mem_image_iff_exists_action, mem_inf_iff_1, mem_coordinate_product_iff, mem_iff_eval_unit_mem, arithmetic_action_pi_apply, optional_place_transition, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem place_transition_le_valuation_bound (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    optional_place_transition z (R - j + 1) ≤ 𝔟.one_le_valuation_of_integral_ratios g z R j := by
  unfold SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios
  simp only [optional_place_transition, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem weighted_integral_bound (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.one_le_valuation_of_integral_ratios g z R j ≤ optional_place_transition z (R - j) := by
  refine le_of_test_set_subset fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := exists_simultaneous_residue_approximation.1 hw
  have h := add_mem (by simpa using hx j)
      (complexity_bound_mono (optional_place_transition_antitone z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem transition_inf_identity (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    𝔟.matrix_action_value g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j)) := by
  unfold SaturatedSiegelFamilyData.matrix_action_value
  congr 1
  funext j
  rw [optional_place_transition]
  congr 2
  push_cast
  ring

variable {c : CoreHypotheses M}

theorem mem_glued_image_iff {w : M.W} : w ∈ (exists_nearby_value_with_bounded_finset 𝔟 g c).bounded_aeval_of_common_denominator ↔ ∃ x ∈ (𝔟.exists_glued_residue_data g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (optional_place_transition c.z (c.R - i)).bounded_aeval_of_common_denominator) ∧ combine_coordinates c _ c.R x = w := by
  unfold exists_nearby_value_with_bounded_finset
  rw [mem_lead_iff (matrix_index_le_uniform_bound 𝔟 (optional_place_transition c.z))]
  simp only [valuation_bound_of_derivation_stability, mem_inf_iff_1, mem_exp_cover_of_bounds]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem filtration_value_le_swap_limit (j : Fin (2 * c.R + 1)) :
    𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j)) ≤ (swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c) := by
  rw [submodule_value_eq_sup_layers]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (le_of_test_set_subset fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := mem_inf_iff_2.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := exists_simultaneous_residue_approximation.1 hwc
  have hei_109 : ∀ i : Fin (2 * c.R + 1), x i ∈ (optional_place_transition c.z (c.R - i)).bounded_aeval_of_common_denominator := fun i =>
    complexity_bound_mono (optional_place_transition_antitone c.z (by split_ifs <;> omega)) (hi i)
  have wed_100 : combine_coordinates c _ c.R x ∈ (optional_place_transition c.z' (-(c.R - j))).bounded_aeval_of_common_denominator := by
    unfold combine_coordinates
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (optional_place_transition c.z (c.R - i + 1)).bounded_aeval_of_common_denominator := by simpa [hij] using hi i
      rw [denominator_membership_via_vanishing.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact complexity_bound_mono (optional_place_transition_antitone c.z' (by omega)) (transition_denominator_bound c _ _)
  have h_loc_17970 : thi_100 c (c.R - j) (combine_coordinates c _ c.R x) = w := by
    have h := denominator_membership_via_vanishing.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [frame_projection_combine_coordinates, ← h, frame_matrix_fixes_intersection (complexity_bound_mono (weighted_integral_bound 𝔟 g c.z j) hwc) hw']
  have hd : w - combine_coordinates c _ c.R x ∈ (optional_place_transition c.z' (-((c.R : ℤ) - j - 1))).bounded_aeval_of_common_denominator := by
    have h := neg_mem (filtered_coordinate_membership wed_100)
    rwa [h_loc_17970, neg_sub (combine_coordinates c _ c.R x)] at h
  refine mem_inf_iff_2.2 ⟨sub_mem_bounded_aeval.2 ⟨_, mem_inf_iff_2.2 ⟨mem_glued_image_iff.2 ⟨x, hx, hei_109, rfl⟩, wed_100⟩, ?_⟩, ?_⟩
  · show _ ∈ (optional_place_transition c.z' _).bounded_aeval_of_common_denominator
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (optional_place_transition c.z _).bounded_aeval_of_common_denominator
    rw [neg_neg]
    exact complexity_bound_mono (weighted_integral_bound 𝔟 g c.z j) hwc

private theorem swap_limit_le_matrix_action : (swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c) ≤ 𝔟.matrix_action_value g c := by
  rw [submodule_value_eq_sup_layers, transition_inf_identity]
  refine iSup_le fun m => ?_
  show ((exists_nearby_value_with_bounded_finset 𝔟 g c ⊓ optional_place_transition c.z' m) ⊔ optional_place_transition c.z' (m + 1)) ⊓ optional_place_transition c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [transition_eq_bot_of_lt_index c.is_integral_of_jet_coordinates hm, transition_eq_bot_of_lt_index c.is_integral_of_jet_coordinates (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [transition_eq_bot_of_lt_index c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (le_of_test_set_subset fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := mem_inf_iff_2.1 hw
  obtain ⟨v, wed_100, hwv⟩ := sub_mem_bounded_aeval.1 hw
  obtain ⟨h_loc_12629, h_loc_12225⟩ := mem_inf_iff_2.1 wed_100
  obtain ⟨x, hx, hei_109, rfl⟩ := mem_glued_image_iff.1 h_loc_12629
  have h_mem_742 : combine_coordinates c _ c.R x ∈ (optional_place_transition c.z' (-(c.R - j))).bounded_aeval_of_common_denominator := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine mem_inf_iff_2.2 ⟨exists_simultaneous_residue_approximation.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : thi_100 c (c.R - i) (x i) = 0 := by
        rw [← frame_projection_combine_coordinates (c := c) (N := c.R) x i]
        exact mem_negative_step_iff.1 h_mem_742 _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using mem_transition_succ (hei_109 i)
    · simpa using hei_109 i
  · refine denominator_membership_via_vanishing.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [denominator_membership_via_vanishing.1 hwz l (by omega), denominator_membership_via_vanishing.1 (hei_109 j) l hl]
    · have h1 := mem_negative_step_iff.1 (show w - combine_coordinates c _ c.R x ∈ (optional_place_transition c.z' (-((c.R : ℤ) - j - 1))).bounded_aeval_of_common_denominator by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, frame_projection_combine_coordinates] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem h_loc_12225 (complexity_bound_mono (optional_place_transition_antitone c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem filtration_vector_mem_valuation_space (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.matrix_action_value g c).bounded_aeval_of_common_denominator) :
    thi_100 c (c.R - j) w ∈ (𝔟.one_le_valuation_of_integral_ratios g c.z c.R j).bounded_aeval_of_common_denominator := by
  rw [transition_inf_identity] at hw
  refine complexity_bound_mono ?_ (image_membership_criterion.2 ⟨w, hw, idempotent_apply_apply c _ w⟩)
  refine (Sub.transform_submodule_galois_connection _).l_le (iSup_le fun i => (Sub.transform_submodule_galois_connection _).le_u (le_of_test_set_subset fun u hu => ?_))
  obtain ⟨v, wed_100, rfl⟩ := image_membership_criterion.1 hu
  obtain ⟨hvc, hv'⟩ := mem_inf_iff_2.1 wed_100
  have homogeneous_component_eq_self_1 := frame_matrix_fixes_intersection (complexity_bound_mono (weighted_integral_bound 𝔟 g c.z i) hvc) hv'
  rw [idempotent_apply_apply]
  by_cases hij : i = j
  · subst hij
    rwa [homogeneous_component_eq_self_1]
  · rw [← homogeneous_component_eq_self_1, frame_action_comp_eq_zero_of_ne c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem swap_submodule_value (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    𝔟.matrix_action_value g c = (swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c) :=
  le_antisymm (by rw [transition_inf_identity]; exact iSup_le filtration_value_le_swap_limit) swap_limit_le_matrix_action

theorem multiplier_eq_minor_criterion (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M) : Fin_101.eta_100 (𝔟.matrix_action_value g c) = 𝔟.exi_111 := by
  rw [swap_submodule_value, CoreHypotheses.limit_submodule_measure_eq, zero_locus_rank_eq 𝔟 hg]

theorem matrix_action_filtration_compatible (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    Mri_100.filtration_pair_compatible_1 c.z c.z' (𝔟.matrix_action_value g c) := by
  rw [swap_submodule_value]
  exact pair_compatible_swap_iff.1 ((swap c).filtration_pair_compatibility _)

theorem transition_sup_eq (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.matrix_action_value g c ⊓ optional_place_transition c.z (c.R - j)) ⊔ optional_place_transition c.z (c.R - j + 1) = 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j := by
  refine le_antisymm (sup_le (le_of_test_set_subset fun w hw => ?_) (place_transition_le_valuation_bound 𝔟 g c.z c.R j))
      (le_of_test_set_subset fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := mem_inf_iff_2.1 hw
    have h := add_mem (filtration_vector_mem_valuation_space j hw) (complexity_bound_mono (place_transition_le_valuation_bound 𝔟 g c.z c.R j) (mem_transition_succ hwz))
    rwa [add_sub_cancel] at h
  · have hs := mem_transition_succ (complexity_bound_mono (weighted_integral_bound 𝔟 g c.z j) hw)
    refine sub_mem_bounded_aeval.2 ⟨thi_100 c (c.R - j) w, mem_inf_iff_2.2 ⟨?_, lie_action_mem c _ w⟩, hs⟩
    rw [transition_inf_identity]
    refine complexity_bound_mono (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.one_le_valuation_of_integral_ratios g c.z c.R i ⊓ optional_place_transition c.z' (-(c.R - i)))
        j) (mem_inf_iff_2.2 ⟨?_, transition_denominator_bound c _ w⟩)
    have h := sub_mem hw (complexity_bound_mono (place_transition_le_valuation_bound 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
