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
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      optional_place_transition z (R - i + if i < j then 1 else 0) := fun i => step_of_eq_int z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, step_of_eq_int z (m := R - j + 1) (by simp), sub_mem_bounded_aeval]
  simp only [e, mem_image_iff_exists_action, arithmetic_action_pi_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (mem_coordinate_product_iff _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (mem_coordinate_product_iff _ x).2 hx'⟩, rfl⟩, h⟩

theorem place_transition_le_valuation_bound (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    optional_place_transition z (R - j + 1) ≤ 𝔟.one_le_valuation_of_integral_ratios g z R j := (step_of_eq_int z (by simp)).ge.trans le_sup_right

theorem weighted_integral_bound (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.one_le_valuation_of_integral_ratios g z R j ≤ optional_place_transition z (R - j) := le_of_test_set_subset fun w hw => by
  obtain ⟨x, -, hx, h⟩ := exists_simultaneous_residue_approximation.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (complexity_bound_mono (optional_place_transition_antitone z (by omega)) h) (by simpa using hx j)

theorem transition_inf_identity (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    𝔟.matrix_action_value g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [step_of_eq_int c.z' (m := -(c.R - j)) (by simp)]

variable {c : CoreHypotheses M}

theorem mem_glued_image_iff {w : M.W} : w ∈ (exists_nearby_value_with_bounded_finset 𝔟 g c).bounded_aeval_of_common_denominator ↔ ∃ x ∈ (𝔟.exists_glued_residue_data g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (optional_place_transition c.z (c.R - i)).bounded_aeval_of_common_denominator) ∧ combine_coordinates c _ c.R x = w :=
  (mem_lead_iff (matrix_index_le_uniform_bound _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, mem_exp_cover_of_bounds.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, mem_exp_cover_of_bounds.2 hx'⟩, e⟩⟩

private theorem coordinate_value_le_swapped_estimate (j : Fin (2 * c.R + 1)) :
    𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j)) ≤ (swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c) := by
  rw [submodule_value_eq_sup_layers]
  refine le_iSup_of_le (-(c.R - j)) (le_of_test_set_subset fun w hw => ?_)
  have hw₀ : w ∈ (optional_place_transition c.z (c.R - j)).bounded_aeval_of_common_denominator := complexity_bound_mono (weighted_integral_bound 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := exists_simultaneous_residue_approximation.1 hw.1
  have ht : combine_coordinates c _ c.R x ∈ (optional_place_transition c.z' (-(c.R - j))).bounded_aeval_of_common_denominator := mem_negative_step_iff.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact frame_eq_zero_of_lt hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [frame_projection_combine_coordinates]
      exact denominator_membership_via_vanishing.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : thi_100 c (c.R - j) (combine_coordinates c _ c.R x) = w := by
    rw [frame_projection_combine_coordinates, ← frame_matrix_fixes_intersection hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact denominator_membership_via_vanishing.1 h _ (by omega)
  refine mem_inf_iff_2.2 ⟨sub_mem_bounded_aeval.2 ⟨_, mem_inf_iff_2.2 ⟨mem_glued_image_iff.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact complexity_bound_mono (optional_place_transition_antitone _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact filtered_coordinate_membership ht
  · rwa [neg_neg]

private theorem swapped_estimate_le_matrix_action : (swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c) ≤ 𝔟.matrix_action_value g c := by
  rw [submodule_value_eq_sup_layers, transition_inf_identity]
  refine iSup_le fun m => le_of_test_set_subset fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := sub_mem_bounded_aeval.1 hw.1
  have hw₀ : w ∈ (optional_place_transition c.z m).bounded_aeval_of_common_denominator := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator := ht.2
  replace h : w - t ∈ (optional_place_transition c.z' (-(m - 1))).bounded_aeval_of_common_denominator := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (optional_place_transition c.z' (-m)).bounded_aeval_of_common_denominator := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (complexity_bound_mono (optional_place_transition_antitone _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← frame_matrix_fixes_intersection hw₀ hw₁, hm.elim (frame_matrix_mul_eq_zero_below_range · w) (frame_eq_zero_of_lt · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := mem_glued_image_iff.1 ht.1
  refine complexity_bound_mono (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j))) j)
    (mem_inf_iff_2.2 ⟨exists_simultaneous_residue_approximation.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := mem_transition_succ (hx' i)
      rwa [← frame_projection_combine_coordinates, mem_negative_step_iff.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : thi_100 c (c.R - j) (x j) = w := by
      rw [← frame_projection_combine_coordinates, ← frame_matrix_fixes_intersection hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact mem_negative_step_iff.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact mem_transition_succ (hx' j)

theorem swap_submodule_value (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    𝔟.matrix_action_value g c = (swap c).submodule_value_eq_limit Unit (exists_nearby_value_with_bounded_finset 𝔟 g c) :=
  le_antisymm ((transition_inf_identity 𝔟 g c).trans_le (iSup_le coordinate_value_le_swapped_estimate)) swapped_estimate_le_matrix_action

theorem multiplier_eq_minor_criterion (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M) : Fin_101.eta_100 (𝔟.matrix_action_value g c) = 𝔟.exi_111 := by
  rw [swap_submodule_value, CoreHypotheses.limit_submodule_measure_eq, zero_locus_rank_eq 𝔟 hg]

theorem matrix_action_filtration_compatible (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    Mri_100.filtration_pair_compatible_1 c.z c.z' (𝔟.matrix_action_value g c) := by
  rw [swap_submodule_value]
  exact pair_compatible_swap_iff.1 ((swap c).filtration_pair_compatibility _)

theorem transition_sup_eq (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) (j : Fin (2 * c.R + 1)) :
    (𝔟.matrix_action_value g c ⊓ optional_place_transition c.z (c.R - j)) ⊔ optional_place_transition c.z (c.R - j + 1) = 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j := by
  have part : 𝔟.matrix_action_value g c ≤ (𝔟.one_le_valuation_of_integral_ratios g c.z c.R j).transform_submodule_2 (exists_idempotent_of_prime_components c (c.R - j)) := by
    rw [transition_inf_identity]
    refine iSup_le fun i => le_of_test_set_subset fun w hw => mem_comap_iff_apply_mem.2 ?_
    rw [idempotent_apply_apply, ← frame_matrix_fixes_intersection (complexity_bound_mono (weighted_integral_bound 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [frame_projection_idempotent, frame_matrix_fixes_intersection (complexity_bound_mono (weighted_integral_bound 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [frame_action_comp_eq_zero_of_ne c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (le_of_test_set_subset fun w hw => ?_) (place_transition_le_valuation_bound 𝔟 g c.z c.R j)) (le_of_test_set_subset fun w hw => ?_)
  · rw [← sub_add_cancel w (thi_100 c (c.R - j) w)]
    exact Submodule.add_mem _ (complexity_bound_mono (place_transition_le_valuation_bound 𝔟 g c.z c.R j) (mem_transition_succ hw.2)) (complexity_bound_mono part hw.1)
  · have h := mem_transition_succ (complexity_bound_mono (weighted_integral_bound 𝔟 g c.z j) hw)
    refine sub_mem_bounded_aeval.2 ⟨_, mem_inf_iff_2.2 ⟨?_, lie_action_mem c _ w⟩, h⟩
    rw [transition_inf_identity]
    refine complexity_bound_mono (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j))) j)
      (mem_inf_iff_2.2 ⟨?_, transition_denominator_bound c _ w⟩)
    rw [← sub_sub_cancel w (thi_100 c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (complexity_bound_mono (place_transition_le_valuation_bound 𝔟 g c.z c.R j) h)

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
