module
public import P.AdmissiblePointProductBound_M56638

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem projection_fold_box_eq_zero (l : List h.W.M.F) (hl : ∀ x ∈ l, x.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  induction l with
  | nil => exact Mri_100.projection_eq_zero_of_galois
  | cons a l ih =>
    rw [List.foldr_cons, Mri_100.filtration_sum_projection, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem action_commutes_with_scalar_limit (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) (c : ℝ) :
    g • y.represents_ultralimit_scalar_action c = (g • y).represents_ultralimit_scalar_action c := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.permutation_scalar_action, ← NormalizedMeasureAction.smul_eq_left_mul_matrix]

theorem exists_bilinear_antipode (p : h.W.M.F) (hp : admissible_point p) (hm : p.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    ∃ p' : h.W.M.F, admissible_point p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, matrix_family_bilinear_form y p + matrix_family_bilinear_form y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, admissible_point (h.embedding_family_descent σ p) := fun σ g => by rw [← h.embedding_descent_smul, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := prime_power_fiber_scaling_finset_sum s (fun σ => h.embedding_family_descent σ p) with hp'
  have hinv : admissible_point p' := (isc_100 (X := h.W.M.F)).1.prime_power_fiber_scaling_finset_sum (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, matrix_family_bilinear_form y (h.embedding_family_descent σ p) = 0 := by
    intro y
    have e := h.admissible_point_product_bound p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ matrix_family_bilinear_form y p + matrix_family_bilinear_form y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.embedding_descent_mul_and_one 1 1 p).2] at e
    have e2 := sum_bilinear_form_le y s (fun σ => h.embedding_family_descent σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have h_loc_19284 : ∀ y : h.W.M.F, 0 ≤ matrix_family_bilinear_form y q := fun y => (h1 y).trans (pairing_box_add_of_opposite y p p')
  have h_loc_19775 : admissible_point q := (isc_100 (X := h.W.M.F)).1.box p hp p' hinv
  have parabolic_lie_automorphism_iff_real : q.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [hq, Mri_100.filtration_sum_projection, hm, zero_add, hp']
    apply h.projection_fold_box_eq_zero
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.embedding_descent_preserves_weight_and_zero σ p).1, hm]
  have hsq : ∑ σ, matrix_family_bilinear_form q (h.embedding_family_descent σ q) = 0 := by
    have e := h.admissible_point_product_bound q h_loc_19775 q
    simp only [finsum_eq_sum_of_fintype, parabolic_lie_automorphism_iff_real, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ matrix_family_bilinear_form q (h.embedding_family_descent σ q) := fun σ _ => by
    rw [matrix_family_pairing_comm]; exact h_loc_19284 _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.embedding_descent_mul_and_one 1 1 q).2, pairing_self_eq_norm_sq] at h0
  have tan_101 : q = 0 := gauge_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, tan_101, fun y => le_antisymm (bilinear_add_nonpos_of_sum_zero tan_101 y) (h1 y)⟩

theorem trace_pairing_lie_criterion (p : h.W.M.F) (hp : admissible_point p) :
    ∃ p' : h.W.M.F, admissible_point p' ∧ Mri_100.compatible_ring_filtrations p p' ∧ ∀ y : h.W.M.F, matrix_family_bilinear_form y p + matrix_family_bilinear_form y p' = 0 := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  set m : ℝ := p.mul_volume_ball_le_lintegral_of_circle_average with h_arg_5314
  set c : h.W.M.F := p.exists_maximal_ideal_of_valuation with h_arg_12545
  have hp_eq : p = c.represents_ultralimit_scalar_action m := by
    rw [h_arg_12545, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_shift_1, neg_add_cancel, Mri_100.scalar_action_zero]
  have hc : admissible_point c := fun g => by
    rw [h_arg_12545, Mri_100.exists_maximal_ideal_of_valuation, h.action_commutes_with_scalar_limit, hp g]
  obtain ⟨q', h_arg_4669, h_loc_8599, hip⟩ := h.exists_bilinear_antipode c hc (by rw [h_arg_12545, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.first_moment_translate, h_loc_18941]; ring)
  refine ⟨q'.represents_ultralimit_scalar_action (-m), fun g => by rw [h.action_commutes_with_scalar_limit, h_arg_4669 g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.represents_ultralimit_scalar_action (-m) = 0
    rw [hp_eq, Mri_100.scalar_action_add_left, binary_sum_comm c, Mri_100.scalar_action_add_left, Mri_100.shift_shift_1, binary_sum_comm q', h_loc_8599,
      neg_add_cancel, Mri_100.scalar_action_zero]
  · have e1 := Mri_100.pairing_translate_right y c m
    rw [← hp_eq] at e1
    have e2 := Mri_100.pairing_translate_right y q' (-m)
    linarith [hip y]

theorem admissible_translation_isometry (p : h.W.M.F) (hp : admissible_point p) (x y : h.W.M.F) :
    matrix_family_bilinear_form (x ⊞₂ y) p = matrix_family_bilinear_form x p + matrix_family_bilinear_form y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, h_loc_8599, hip⟩ := h.trace_pairing_lie_criterion p hp
  have h_loc_339 : p ⊞₂ p' = 0 := h_loc_8599
  have hx : HomogeneousEliminationData p p' x := hip x
  have hy : HomogeneousEliminationData p p' y := hip y
  refine ⟨?_, ?_, HomogeneousEliminationData.dist_translate_scaled_sum h_loc_339 hx hy⟩
  · rw [matrix_family_pairing_comm, HomogeneousEliminationData.pairing_add_of_complementary h_loc_339 hx hy, matrix_family_pairing_comm p x, matrix_family_pairing_comm p y]
  · rw [binary_sum_comm (x ⊞₂ p) y, ← HomogeneousEliminationData.indep_pair_reassoc h_loc_339 hy hx, binary_sum_comm y x]

end Ext

end com_125.Field
