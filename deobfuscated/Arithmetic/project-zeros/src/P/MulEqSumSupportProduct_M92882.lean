module
public import P.FgAdjoinAndIsTranscendenceBasis_M41338

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegerSetLimit
variable {K : Type} [Field K] {M : Fin_101.{0} K} (G : SquareSummableGrading M) {f g : M.toint_102.admissible_endomorphisms}

theorem eq_of_projection_mul_eq (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_of_projections fun a => G.ext_of_mul_proj_eq fun b => h a b

theorem product_eq_zero (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine eq_zero_of_eventual_rank_bound G.tendsto_projection_remainder (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (Fin_101.rank_mul_le_both _ _).1.trans (Fin_101.rank_mul_le_both _ _).2

theorem mul_eq_sum_support_product (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine product_eq_zero G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.sum_projections_mul_projection hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.ske_100 c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem mul_eq_mul_projection_mul (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (mul_eq_sum_support_product G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem projection_mul_eq_zero {s : Set ℤ} (h : res_100 f ≤ res_100 (G.thi_100 s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent s)).1 h, ← mul_assoc, SquareSummableGrading.thi_100, SquareSummableGrading.projection_mul_spectral_sum]
  simp [ha]

theorem projection_mul_eq_zero_of_weight {c a : ℤ} (h : res_100 f ≤ G.weight_lt_of_boundary_bound c) (ha : c ≤ a) : G.π a * f = 0 :=
  projection_mul_eq_zero G (h.trans (G.symmetric_theta_factorization c).le) (by simpa using ha)

theorem projection_mul_eq_zero_of_lt {c a : ℤ} (h : res_100 f ≤ G.finrank_le_sum_local_contributions c) (ha : a < c) : G.π a * f = 0 :=
  projection_mul_eq_zero G (h.trans (G.local_contribution_eq_tail_norm c).le) (by simpa using ha)

theorem projection_sandwich_eq_smul (φ ψ : ℤ → K) (f : M.toint_102.admissible_endomorphisms) (a b : ℤ) :
    G.π a * (G.fif_100 φ * f * G.fif_100 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.projection_mul_spectral_sum, smul_mul_assoc]
  rw [mul_assoc _ (G.fif_100 ψ), G.spectral_sum_mul_projection, mul_smul_comm, smul_smul]

theorem stab_of_step (φ : ℤ → K) (j : ℤ) : Stab (G.fif_100 φ) (G.finrank_le_sum_local_contributions j) := by
  refine G.sta_104 (fun i => ?_) φ
  show (G.finrank_le_sum_local_contributions j).transform_submodule (G.π i) ≤ G.finrank_le_sum_local_contributions j
  rw [G.transform_tail_eq_supremum]
  refine iSup₂_le fun l hl => ?_
  rw [G.graded_projection_mul]
  split_ifs
  exacts [G.restrict_representation_le (by omega), (support_eq_bot_iff_1.2 rfl).trans_le bot_le]

theorem weight_eq_contribution_neg (i : ℤ) : G.aeval_map_subring.weight_lt_of_boundary_bound i = G.finrank_le_sum_local_contributions (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.restrict_representation_le (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [SquareSummableGrading.aeval_map_subring]))
theorem dual_projection_neg_sub_one (i : ℤ) : G.aeval_map_subring.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem reflected_grading_apply (φ : ℤ → K) : G.aeval_map_subring.fif_100 φ = G.fif_100 fun i => φ (-i - 1) := G.aeval_map_subring.ext_of_mul_proj_eq fun i => by
  simp [SquareSummableGrading.spectral_sum_mul_projection, SquareSummableGrading.aeval_map_subring]

theorem rank_sub_succ_eq_restriction (i : ℤ) : Fin_101.eta_100 (G.finrank_le_sum_local_contributions i) - Fin_101.eta_100 (G.finrank_le_sum_local_contributions (i + 1)) = Fin_101.eta_100 (res_100 (G.π i)) := by
  rw [G.local_contribution_eq_tail_norm, G.local_contribution_eq_tail_norm, neg_lt_multiplier_im, neg_lt_multiplier_im, neg_lt_multiplier_im, eq_add_of_sub_eq (G.tail_projection_sub_successor i),
    Fin_101.rank_add_orthogonal_idempotents (G.idem i) (G.frame_matrix_idempotent (Set.Ici (i + 1))) (by simp [SquareSummableGrading.thi_100, SquareSummableGrading.projection_mul_spectral_sum])
      (by simp [SquareSummableGrading.projection_sum_mul_projection])]
  ring

theorem fraction_ring_product_criterion {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.weight_lt_of_boundary_bound i)) :
    ∃ G' : SquareSummableGrading M, (∀ i, G'.finrank_le_sum_local_contributions i = P i) ∧ ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i := by
  have h_loc_5679 : ∀ i, Fin_101.eta_100 (P i) = Fin_101.eta_100 (G.finrank_le_sum_local_contributions i) := fun i => by
    linarith [Fin_101.add_of_is_compl (c i), Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero i)]
  have small : ∀ H : SquareSummableGrading M, Tendsto (fun i => Fin_101.eta_100 (H.finrank_le_sum_local_contributions i)) atTop (𝓝 0) := fun H => by
    simpa only [H.local_submodules_intersection_eq_bot, Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero] using CompleteValuedLattice.tendsto_val_iinf H.local_rank_antitone
  refine SquareSummableGrading.antitone_rank_difference_bound anti G.boundary_weight_monotone c ?_ ?_ (by simpa only [h_loc_5679, rank_sub_succ_eq_restriction G] using G.sq)
  · refine top_le_iff.1 (Fin_101.le_of_eventually_le_sup_vanishing (small G.aeval_map_subring) (.of_forall fun i => ?_))
    rw [SquareSummableGrading.dual_tail_eq_negative_weight, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 (ge_of_tendsto (small G)
      (.of_forall fun i => (Fin_101.ratio_multiplier_mono (iInf_le P i)).trans (h_loc_5679 i).le))

section Pair
variable {G} {G' : SquareSummableGrading M} (h : ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i)
include h

theorem projection_mul_eq_zero_of_lt_2 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  projection_mul_eq_zero_of_weight G ((G'.representation_le_weight_of_lt hab).trans (h a).le) le_rfl

private theorem projection_mul_eq_zero_of_lt_1 {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  projection_mul_eq_zero_of_weight G' ((G.representation_le_weight_of_lt (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem projection_mul_projection_mul_self (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (mul_eq_mul_projection_mul G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [projection_mul_eq_zero_of_lt_2 h hd]
  · simp [mul_assoc, projection_mul_eq_zero_of_lt_1 h hd]

variable {u w : M.toint_102.admissible_endomorphisms} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mul_eq_one_of_support (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.ext_of_mul_proj_eq fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, projection_mul_projection_mul_self h]

theorem transform_rank_step (i : ℤ) : (G.finrank_le_sum_local_contributions i).transform_submodule u = G'.finrank_le_sum_local_contributions i := by
  obtain ⟨w, hw⟩ := G'.exi_105 G.π
  have h_loc_2805 := Fin_101.add_of_is_compl (G'.is_compl_step_of_mass_zero i)
  rw [h i] at h_loc_2805
  refine Fin_101.eq_of_le_of_rank_ge ?_ ?_
  · rw [G.transform_tail_eq_supremum]
    exact iSup₂_le fun l hl => by rw [hu]; exact (restriction_mul_le_left _ _).trans (G'.restrict_representation_le hl)
  · calc Fin_101.eta_100 (G'.finrank_le_sum_local_contributions i) = Fin_101.eta_100 (((G.finrank_le_sum_local_contributions i).transform_submodule u).transform_submodule w) := by
          rw [← int_102.Sub.transform_submodule_mul, mul_eq_one_of_support h hu hw, int_102.Sub.transform_submodule_one]
          linarith [Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero i)]
      _ ≤ _ := Fin_101.bounded_ratio_of_endomorphism _ _

theorem projection_mul_projection_eq_zero {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, projection_mul_eq_zero_of_lt_2 h hab, zero_mul]
theorem projection_diagonal_eq_self (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, projection_mul_projection_mul_self h]

omit hu in
theorem projection_comparison_eq_zero (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine product_eq_zero G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.ske_100 a d (by omega)]
  · simp [mul_assoc, projection_mul_eq_zero_of_lt_1 h hd]
end Pair

end Ari_102.PrimeLocalAnalysis.IntegerSetLimit
