module

public import P.FgAdjoinAndIsTranscendenceBasis_M41338

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegerSetLimit
variable {K : Type} [Field K] {M : Fin_101.{0} K} (G : SquareSummableGrading M) {f g : M.toint_102.admissible_endomorphisms}

theorem eq_of_projection_mul_eq (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_of_projections fun a => G.ext_of_mul_proj_eq (h a)

theorem mul_eq_sum_support_product (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (eq_zero_of_eventual_rank_bound G.tendsto_projection_remainder ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (Fin_101.rank_mul_le_both _ _).1.trans (Fin_101.rank_mul_le_both _ _).2

theorem mul_eq_mul_projection_mul (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [mul_eq_sum_support_product G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem product_eq_zero (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := mul_eq_sum_support_product G ∅ fun d _ => h d

theorem projection_mul_eq_zero {s : Set ℤ} (h : res_100 f ≤ res_100 (G.thi_100 s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent s)).1 h, ← mul_assoc, SquareSummableGrading.thi_100, G.projection_mul_spectral_sum, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem projection_mul_eq_zero_of_weight {c a : ℤ} (h : res_100 f ≤ G.weight_lt_of_boundary_bound c) (ha : c ≤ a) : G.π a * f = 0 :=
  projection_mul_eq_zero G (h.trans (G.symmetric_theta_factorization c).le) (by simpa using ha)

theorem projection_mul_eq_zero_of_lt {c a : ℤ} (h : res_100 f ≤ G.finrank_le_sum_local_contributions c) (ha : a < c) : G.π a * f = 0 :=
  projection_mul_eq_zero G (h.trans (G.local_contribution_eq_tail_norm c).le) (by simpa using ha)

theorem projection_sandwich_eq_smul (φ ψ : ℤ → K) (f : M.toint_102.admissible_endomorphisms) (a b : ℤ) :
    G.π a * (G.fif_100 φ * f * G.fif_100 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.fif_100 φ * f * G.fif_100 ψ) * G.π b = G.π a * G.fif_100 φ * f * (G.fif_100 ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.projection_mul_spectral_sum, G.spectral_sum_mul_projection, smul_mul_assoc, smul_mul_smul_comm]

theorem stab_of_step (φ : ℤ → K) (j : ℤ) : Stab (G.fif_100 φ) (G.finrank_le_sum_local_contributions j) :=
  (G.transform_tail_eq_supremum _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.spectral_sum_mul_projection]
    exact (int_102.Sub.transform_smul_le _ _ _).trans (G.restrict_representation_le hl))

theorem weight_eq_contribution_neg (i : ℤ) : G.aeval_map_subring.weight_lt_of_boundary_bound i = G.finrank_le_sum_local_contributions (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.restrict_representation_le (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [SquareSummableGrading.aeval_map_subring]))

theorem dual_projection_neg_sub_one (i : ℤ) : G.aeval_map_subring.π (-i - 1) = G.π i := by simp [SquareSummableGrading.aeval_map_subring]

theorem reflected_grading_apply (φ : ℤ → K) : G.aeval_map_subring.fif_100 φ = G.fif_100 fun i => φ (-i - 1) := G.ext_of_mul_proj_eq fun i => by
  rw [G.spectral_sum_mul_projection, ← dual_projection_neg_sub_one, G.aeval_map_subring.spectral_sum_mul_projection]

theorem rank_sub_succ_eq_restriction (i : ℤ) : Fin_101.eta_100 (G.finrank_le_sum_local_contributions i) - Fin_101.eta_100 (G.finrank_le_sum_local_contributions (i + 1)) = Fin_101.eta_100 (res_100 (G.π i)) := by
  have := Fin_101.rank_add_orthogonal_idempotents (G.idem i) (G.frame_matrix_idempotent (Set.Ici (i + 1)))
    (projection_mul_eq_zero G le_rfl (by simp)) (by rw [G.projection_sum_mul_projection, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.tail_projection_sub_successor i)] at this
  rw [G.local_contribution_eq_tail_norm, G.local_contribution_eq_tail_norm, neg_lt_multiplier_im, neg_lt_multiplier_im, neg_lt_multiplier_im, this, add_sub_cancel_right]

theorem fraction_ring_product_criterion {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.weight_lt_of_boundary_bound i)) :
    ∃ G' : SquareSummableGrading M, (∀ i, G'.finrank_le_sum_local_contributions i = P i) ∧ ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i := by
  have h_loc_5679 : ∀ i, Fin_101.eta_100 (P i) = Fin_101.eta_100 (G.finrank_le_sum_local_contributions i) := fun i => by
    linarith [Fin_101.add_of_is_compl (c i), Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero i)]
  refine SquareSummableGrading.antitone_rank_difference_bound anti G.boundary_weight_monotone c ?_ ?_ (by simpa only [h_loc_5679, rank_sub_succ_eq_restriction] using G.sq)
  · have lim := CompleteValuedLattice.tendsto_val_isup_of_monotone (a := fun i => G.finrank_le_sum_local_contributions (-i)) fun i j h => G.local_rank_antitone (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.finrank_le_sum_local_contributions, G.sup_local_contributions_eq_top] at lim
    exact Fin_101.eq_of_le_of_rank_ge le_top
      (le_of_tendsto' lim fun i => (h_loc_5679 (-i)).ge.trans (Fin_101.ratio_multiplier_mono (le_iSup P (-i))))
  · have lim := CompleteValuedLattice.tendsto_val_iinf G.local_rank_antitone
    rw [G.local_submodules_intersection_eq_bot, CompleteValuedLattice.val_bot] at lim
    exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 (ge_of_tendsto' lim fun i => (Fin_101.ratio_multiplier_mono (iInf_le P i)).trans (h_loc_5679 i).le)

section Pair
variable {G} {G' : SquareSummableGrading M} (h : ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i)
include h

theorem projection_mul_eq_zero_of_lt_2 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  projection_mul_eq_zero_of_weight G ((G'.representation_le_weight_of_lt hab).trans (h a).le) le_rfl

theorem projection_mul_projection_mul_self (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← mul_eq_mul_projection_mul G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [projection_mul_eq_zero_of_lt_2 h hd, zero_mul]
  · rw [mul_assoc, projection_mul_eq_zero_of_lt_2 (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toint_102.admissible_endomorphisms} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mul_eq_one_of_support (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.ext_of_mul_proj_eq fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, projection_mul_projection_mul_self h, one_mul]

theorem transform_rank_step (i : ℤ) : (G.finrank_le_sum_local_contributions i).transform_submodule u = G'.finrank_le_sum_local_contributions i := by
  rw [G.transform_tail_eq_supremum]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ restriction_mul_le_left _ _) ?_
  rw [hu]
  exact (congrArg res_100 (projection_mul_projection_mul_self (fun i => (h i).symm) l)).ge.trans (restriction_mul_le_left _ _)

theorem projection_mul_projection_eq_zero {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, projection_mul_eq_zero_of_lt_2 h hab, zero_mul]

theorem projection_diagonal_eq_self (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, projection_mul_projection_mul_self h]

omit hu in
theorem projection_comparison_eq_zero (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := product_eq_zero G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, projection_mul_eq_zero_of_lt_2 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.ske_100 a d hd, zero_mul, zero_mul]
end Pair

end Ari_102.PrimeLocalAnalysis.IntegerSetLimit
