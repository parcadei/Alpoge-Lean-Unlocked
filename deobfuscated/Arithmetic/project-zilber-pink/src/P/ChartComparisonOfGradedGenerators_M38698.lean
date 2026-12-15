module
public import P.ExistsAdjoinCoeffsOfValuationCover_M41085

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem rank_sup_le_card_mul {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, Fin_101.eta_100 (A j) ≤ c) : Fin_101.eta_100 (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fin_101.bottom_weight_eq_zero]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [Fin_101.sup_bound_le_add (A j) (s.sup A), h j]

namespace GradedOperatorFamilies
variable (S : GradedOperatorFamilies M) (N : ℕ)

def chart_comparison_of_graded_generators : M.Sub Unit := ⨆ i, ((S.toSquareSummableGrading.finrank_le_sum_local_contributions N).transform_submodule (S.u 1)).transform_submodule (S.π i)

theorem generators_eq_sup_ranges : S.chart_comparison_of_graded_generators N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, res_100 (S.U m * S.π l) := by
  rw [chart_comparison_of_graded_generators, S.toSquareSummableGrading.upper_contribution_eq_closed_tail, S.graded_shift_relations_of_family.iSup_transform_eq_iSup_restrict]

theorem chart_comparison_eq_iSup_restrict : S.chart_comparison_of_graded_generators N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, res_100 (S.V m * S.π l) := by
  rw [chart_comparison_of_graded_generators, S.join, S.toSquareSummableGrading.lower_contribution_eq_open_head, S.finite_cover_of_zero_mem.iSup_transform_eq_iSup_restrict]

theorem uniform_test_bounds_infinite [Infinite K] : S.UniformTestBounds (S.chart_comparison_of_graded_generators N) := by
  have hU := S.graded_shift_relations_of_family.orbit_sup_stable (Set.Ici (N : ℤ))
  have hV := (S.finite_cover_of_zero_mem.orbit_sup_stable (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.generators_eq_sup_ranges N ▸ hU.1 i, fun l => ⟨S.generators_eq_sup_ranges N ▸ hU.2 l, S.chart_comparison_eq_iSup_restrict N ▸ hV l⟩⟩

theorem positive_piece_le_chart : S.toSquareSummableGrading.finrank_le_sum_local_contributions N ≤ S.chart_comparison_of_graded_generators N := by
  rw [generators_eq_sup_ranges]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem negative_piece_le_chart : S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N) ≤ S.chart_comparison_of_graded_generators N := by
  rw [chart_comparison_eq_iSup_restrict]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.value_zero_1, one_mul]

theorem measure_neg_eq_measure_pos (i : ℤ) : Fin_101.eta_100 (S.toSquareSummableGrading.weight_lt_of_boundary_bound (-i)) = Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions i) := by
  rw [← eventually_bounded_unit_ratio (S.finite_cover_of_zero_mem.exists_adjoin_coeffs_of_valuation_cover 1), ← eventually_bounded_unit_ratio (S.graded_shift_relations_of_family.exists_adjoin_coeffs_of_valuation_cover 1) (S.toSquareSummableGrading.finrank_le_sum_local_contributions i)]
  exact congrArg Fin_101.eta_100 (S.join i).symm

theorem chart_measure_le_multiple : Fin_101.eta_100 (S.chart_comparison_of_graded_generators N) ≤ (2 * N + 2) * Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N) := by
  set P := (S.toSquareSummableGrading.finrank_le_sum_local_contributions N).transform_submodule (S.u 1)
  have hP : ∀ i, Fin_101.eta_100 (P.transform_submodule (S.π i)) ≤ Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N) := fun i =>
    (Fin_101.bounded_ratio_of_endomorphism _ _).trans (Fin_101.bounded_ratio_of_endomorphism _ _)
  have le : S.chart_comparison_of_graded_generators N ≤ S.toSquareSummableGrading.finrank_le_sum_local_contributions N ⊔ S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.transform_submodule (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((transform_le_restriction _ _).trans (S.toSquareSummableGrading.restrict_representation_le h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((transform_le_restriction _ _).trans (S.toSquareSummableGrading.representation_le_weight_of_lt h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.transform_submodule (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc Fin_101.eta_100 (S.chart_comparison_of_graded_generators N) ≤ _ := Fin_101.ratio_multiplier_mono le
    _ ≤ Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N) + Fin_101.eta_100 (S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N)) +
        (Finset.Ico (-N : ℤ) N).card * Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N) :=
      (Fin_101.sup_bound_le_add _ _).trans (add_le_add (Fin_101.sup_bound_le_add _ _) (rank_sup_le_card_mul _ _ hP))
    _ = _ := by rw [card, S.measure_neg_eq_measure_pos]; ring

theorem exists_chart_measure_le {ε : ℝ} (hε : 0 < ε) : ∃ N, Fin_101.eta_100 (S.chart_comparison_of_graded_generators N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.toSquareSummableGrading.tendsto_mul_tail_rank_zero.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.chart_measure_le_multiple N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (Fin_101.subspace_measure_nonneg_1 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N))]
end GradedOperatorFamilies
end Ari_102.PrimeLocalAnalysis
