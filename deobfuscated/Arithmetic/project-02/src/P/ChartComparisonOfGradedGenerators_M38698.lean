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

theorem generators_eq_sup_ranges : S.chart_comparison_of_graded_generators N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, res_100 (S.U m * S.π l) := S.graded_shift_relations_of_family.iSup_transform_eq_iSup_restrict _

theorem chart_comparison_eq_iSup_restrict : S.chart_comparison_of_graded_generators N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, res_100 (S.V m * S.π l) := by
  rw [chart_comparison_of_graded_generators, S.join]
  exact S.finite_cover_of_zero_mem.iSup_transform_eq_iSup_restrict _

theorem uniform_test_bounds_infinite [Infinite K] : S.UniformTestBounds (S.chart_comparison_of_graded_generators N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [generators_eq_sup_ranges]
    exact (S.graded_shift_relations_of_family.orbit_sup_stable _).1 i
  · rw [generators_eq_sup_ranges]
    exact (S.graded_shift_relations_of_family.orbit_sup_stable _).2 l
  · rw [chart_comparison_eq_iSup_restrict]
    exact (S.finite_cover_of_zero_mem.orbit_sup_stable _).2 l

theorem positive_piece_le_chart : S.toSquareSummableGrading.finrank_le_sum_local_contributions N ≤ S.chart_comparison_of_graded_generators N := by
  rw [generators_eq_sup_ranges]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem negative_piece_le_chart : S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N) ≤ S.chart_comparison_of_graded_generators N := by
  rw [chart_comparison_eq_iSup_restrict]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.value_zero_1, one_mul])

theorem measure_neg_eq_measure_pos (i : ℤ) : Fin_101.eta_100 (S.toSquareSummableGrading.weight_lt_of_boundary_bound (-i)) = Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions i) := by
  rw [← eventually_bounded_unit_ratio (S.finite_cover_of_zero_mem.exists_adjoin_coeffs_of_valuation_cover 1), ← eventually_bounded_unit_ratio (S.graded_shift_relations_of_family.exists_adjoin_coeffs_of_valuation_cover 1) (S.toSquareSummableGrading.finrank_le_sum_local_contributions i)]
  exact congrArg Fin_101.eta_100 (S.join i).symm

theorem chart_measure_le_multiple : Fin_101.eta_100 (S.chart_comparison_of_graded_generators N) ≤ (2 * N + 2) * Fin_101.eta_100 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toSquareSummableGrading.finrank_le_sum_local_contributions N).transform_submodule (S.u 1)).transform_submodule (S.π i)
  have le : S.chart_comparison_of_graded_generators N ≤ S.toSquareSummableGrading.finrank_le_sum_local_contributions N ⊔ S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ res_100 (S.π i) := Sub.transform_submodule_mono _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toSquareSummableGrading.representation_le_of_mem (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toSquareSummableGrading.representation_le_of_mem (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := rank_sup_le_card_mul (Finset.Ico (-N : ℤ) N) P fun i =>
    (Fin_101.bounded_ratio_of_endomorphism _ _).trans (Fin_101.bounded_ratio_of_endomorphism _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [Fin_101.ratio_multiplier_mono le, Fin_101.sup_bound_le_add (S.toSquareSummableGrading.finrank_le_sum_local_contributions N ⊔ S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    Fin_101.sup_bound_le_add (S.toSquareSummableGrading.finrank_le_sum_local_contributions N) (S.toSquareSummableGrading.weight_lt_of_boundary_bound (-N)), S.measure_neg_eq_measure_pos N]

theorem exists_chart_measure_le {ε : ℝ} (hε : 0 < ε) : ∃ N, Fin_101.eta_100 (S.chart_comparison_of_graded_generators N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toSquareSummableGrading.tendsto_mul_tail_rank_zero.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := Fin_101.subspace_measure_nonneg_1 (S.toSquareSummableGrading.finrank_le_sum_local_contributions N)
  exact ⟨N, by nlinarith [S.chart_measure_le_multiple N]⟩
end GradedOperatorFamilies
end Ari_102.PrimeLocalAnalysis
