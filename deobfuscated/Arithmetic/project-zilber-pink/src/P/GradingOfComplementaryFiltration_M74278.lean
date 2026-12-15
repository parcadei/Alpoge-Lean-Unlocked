module

public import P.UniformTestBounds_M33961
public import P.MultiplierEqMinorCriterion_M90576
import P.GradedOperatorExpansion_M16939

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

omit [Infinite K] in
theorem grading_of_complementary_filtration (G : SquareSummableGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.weight_lt_of_boundary_bound i))
    (c₂ : ∀ i, IsCompl (P i) (G.finrank_le_sum_local_contributions (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K 1 1 n)) ≤ P (j - n)) :
    ∃ S : GradedOperatorFamilies M, S.toSquareSummableGrading = G ∧ (∀ i, (G.finrank_le_sum_local_contributions i).transform_submodule (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, finite_lattice_configuration (P i) (G.weight_lt_of_boundary_bound i) T) →
        (∀ i, finite_lattice_configuration (P i) (G.finrank_le_sum_local_contributions (-i)) T) → S.UniformTestBounds T := by
  have hl : ∀ i, G.aeval_map_subring.weight_lt_of_boundary_bound i = G.finrank_le_sum_local_contributions (-i) := IntegerSetLimit.weight_eq_contribution_neg G
  obtain ⟨U, u, hu⟩ := IntegerSetLimit.exists_residue_operator_lift G anti c₁ k₁
  obtain ⟨V, v, wed_100⟩ := IntegerSetLimit.exists_residue_operator_lift G.aeval_map_subring anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [IntegerSetLimit.reflected_grading_apply]; convert k₂ n j using 4; simp only [integer_indexed_coefficients]; ring_nf
  refine ⟨⟨G, U, V, u, v, hu.zero, wed_100.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, wed_100.add, fun i => by rw [hu.flag, ← G.dual_tail_eq_negative_weight, wed_100.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.trace_span_of_paired_scalars T hπ h₁ l, wed_100.trace_span_of_paired_scalars T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  · have := wed_100.deg (-i - l - 1) l; dsimp only [SquareSummableGrading.aeval_map_subring] at this; ring_nf at this ⊢; exact this
  · have := wed_100.low β (-i - l - 1) l; dsimp only [SquareSummableGrading.aeval_map_subring] at this; ring_nf at this ⊢; exact this
  · have := wed_100.up β (-i - 1) (-j - 1) (by omega); dsimp only [SquareSummableGrading.aeval_map_subring] at this; ring_nf at this
    exact this

end Ari_102.PrimeLocalAnalysis
