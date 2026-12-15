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
theorem grading_of_complementary_filtration (G : SquareSummableGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.weight_lt_of_boundary_bound i))
    (c₂ : ∀ i, IsCompl (P i) (G.finrank_le_sum_local_contributions (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K 1 1 n)) ≤ P (j - n)) :
    ∃ S : GradedOperatorFamilies M, S.toSquareSummableGrading = G ∧ (∀ i, (G.finrank_le_sum_local_contributions i).transform_submodule (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, finite_lattice_configuration (P i) (G.weight_lt_of_boundary_bound i) T) → (∀ i, finite_lattice_configuration (P i) (G.finrank_le_sum_local_contributions (-i)) T) →
        S.UniformTestBounds T := by
  obtain ⟨U, u, hu⟩ := IntegerSetLimit.exists_residue_operator_lift G anti c₁ k₁
  obtain ⟨V, v, wed_100⟩ := IntegerSetLimit.exists_residue_operator_lift G.aeval_map_subring anti (fun i => IntegerSetLimit.weight_eq_contribution_neg G i ▸ c₂ i) fun n j => by
    have : (fun i => integer_indexed_coefficients K (-1) 0 n (-i - 1)) = integer_indexed_coefficients K 1 1 n := funext fun i => by
      simp only [integer_indexed_coefficients]
      congr 2
      ring
    rw [IntegerSetLimit.reflected_grading_apply, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.aeval_map_subring.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, wed_100.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, wed_100.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.trace_span_of_paired_scalars T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, IntegerSetLimit.dual_projection_neg_sub_one] using wed_100.deg (-(i + l) - 1) l
  · simpa only [top, IntegerSetLimit.dual_projection_neg_sub_one] using wed_100.low β (-(i + l) - 1) l
  · simpa only [IntegerSetLimit.dual_projection_neg_sub_one] using wed_100.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.dual_tail_eq_negative_weight, wed_100.flag]
  · exact wed_100.trace_span_of_paired_scalars T (fun i => hT _) (fun i => IntegerSetLimit.weight_eq_contribution_neg G i ▸ h₂ i) l
end Ari_102.PrimeLocalAnalysis
