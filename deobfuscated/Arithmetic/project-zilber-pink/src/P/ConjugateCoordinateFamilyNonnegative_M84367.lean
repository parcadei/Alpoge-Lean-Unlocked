module
public import P.UltrafilterGaloisBounds_M67883
public import P.FieldMeasureOfBallScale_M89979

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.GaloisMeasureFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem family_bound_zero (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem ball_multiplicity_le_one (g : FiniteSetWithZeroAndFinset) (n iA is_term_binary_apply j i : ℕ) : (interval_rank_one_bounds g n iA is_term_binary_apply j).f i ≤ 1 := by
  unfold interval_rank_one_bounds
  split_ifs
  · simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices]
    split_ifs <;> omega
  · simp [rank_one_bounds]

theorem iterated_index_le (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : iterated_index_bound n iL f j i ≤ f i := by
  unfold iterated_index_bound
  split_ifs <;> omega

theorem conjugate_coordinate_family_nonnegative {g : FiniteSetWithZeroAndFinset} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (PadicComplexValuation L)} (iA is_term_binary_apply : κ → ℕ)
    (S : κ → ValuativeRankOneBounds g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : nonnegative_function_family_bound n (conjugate_weight_family (Ps := Ps) g σ n iA is_term_binary_apply S (Sum.inr x, τ')) := by
  simp only [conjugate_weight_family]
  split_ifs with hσ
  · exact family_bound_zero n
  · refine ValuativeRankOneBounds.concatenate_intervals_bound_1 _ fun i => ?_
    have h1 := ball_multiplicity_le_one g n (iA x.2.1) (is_term_binary_apply x.2.1) (x.2.2.1 + 1) i
    have h2 := (iterated_index_le n (ball_index_bound g (iA x.2.1) (place_index x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [truncated_geometric_transform, conjugate_bound_family, rank_one_bounds]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem ball_bound_conjugate_weight {g : FiniteSetWithZeroAndFinset} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (PadicComplexValuation L)} (iA is_term_binary_apply : κ → ℕ)
    (S : κ → ValuativeRankOneBounds g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (finite_ball_data_1 g T).is_ball_bound (conjugate_weight_family (Ps := Ps) g σ n iA is_term_binary_apply S (Sum.inr x, τ')) := by
  simp only [conjugate_weight_family]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact ball_bound_change_scale (ValuativeRankOneBounds.interval_condition_of_affine_relation _)

theorem conjugate_weight_apply {g : FiniteSetWithZeroAndFinset} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (PadicComplexValuation L)} (iA is_term_binary_apply : κ → ℕ)
    (S : κ → ValuativeRankOneBounds g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    conjugate_weight_family (Ps := Ps) g σ n iA is_term_binary_apply S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [conjugate_weight_family]
  split_ifs with hσ
  · simp
  · exact ValuativeRankOneBounds.concatenate_intervals_le_one _ m μ

theorem conjugate_weight_of_multiplicity_le {g : FiniteSetWithZeroAndFinset} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (PadicComplexValuation L)} (iA is_term_binary_apply : κ → ℕ)
    (S : κ → ValuativeRankOneBounds g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    conjugate_weight_family (Ps := Ps) g σ n iA is_term_binary_apply S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [conjugate_weight_family, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := truncated_transform_last g σ n (iA α) (is_term_binary_apply α) (ball_index_bound g (iA α) (place_index (p : PadicComplexValuation L))) (S α) (hS α) τ'
    funext m μ
    simp only [ValuativeRankOneBounds.concatenate_intervals, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.GaloisMeasureFamily
