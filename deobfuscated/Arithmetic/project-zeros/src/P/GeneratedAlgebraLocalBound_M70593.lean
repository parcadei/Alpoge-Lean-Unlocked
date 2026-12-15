module

public import P.PadicPointProximity_M70871
public import P.PrimeProjectionErrorBound_M17862
public import P.DistNormalizeLeOfZero_M88122
public import P.ExistsDerivationOverAlgebraicExtension_M42796

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem generated_algebra_local_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : PadicPointProximity w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, isi_100 (x P) ≤ ν) : isi_100 y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, has_independent_restrictions, h_loc_22551⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) has_independent_restrictions
  set G := ω.S.filter (fun P => dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have h_loc_13771 : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold indexed_polynomial_family_parameter_condition.hol_101 at h_loc_22551
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.sum_fiber_eq_sum_sigma
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert h_loc_22551 using 2
    linarith
  have h_loc_18931 : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, hle_118⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) h_loc_18931 (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨h_loc_14536, hdist, h_loc_10126⟩ : P ∈ ω.S ∧ dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have h_loc_5630 : g P ≤ 2 * e := le_of_mul_le_mul_left hle_118 h_loc_10126
  have hSp : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 h_loc_14536)
  have h_le_1814 : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
  have h_le_8298 : Ari_102.paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact (w.A.res P).mass
  have hyc : isi_100 y = isi_100 y.exists_maximal_ideal_of_valuation := by
    have h1 := Mri_100.centered_norm_sq h_le_1814 y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : isi_100 y = isi_100 (w.dist_le_of_rare_residue_error P y).exists_maximal_ideal_of_valuation := by
    rw [hyc, w.residue_map_eq_of_prime hSp]
    unfold com_125.Field.MaskedCoefficientBounds.map_105
    exact (com_125.Field.PrimeIdealModel.valuation_norm_eq (w.res (w.pair_of_node_eq_some P hSp)) y).symm
  have h_loc_16003 : isi_100 (w.dist_le_of_rare_residue_error P y) ≤ isi_100 (x P) + dist (w.dist_le_of_rare_residue_error P y) (x P) := by
    unfold MetricCone.isi_100
    linarith [dist_triangle (w.dist_le_of_rare_residue_error P y) (x P) 0]
  calc isi_100 y = isi_100 (w.dist_le_of_rare_residue_error P y).exists_maximal_ideal_of_valuation := hy1
    _ ≤ isi_100 (w.dist_le_of_rare_residue_error P y) := Mri_100.size_le_of_bounded_filtration h_le_8298 _
    _ ≤ isi_100 (x P) + dist (w.dist_le_of_rare_residue_error P y) (x P) := h_loc_16003
    _ ≤ ν + (g P + δ) := add_le_add (hx P h_loc_14536) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
