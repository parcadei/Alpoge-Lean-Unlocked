module
public import P.DistLeOfRareResidueError_M33057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private theorem residue_map_dist_le_1 (P : Nat.Primes) (x y : w.W.M.F) : dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P y) ≤ dist x y := by
  unfold dist_le_of_rare_residue_error
  split_ifs with hP
  · exact w.dist_map_to_residue_field_le _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem IndexedClassPresentation.mono {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.IndexedClassPresentation ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.IndexedClassPresentation ω n a β X x e' τ' ε' := by
  unfold IndexedClassPresentation indexed_polynomial_family_parameter_condition.hol_101 at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem IndexedClassPresentation.indexed_presentation_of_dist_le {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.IndexedClassPresentation ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.IndexedClassPresentation ω n a β X x' (e + r) τ ε := by
  unfold IndexedClassPresentation indexed_polynomial_family_parameter_condition.hol_101 at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.dist_le_of_rare_residue_error P x') (w.exists_derivation_over_algebraic_extension.con_100 P n a E)
        ≤ dist (w.dist_le_of_rare_residue_error P x') (w.dist_le_of_rare_residue_error P x) + dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (residue_map_dist_le_1 w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem EquivariantApproximation.mono {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.EquivariantApproximation ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.EquivariantApproximation ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.preserved_under_nonneg_shift, ζ.fix, fun X hX => ?_, fun X hX => IndexedClassPresentation.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.EquivariantApproximation ω β q n a R B e τ ε) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) : (ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  exact (ζ.preserved_under_nonneg_shift X hX).mul_volume_ball_le_lintegral_of_circle_average

theorem EquivariantApproximation.equivariant_filtration_assignment_of_approx {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.EquivariantApproximation ω β q n a R B e τ ε) : EquivariantFiltrationAssignment ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.preserved_under_nonneg_shift E hE⟩

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
