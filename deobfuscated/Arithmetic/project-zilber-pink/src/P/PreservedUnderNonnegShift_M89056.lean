module
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.DistResidueMapLe_M30227

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

theorem IndexedClassPresentation.mono {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : characteristic_locus → ZMod q} {x : w.A.M.F}
    {e e' τ τ' ε ε' : ℝ} (h : w.IndexedClassPresentation ω n a X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    w.IndexedClassPresentation ω n a X x e' τ' ε' := by
  unfold IndexedClassPresentation indexed_polynomial_family_parameter_condition.hol_101 at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem IndexedClassPresentation.indexed_presentation_of_dist_le {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : characteristic_locus → ZMod q} {x x' : w.A.M.F}
    {e τ ε r : ℝ} (h : w.IndexedClassPresentation ω n a X x e τ ε) (hx : dist x x' ≤ r) : w.IndexedClassPresentation ω n a X x' (e + r) τ ε := by
  unfold IndexedClassPresentation indexed_polynomial_family_parameter_condition.hol_101 at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.A.map_105 P x') (w.con_100 P n a E)
        ≤ dist (w.A.map_105 P x') (w.A.map_105 P x) + dist (w.A.map_105 P x) (w.con_100 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (dist_map_to_residue_field_le P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem EquivariantApproximation.mono {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.EquivariantApproximation ω q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.EquivariantApproximation ω q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix, fun X hX => ?_, fun X hX => IndexedClassPresentation.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem EquivariantApproximation.preserved_under_nonneg_shift {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.EquivariantApproximation ω q n a R B e τ ε) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) : mem_polar_cone_1 (ζ.Y X) := by
  exact mem_polar_cone_of_action_eq_zero (ζ.mean X hX)

theorem EquivariantApproximation.equivariant_filtration_assignment_of_approx {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.EquivariantApproximation ω q n a R B e τ ε) : EquivariantFiltrationAssignment ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.preserved_under_nonneg_shift w hE⟩

end FlatUltrafilterModel

end com_125
