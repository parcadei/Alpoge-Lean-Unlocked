module

public import P.PolynomialLocusNormSumBound_M98809
public import P.MapFinsetSum_M10057

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.CoreScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W)

theorem annihilator_relation_identity {Γ : Type} {B : FilteredNilpotentGenerators} {G : characteristic_locus → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.exi_102 (exists_annihilator_mod_principal c.W' B ϱ y) = exists_annihilator_mod_principal W B ϱ (c.exi_102 y) := by
  simp only [exists_annihilator_mod_principal, c.map_pair_add, c.map_nnreal_smul, FilteredNilpotentGenerators.exi_106, c.map_smul_residue, com_125.map_finite_coordinate_element c B.I,
    FilteredNilpotentGenerators.Is.top (W := c.W') hB, FilteredNilpotentGenerators.Is.top (W := W) hB, c.map_valuation_matrix_of_loc hG]

theorem transport_field_bound {r : ℕ} (B : Fin (r + 1) → FilteredNilpotentGenerators) {Γ : Fin (r + 1) → Type} {G : ∀ l, characteristic_locus → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.exi_102 (filtered_field_element c.W' B ϱ y) = filtered_field_element W B ϱ (c.exi_102 y) := by
  unfold filtered_field_element
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, annihilator_relation_identity c (hB k) (hG k)]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.CoreScaleBounds
