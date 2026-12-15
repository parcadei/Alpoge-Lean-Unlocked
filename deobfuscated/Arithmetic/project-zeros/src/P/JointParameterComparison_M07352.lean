module

public import P.PairedCoordinateValue_M45825
import P.SumCharacterEqJointCondition_M34807
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.SiegelUniformizationCompEquiv_M13429

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem joint_parameter_comparison (w : Quantitative_1.FlatUltrafilterModel L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : characteristic_locus → Γ} {T' : characteristic_locus → Δ}
    (hT : siegel_uniformization_1 (exi_114 T T')) {x x' u u' : w.W.M.F} (hx : bou_100 T x) (hx' : bou_100 T x') (hu : bou_100 T' u)
    (hu' : bou_100 T' u') (h_loc_6434 : mem_polar_cone_1 x) (h_loc_20992 : mem_polar_cone_1 x') (h_loc_12846 : mem_polar_cone_1 u) (h_loc_22953 : mem_polar_cone_1 u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ matrix_family_bilinear_form (x ⊞₂ u) (x' ⊞₂ u') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form u u' := by
  haveI := w.toExt.is_dense_of_hypotheses
  have hI := FiniteAverages.indep_of_joint_uniformization hT
  have hxx' : mem_polar_cone_1 (x ⊞₂ x') :=
    ((com_125.Field.Quantitative_1.GaloisOrbit_5.bounded_polar_box_cone w.toMaskedCoefficientBounds T).box x ⟨hx, h_loc_6434⟩ x' ⟨hx', h_loc_20992⟩).2
  obtain ⟨-, hip, height_bound_scaled_monomial⟩ := polar_cone_of_indep (W := w.W) hI h_loc_6434 h_loc_20992 hxx' hx hx' hu hu'
  exact ⟨height_bound_scaled_monomial, hip⟩

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions

end
