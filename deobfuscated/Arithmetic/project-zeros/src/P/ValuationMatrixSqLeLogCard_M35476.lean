module
public import P.CombineResidueCoordinatesSpec_M58629
public import P.FinsetSumCharacterCongr_M50030
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268
public import P.ExistsUniformTraceBound_M17797
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.DenseRationalPlaceSystem_M32461

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem residue_counterexample_sum_eq_zero (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (B : FilteredNilpotentGenerators) :
    w.A.map_105 P (B.top w.A.toNormalizedMeasureAction) ⊞₂ w.A.map_105 P (B.exi_106 w.A.toNormalizedMeasureAction) = 0 := by
  have int_109 : B.Is (Quotient.mk'' : characteristic_locus → Quotient B.exists_complex_lattice_realization) := Setoid.ker_mk_eq B.exists_complex_lattice_realization
  have htop : w.A.map_105 P (B.top w.A.toNormalizedMeasureAction) = B.top (w.A.res P) := by
    rw [int_109.top, residue_map_valuation_matrix P int_109.exists_column_choice_for_det_product, ← int_109.top]
  have hneg : w.A.map_105 P (B.exi_106 w.A.toNormalizedMeasureAction) = B.exi_106 (w.A.res P) := by
    unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
    rw [map_to_residue_field_smul, DenseRationalPlaceSystem.map_to_residue_field_apply_of_eventual_model _ _ (eventual_residue_model_top _)]
  rw [htop, hneg, binary_sum_comm]
  exact PrimeIndexedMeasures.boundary_add_top_eq_zero (W := w.A.res P) B

theorem top_integral_eq (w : com_125.FlatUltrafilterModel) (B : FilteredNilpotentGenerators) : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) = isi_100 (B.top w.A.toNormalizedMeasureAction) := by
  have hnt : B.exi_106 w.A.toNormalizedMeasureAction ⊞₂ B.top w.A.toNormalizedMeasureAction = 0 := PrimeIndexedMeasures.boundary_add_top_eq_zero (W := w.A.toNormalizedMeasureAction) B
  have hsq : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + isi_100 (B.top w.A.toNormalizedMeasureAction) ^ 2 +
      2 * matrix_family_bilinear_form (B.exi_106 w.A.toNormalizedMeasureAction) (B.top w.A.toNormalizedMeasureAction) = 0 := by
    rw [← norm_add_sq_1, hnt, prime_local_map_zero]
    ring
  have hip := abs_bilinear_form_le_1 (B.exi_106 w.A.toNormalizedMeasureAction) (B.top w.A.toNormalizedMeasureAction)
  have has_independent_restrictions : -(isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) * isi_100 (B.top w.A.toNormalizedMeasureAction)) ≤
      matrix_family_bilinear_form (B.exi_106 w.A.toNormalizedMeasureAction) (B.top w.A.toNormalizedMeasureAction) := by
    linarith [neg_abs_le (matrix_family_bilinear_form (B.exi_106 w.A.toNormalizedMeasureAction) (B.top w.A.toNormalizedMeasureAction))]
  have h1 : (isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) - isi_100 (B.top w.A.toNormalizedMeasureAction)) ^ 2 ≤ 0 := by nlinarith
  have h2 : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) - isi_100 (B.top w.A.toNormalizedMeasureAction) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem valuation_matrix_sq_le_log_card (w : com_125.FlatUltrafilterModel) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : FilteredNilpotentGenerators) (Z : characteristic_locus → Γ)
    (hB : B.Is Z) (int_109 : siegel_uniformization_1 Z) (f : Γ → Δ) :
    isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.exists_column_choice_for_det_product
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := local_value_sq_eq hl
    _ ≤ H Z := entropy_le_of_observable hloc (FiniteMeasureModels.observable_relation_comp_1 Z f)
    _ = Real.log (Fintype.card Γ) := int_109.H

end ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1
