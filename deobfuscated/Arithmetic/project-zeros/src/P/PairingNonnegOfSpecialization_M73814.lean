module
public import P.PairingResidueWeights_M05742
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem pairing_nonneg_of_specialization {Γ : Type} {Y : characteristic_locus → Γ} (hY : Loc Y) {ξ ζ : scalar_extension_condition_1 p W.M}
    (hξ : ∀ s, bou_100 Y (ξ.exi_113 s)) (hζ : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) ζ) : 0 ≤ matrix_family_bilinear_form ξ ζ := by
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := TranscendentalParameter.tendsto_specialized_pairing (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := TranscendentalParameter.bilinear_form_le_specialization (ξ := TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (ξ.exi_113 s)) (η := ζ) (s := s)
  rw [TranscendentalParameter.recover_lattice_coordinate] at h1
  exact (hζ _ ((hξ s).parameter_condition_of_local hY)).trans h1

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
