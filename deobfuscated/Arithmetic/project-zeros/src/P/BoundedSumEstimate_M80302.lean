module

public import P.HypersurfacePresentationInr_M57269
public import P.UniformizedPolarFamilyBound_M00967
public import P.UniformizationOfCompatibility_M82972

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

theorem bounded_sum_estimate (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q)
    (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') (hX : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses)
    (hT : ∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k))) (hA : SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q) :
    R.padic_family_element X = generated_field_element R X ⊞₂ differential_coordinate_element R X ∧ mem_polar_cone_1 (R.padic_family_element X) ∧ 0 ≤ exists_aeval_compatible_specialization R.equivariant_residue_model R.supp := by
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have hU : siegel_uniformization_1 fun o k => X k o := by
    have h1 : siegel_uniformization_1 (exi_114 (fun o k => X k o) (fun o b => SiegelGeometryCoreHypotheses b o)) := hX
    exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h1
  have hN : ∀ k, mem_polar_cone_1 (R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k)) := fun k =>
    R.ℛ.preserved_under_nonneg_shift (X k) (hT k) hA (R.uniformization_of_compatibility hX k)
  have hF : ∀ k, bou_100 (X k) (R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.uniformization_of_compatibility hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact EquivariantArithmeticFamily.polar_family_pairing_bound (Γ := fun _ => mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) hU _ hN hF
  · exact AuxiliaryParameterBounds.polar_cone_finset_sum GeneratedFunctionAlgebra.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.equivariant_residue_model p).exp_succ_sub_exp_nonneg
    simp only [Ext.log_place_weight]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
