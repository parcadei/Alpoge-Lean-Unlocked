import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.PeriodMatrixCompatibility_M53693
import P.AlgebraicRelationOfCofiniteSpecializat_M93208
import P.MapSubSumZsmul_M12677

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
  {j' : V (Fin g') →+ BoundedCoefficientFamily B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {π' : auxiliary_index_type (Fin g') →+ PairedCoreHypotheses.TranslatedThresholdFamily B}

theorem TorsionUniformization_1.hypersurface_bound_of_jacobian (h : TorsionUniformization_1 A X π) (h' : TorsionUniformization_1 B Y π') {ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g')}
    (l : period_matrix_compatibility X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily B, CommutingLefschetzData φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.ana_103
  obtain ⟨j', t', p'⟩ := h'.ana_103
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := t'.sg.exists_continuous_linear_equiv_uniformization
  have e1 : ∀ a, P'.symm (N *ᵥ P (chain_of_injective_reindexing a)) = chain_of_injective_reindexing (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : BoundedCoefficientFamily A e →+ BoundedCoefficientFamily B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.exists_theta_mem_mul_with_smul_identity)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := exists_preimage_of_multiple_mem one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (point_map_injective A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := is_algebraic_of_mul_le_span_pow f fun σ s => t.map_sub_sum_zsmul t' Y.dyadic_quadratic_valuation_bound (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => point_map_injective B e rfl (by rw [b, p, hf, e1, p'])⟩

end finite_place_sum.ControlledFiberMap

end
