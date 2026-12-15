import P.ExistsChartForParameterFiber_M53953
import P.ResidueCongrMul_M67842

noncomputable section

namespace w_arith.ExtensionMatrices
namespace subfield_condition

open MvPolynomial Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

theorem map_partial_derivative_relation {σ F : Type} [Fintype σ] [Field F] [CharZero F] (φ : F →+* F)
    (P : MvPolynomial (σ ⊕ Unit) ℤ) (c r : σ → ℚ) {t t' w w' : F} (ht : φ t = t')
    (h : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inr ()) P) * w = 0)
    (h' : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * w' = 0)
    (eva_108 : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) ≠ 0) : φ w = w' := by
  have hφ : ∀ Q : MvPolynomial (σ ⊕ Unit) ℤ, φ (aeval (Sum.elim (fun j => (c j : F)) fun _ => t) Q) =
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') Q := fun Q => by
    rw [PolynomialExpansion_3.map_aeval_int]
    refine congrArg (fun s => aeval s Q) (funext fun i => ?_)
    rcases i with j | u
    · simp
    · simp [ht]
  have h2 := congrArg φ h
  simp only [map_add, map_sum, map_mul, hφ, map_ratCast, map_zero] at h2
  have hd : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * (φ w - w') = 0 := by
    linear_combination h2 - h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 hd).resolve_left eva_108)


end subfield_condition
end w_arith.ExtensionMatrices
