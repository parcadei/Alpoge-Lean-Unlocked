module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem valuation_compatible_derivation_extension [Algebra base_field ℂ] {F : Type} [Field F] [Algebra base_field F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : IntegralDifferentialBasis v T) (a : F →ₐ[base_field] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation base_field ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have aeval_smul_of_homogeneous_2 : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower base_field F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation base_field F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, aeval_smul_of_homogeneous_2]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, hlo_117⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential hlo_117
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, aeval_smul_of_homogeneous_2] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
