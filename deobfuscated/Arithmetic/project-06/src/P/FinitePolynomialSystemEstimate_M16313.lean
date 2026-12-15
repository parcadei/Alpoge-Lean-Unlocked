import P.ModularBasisMatrixCondition_M55909

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1

namespace modular_basis_matrix_condition

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem single_weight_apply [DecidableEq ι] (a l : G.NormalizedWeightCoordinates dep) :
    ((Pi.single a (1 : witt_vector_ring p) : G.NormalizedWeightCoordinates dep → witt_vector_ring p) l).coeff 0 = (Pi.single a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) : G.NormalizedWeightCoordinates dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def finite_polynomial_system_estimate (c : ι → PrimeLocalAnalysis.padic_matrix_set_transform p) : (G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.padic_matrix_set_transform p) →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] (G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.padic_matrix_set_transform p) where
  toFun x α := x α + if α.2 then c α.1.matrix_evaluations_eq_on_domain * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem ker_finite_polynomial_system (c : ι → PrimeLocalAnalysis.padic_matrix_set_transform p) : LinearMap.ker (finite_polynomial_system_estimate (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [finite_polynomial_system_estimate] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [finite_polynomial_system_estimate, hf] using congrFun h (β, true)

end modular_basis_matrix_condition

open modular_basis_matrix_condition in
theorem modular_basis_matrix : modular_basis_matrix_condition := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α : G.NormalizedWeightCoordinates dep => Pi.single α (1 : witt_vector_ring p)) α l).coeff 0) =
      finite_polynomial_system_estimate (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) (G.NormalizedWeightCoordinates dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.exists_fraction_of_adjoin_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, single_weight_apply] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [finite_polynomial_system_estimate, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) (G.NormalizedWeightCoordinates dep)).linearIndependent.map'
    (finite_polynomial_system_estimate (dep := dep) fun i => (y i).coeff 0) (ker_finite_polynomial_system _)
  rw [← key] at h
  exact h

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
