import P.DisjointAverageNormDistBounds_M97399
import P.EtaleSolutionProductRatio_M00745
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem

theorem homogeneous_relations_change_basis : bounded_splitting_with_affine_relations := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC blo_104
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * exists_section_derivative_matrix D h) / exists_section_derivative_matrix D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * exists_section_derivative_matrix D h) / exists_section_derivative_matrix D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff blo_104]
    exact AdditiveMatrixSums.cartier_monomial_mul_jacobian hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨AdditiveMatrixSums.cartier_of_monomial_formula hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ blo_104]⟩

end ValuedFieldExtensions_3.DifferentialGeneratingSystem
