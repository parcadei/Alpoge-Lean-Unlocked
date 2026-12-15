module
public import P.JacobianMinor_M91794

@[expose] public section

namespace Corollaries_1.IntermediateFieldDerivations

open MvPolynomial

private lemma eval_mem_adjoin_variables {m : ℕ} {K : Type} [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) (p : MvPolynomial (Fin m) ℚ) :
    ψ p ∈ IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) := by
  apply IntermediateField.algebra_adjoin_le_adjoin
  have hp : p ∈ Algebra.adjoin ℚ (Set.range (X : Fin m → MvPolynomial (Fin m) ℚ)) := by
    rw [adjoin_range_X]
    trivial
  rw [show (Set.range fun j => ψ (X j)) = ψ '' Set.range X from Set.range_comp ψ X,
    Algebra.adjoin_image]
  exact ⟨p, hp, rfl⟩

theorem intermediate_field_relation_theorem : adjoin_specialized_variables_eq_top := by
  intro m P K _ _ ψ hψ
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := hψ.2 z
  exact div_mem (eval_mem_adjoin_variables ψ a) (eval_mem_adjoin_variables ψ b)

end Corollaries_1.IntermediateFieldDerivations
