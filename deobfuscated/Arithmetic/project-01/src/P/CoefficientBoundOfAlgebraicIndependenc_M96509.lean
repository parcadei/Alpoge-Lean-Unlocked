import P.ExistsMaximalIdealOfValuation_M55674
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.BigradedVariableIdeal
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k) {Ω : Type} [Field Ω] [Algebra k Ω]

def coefficient_bound_of_algebraic_independence (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ℕ := sSup {N | ∃ (m : ℕ) (u : Fin m → Ω), trdeg_of_independent_coordinate_polynomials Ψ (Set.range y) = m ∧
  (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
    N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.exists_bounded_conjugate_fields y)}
