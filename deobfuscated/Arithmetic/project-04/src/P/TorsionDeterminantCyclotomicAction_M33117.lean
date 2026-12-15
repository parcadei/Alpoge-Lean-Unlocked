module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

def torsion_determinant_cyclotomic_action : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, torsion_basis_condition_1 W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, galois_action_on_points W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end Corollaries_1
