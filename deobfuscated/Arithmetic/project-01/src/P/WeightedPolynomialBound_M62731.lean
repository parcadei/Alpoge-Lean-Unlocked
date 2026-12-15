import P.ProjectiveKobayashiChain_M78943

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1.Quantitative_1

def WeightedPolynomialBound : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
  [Algebra.FiniteType ℤ A], ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
    IsSmoothForm_1 F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀

end SmoothHypersurfaces_1.Quantitative_1
