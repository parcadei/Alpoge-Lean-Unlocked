import Mathlib

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor.SubmoduleIndependence

open Module
open scoped TensorProduct

theorem basis_extension_of_linear_independence {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (commuting_matrix_polynomial_relation : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (commuting_matrix_polynomial_relation ▸ le_rfl)
  let evaluate_at : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (evaluate_at i) = b' i := by
    intro i
    simp [ψ, evaluate_at, b', Algebra.TensorProduct.basis_apply]
  have coefficient_linear_map_3 : ψ.toLinearMap = (evaluate_at.equiv b' (Equiv.refl κ)).toLinearMap :=
    evaluate_at.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = evaluate_at.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun coefficient_linear_map_3 x
    rw [h]
    exact (evaluate_at.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor.SubmoduleIndependence
