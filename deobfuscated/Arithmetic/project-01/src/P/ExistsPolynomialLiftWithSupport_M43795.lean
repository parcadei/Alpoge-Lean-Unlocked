import P.InvariantSiegelFamily_M05671
set_option autoImplicit false

namespace ArithmeticPolynomials_5.B.PolynomialElimination_1
open MvPolynomial AlgebraicCoordinates_1 w_arith.V.EffectiveForm_1
open Fintype (card)

theorem exists_polynomial_lift_with_support {σ τ F : Type} [CommRing F] {e : ℕ} {s : σ → F} {t : τ → F} (f : σ → τ) (i : Function.Injective f) (k : ∀ a, t (f a) = s a) :
    Exceptional_1 e s → Exceptional_1 e t := fun ⟨H, a, b, c⟩ =>
  ⟨rename f H, (map_ne_zero_iff _ (rename_injective f i)).2 a, (block_diagonal_adjoint σ τ e e H H).2.2.2.2.2.2.2.2.2.1 b f, by
    rw [aeval_rename, show t ∘ f = s from funext k, c]⟩

end ArithmeticPolynomials_5.B.PolynomialElimination_1
