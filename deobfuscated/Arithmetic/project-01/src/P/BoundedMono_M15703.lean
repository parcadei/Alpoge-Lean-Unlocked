import P.PadicComplexValuation_M96989
import P.ExistsMapOfConePreserving_M15872
set_option autoImplicit false

namespace ArithmeticPolynomials_5.C.PolynomialCoefficients_5
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem bounded_mono_3 (h : g ≤ g') (p : Bounded_1 g P) : Bounded_1 g' P := (block_diagonal_adjoint σ σ g g' P P).1 h p
theorem eq_zero_of_derivation_relation : Bounded_1 g (0 : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ g g 0 0).2.1
theorem bounded_one_mv_polynomial_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ 0 0 0 0).2.2.1 i
theorem bounded_one_1 : Bounded_1 0 (1 : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem bounded_sub_succ (p : Bounded_1 g P) (q : Bounded_1 g Q) : Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (block_diagonal_adjoint σ σ g g P (-Q)).2.2.2.2.2.1 p ((block_diagonal_adjoint σ σ g g Q Q).2.2.2.2.1 q)
theorem bounded_mul_add_bounds (p : Bounded_1 g P) (q : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := (block_diagonal_adjoint σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem bounded_pow_of_bounded (p : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) := (block_diagonal_adjoint σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem bounded_rename_of_bounded_1 (p : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) := (block_diagonal_adjoint σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem bounded_aeval (p : Bounded_1 g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) :=
  (block_diagonal_adjoint σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem bounded_sum_and_prod_3 [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, Bounded_1 g (f i)) :
    Bounded_1 (g + card τ) (∑ i, f i) ∧ Bounded_1 (card τ * g) (∏ i, f i) :=
  (block_diagonal_adjoint σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem bounded_det [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, Bounded_1 g (M i j)) :
    Bounded_1 (card τ * (g + card τ)) M.det := (block_diagonal_adjoint σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem bounded_sum_equiv_coeff {R : MvPolynomial (σ ⊕ τ) ℤ} (q : Bounded_1 g R) (a) : Bounded_1 g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (block_diagonal_adjoint σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end ArithmeticPolynomials_5.C.PolynomialCoefficients_5
