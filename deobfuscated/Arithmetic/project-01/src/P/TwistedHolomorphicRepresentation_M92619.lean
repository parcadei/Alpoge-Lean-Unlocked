import P.IntegralThetaFamily_M09421

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def period_lattice_term (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow k l) (EvenAutomorphicFunctionConditions W) z

structure IntegralPeriodEndomorphism (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, eve_101 W (v a) = M *ᵥ eve_101 W a
  integral : ∀ l, ∃ m, v (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier m

structure TwistedHolomorphicRepresentation (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ eve_101 W a) * f (eve_101 W a)) ∧ ∀ a b, v a ⬝ᵥ eve_101 W b = v b ⬝ᵥ eve_101 W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • exists_kernel_vector_or_bounded_multiplier l) x) * F (x + r ^ 2 • exists_kernel_vector_or_bounded_multiplier l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (torsion_card_le_degree_pow (r ^ i) l) ∈ R

end NumberFieldEmbeddings_1
