import P.WeightedIrreducibilityBounds_M55354
import P.NormKroneckerEqMul_M95326
import P.ScalarTowerPolynomialComparison_M24865
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ArithmeticFunctionFamilies
open IntermediateField GT Set MvPolynomial
theorem addition_formula_derivatives (le : UniformPoints_1.multivariate_polynomial_condition_14) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → GeneralType_1 k W → IterateUpperBound (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, box_divisibility_of_separation cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := UniformPoints_1.IntegralFieldExtensions_3.norm_kronecker_eq_mul (hm σ).1 ((hm σ).2 k W UniformBounds_1.IntegralFieldExtensions_3.exists_iterate_stable_prime_subset ((trdeg_le_of_range_subset_adjoin j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem mat_100 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 δ X) : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end UniformPoints_1.ArithmeticFunctionFamilies
