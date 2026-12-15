import P.PolynomialConditionOfAuxiliaryBounds_M75506

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def weighted_homogeneous_witt_coeff_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).coeff j ∈
      weighted_polynomial_subspace p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (w l : ℝ))
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ExplicitBounds_1.PolynomialGrowthBounds
