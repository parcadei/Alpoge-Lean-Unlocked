import P.CompatibleLevelOperators_M49103
import P.ConstantSizeC_M35199
import P.CardCommonZerosLeOfNotDvd_M38318

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def witt_coordinate_submodule_1 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (j : ℕ) :
        Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ associated_submodule_2 p _ n k r ⊔ null p _ n k r τ γ U j) * weight_filtration_1 p _ _ 1 k
end

end w_arith.ConstantTuple_1
