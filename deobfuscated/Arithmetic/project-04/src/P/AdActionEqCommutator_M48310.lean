import P.Core_M92971
import P.RationalAdjointSpan_M70761
import P.PolynomialFieldCondition_M46152
import P.ExistsResidueSpecialization_M28273
import P.Core_M10333
import P.ContDiffAtComplexLinearApply_M26042
import P.ExistsUniformLocalOscillationBound_M55993
import P.DerivationAevalChainRule_M73753
import P.IsIntegralOfPrimeLocalTests_M07877
import P.MatrixSplittingConditions_M94898
set_option autoImplicit false
open Polynomial Filter IntermediateField E291425
open scoped ENNReal
noncomputable section
namespace PolynomialExtensions_1

def ad_action_eq_commutator (a : Alg_100) : ℝ := ValuedFieldExtensions_6.affineHeight_1 ![1, a]

def mem_and_fixed_by_compatible_automorphisms : Prop := ∀ (E L : Type) [Field E] [Algebra Alg_100 E] [IsCurveFunctionField Alg_100 E] [Field L] [Algebra Alg_100 L] [IsCurveFunctionField Alg_100 L]
  (φ : E →ₐ[Alg_100] L) (w : Place_1 Alg_100 L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin Alg_100 s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.domain_vector_condition (a - φ b) n) → exists_common_coordinate_indexing φ w = 1) ∧
  (exists_common_coordinate_indexing φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.domain_vector_condition (a - φ b) n) ∧
  ∀ (F : Alg_100[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin Alg_100 {x, x'} = ⊤ → w.valuation_pow_degree_le_of_total_degree_le x < 0 → w.valuation_pow_degree_le_of_total_degree_le x = -1

end PolynomialExtensions_1
