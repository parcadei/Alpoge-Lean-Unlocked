module
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Corollaries_1.Curves_1 (IsCurveFunctionField)
open scoped TensorProduct

def curve_function_field_tensor_self_is_domain : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → IsDomain (L ⊗[k] K)

def tensor_fraction_base_change : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → ∀ [IsDomain (L ⊗[k] K)], IsCurveFunctionField L (FractionRing (L ⊗[k] K))

def exists_tensor_fraction_derivation : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  [IsDomain (L ⊗[k] K)] (D₁ : Derivation k L L) (D₂ : Derivation k K K),
    ∃ D : Derivation k (FractionRing (L ⊗[k] K)) (FractionRing (L ⊗[k] K)),
      (∀ c : L, D (algebraMap (L ⊗[k] K) _ (c ⊗ₜ 1)) = algebraMap (L ⊗[k] K) _ (D₁ c ⊗ₜ 1)) ∧
      ∀ f : K, D (algebraMap (L ⊗[k] K) _ (1 ⊗ₜ f)) = algebraMap (L ⊗[k] K) _ (1 ⊗ₜ D₂ f)

end w_arith.tower_pairing_criterion
