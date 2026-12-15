import Mathlib
import P.IsIntegralOfPrimeLocalTests_M19957
import P.OneMatrixAction_M43182

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem norm_one_tmul [FiniteDimensional K M] [IsGalois K M] (y : M) :
    isi_100 K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, arithmeticAction_1 K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [arithmeticAction_1, Algebra.TensorProduct.includeRight_apply]
  unfold isi_100
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
