import Mathlib

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

noncomputable def arithmeticAction_1 (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom

noncomputable def tensor_units_aut (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (arithmeticAction_1 K M F τ).toMonoidHom

noncomputable def isi_100 [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, arithmeticAction_1 K M F τ x

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
