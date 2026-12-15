module

public import P.ExistsBoundAfterMatrixMap_M80787
import P.BinaryMapHeightBound_M16174

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R]
theorem exists_surjective_order_representation (M : int_102.{u} R) (c : M.SubmodulePreorder) : ∃ (N : int_102.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  MatrixSubmodules.exists_surjective_order_representation M c
end int_102

end Ari_102
