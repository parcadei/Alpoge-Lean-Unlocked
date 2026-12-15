module

public import P.LocalSqErrorCutoffEstimate_M96896

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MeasuredSubspaces_1
open int_102 int_102.Sub Fin_101
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section IteratedIdealBounds
variable {M : int_102.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem quotient_tuple_mem_iff {S : (int_102.sq_le_sum_norm_pow_sq A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔
      (fun p : ι × κ => (x p.1).1 p.2) ∈ (product_index_submodule S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩
omit [Fintype ι] in
theorem differential_cover_transform (y : ι → (int_102.sq_le_sum_norm_pow_sq A B hBA).W) :
    ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩
end IteratedIdealBounds

variable {M : Fin_101.{u} R} (C : M.DescendingFiltration) {f : M.toint_102.admissible_endomorphisms} (hf : ∀ j, (C.c j).transform_submodule f ≤ C.c j)
include hf

end MeasuredSubspaces_1

end Ari_102
