module
public import P.LocalComponentLifting_M17457
public import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102

variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_eq_map_add_kernel (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).exi_108 t) (Y ⊓ (⊥ : T.Sub κ).exi_108 t) := by
  rw [T.toRelativeSubmoduleMeasure.rel_eq_map_add_kernel t h]
  congr 1
  refine T.toRelativeSubmoduleMeasure.rel_eq_of_inf_eq ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem mapped_relation_eq_base [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.toRelativeSubmoduleMeasure.mapped_relation_eq_base h X Y

end com_125.Field.NumberFieldPrimeSets
