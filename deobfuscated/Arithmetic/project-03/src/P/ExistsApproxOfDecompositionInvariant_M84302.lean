import P.WittCoordinateLift_M82723

namespace PairedCoreHypotheses

open NumberField int_106
variable {K : Equ_100}

def TaggedMatrixPreservation.exists_approx_of_decomposition_invariant {w : Pad_200 K} (E : TaggedMatrixPreservation w) : Subgroup (compatible_group_actions K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev TaggedMatrixPreservation.preserves_tagged_data {w : Pad_200 K} (E : TaggedMatrixPreservation w) (g : compatible_group_actions K) : Prop := padic_automorphism_condition E.e 1 g.1

variable [NumberField K]
end PairedCoreHypotheses
