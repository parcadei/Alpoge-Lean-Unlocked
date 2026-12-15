module

public import P.DedekindExtensionCondition_M65650

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem is_fraction_ring_of_le {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def smooth_affine_target_data (m : AffineFunctionFieldModel L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : AffineFunctionFieldModel L K g :=
  haveI := m.isFractionRing
  { ring := R
    algebra_map_compatibility := hR
    isFractionRing := is_fraction_ring_of_le hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end AffineFunctionFieldModel

open AffineFunctionFieldModel in
theorem field_algebra_result : common_ring_extension_condition := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.algebra_map_compatibility m'.algebra_map_compatibility
  refine ⟨m.smooth_affine_target_data _ hfg le_sup_left, m'.smooth_affine_target_data _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end w_arith.AbelianHeights_1
