import P.EquivariantCoordinateAlgebra_M95339

namespace int_106.mv_polynomial_differential_condition

open Filter Height

theorem mem_range_of_fixed_by_aut_1 (k : Equ_100) {z : Alg_100} (h : ∀ g : compatible_group_actions k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end int_106.mv_polynomial_differential_condition
