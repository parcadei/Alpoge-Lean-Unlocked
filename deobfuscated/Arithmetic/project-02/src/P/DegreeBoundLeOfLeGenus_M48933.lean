import P.DifferentialCoordinateSystem_M76024

noncomputable section

namespace w_arith.ValuativeSubspaces

open IntermediateFieldIndependence_2 IntermediateField

def tower_intermediate_field (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] : IntermediateField k Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[k] Ω') (j j' : F →+* F'), GeneratingFieldBaseChange i.toRingHom j → GeneratingFieldBaseChange e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

def degree_bound_le_of_le_genus : Prop :=
  (∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IsCurveFunctionField Ω F], 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
    (tower_intermediate_field k Ω F).FG ∧ Algebra.trdeg k (tower_intermediate_field k Ω F) ≤ (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ)) ∧
  ∀ g ≥ 2, ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra k ℂ] [Algebra k Ω]
    [IsScalarTower k ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g → Algebra.trdeg k (tower_intermediate_field k Ω F) = (3 * g - 3 : ℕ) ∧
      (tower_intermediate_field k Ω F : Set Ω) ⊆ derivation_vanishes_on_generated_field Ω F ∧ Algebra.IsAlgebraic (adjoin ℂ (tower_intermediate_field k Ω F : Set Ω)) Ω

end w_arith.ValuativeSubspaces
