import P.ValuationPowDegreeLeOfTotalDegreeLe_M93737

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField

structure GeneratingFieldBaseChange {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (i : k →+* k') (j : F →+* F') : Prop where
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  gen : adjoin k' (Set.range j) = ⊤
  free : ∃ x, Transcendental k' (j x)

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def derivation_vanishes_on_generated_field : IntermediateField ℂ Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), GeneratingFieldBaseChange i.toRingHom j → GeneratingFieldBaseChange e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

structure DifferentialCoordinateSystem (g : ℕ) : Prop where
  has_100 : IsCurveFunctionField Ω F
  integral_basis_comparison : prime_matrix_condition_of_siegel_geometry Ω F = g
  dim : Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ)
  alg : Algebra.IsAlgebraic (derivation_vanishes_on_generated_field Ω F) Ω

def field_integer_hypothesis : Prop :=
  ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F), DifferentialCoordinateSystem Ω F g

def field_integer_condition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F],
  2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → (derivation_vanishes_on_generated_field Ω F).FG ∧ Algebra.trdeg ℂ (derivation_vanishes_on_generated_field Ω F) ≤ (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ)

end w_arith.IntermediateFieldIndependence_2
