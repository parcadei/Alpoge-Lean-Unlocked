import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialRoots_1

open Polynomial IntermediateField

variable {k F k' : Type} [Field k] [Field F] [Algebra k F] [Field k']

theorem finite_extension_of_rational_function_field (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (adjoin k {x}) F) :
    letI := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
    Algebra.IsAlgebraic k[X] F := by
  let _ := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  set K0 := adjoin k {x}
  let x0 : K0 := ⟨x, mem_adjoin_simple_self k x⟩
  let _ : Algebra k[X] K0 := (aeval x0 : k[X] →ₐ[k] K0).toRingHom.toAlgebra
  have hT : IsScalarTower k[X] K0 F := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval x p = ((aeval x0 p : K0) : F)
    rw [← Subalgebra.aeval_coe]
  have : Algebra.IsAlgebraic k[X] K0 := ⟨fun y => by
    obtain ⟨r, s, hy⟩ := (mem_adjoin_simple_iff k (y : F)).1 y.2
    by_cases hs : s = 0
    · have : y = 0 := by
        apply Subtype.ext
        simp [hy, hs]
      rw [this]
      exact isAlgebraic_zero
    · have hs' : aeval x s ≠ 0 := fun h => hx ⟨s, hs, h⟩
      refine ⟨C s * X - C r, fun h => hs ?_, ?_⟩
      · simpa using congrArg (Polynomial.coeff · 1) h
      · apply Subtype.ext
        change ((aeval y (C s * X - C r) : K0) : F) = 0
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        have e : ∀ p : k[X], ((algebraMap k[X] K0 p : K0) : F) = aeval x p := fun p => by
          exact (IsScalarTower.algebraMap_apply k[X] K0 F p).symm
        push_cast [e]
        rw [hy, mul_div_cancel₀ _ hs', sub_self]⟩
  exact Algebra.IsAlgebraic.trans k[X] K0 F

variable (k')

abbrev polynomial_field_space : Type := AlgebraicClosure (RatFunc k')

def rational_algebra_element : polynomial_field_space k' := algebraMap (RatFunc k') (polynomial_field_space k') RatFunc.X

theorem transcendental_rational_parameter : Transcendental k' (rational_algebra_element k') := by
  rw [rational_algebra_element, transcendental_algebraMap_iff (algebraMap (RatFunc k') (polynomial_field_space k')).injective]
  exact RatFunc.transcendental_X

variable {k'}

def polynomial_to_rational_map (i : k →+* k') : k[X] →+* polynomial_field_space k' :=
  eval₂RingHom ((algebraMap k' (polynomial_field_space k')).comp i) (rational_algebra_element k')

theorem induced_ring_map_injective (i : k →+* k') : Function.Injective (polynomial_to_rational_map i) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : aeval (rational_algebra_element k') (p.map i) = 0 := by
    rw [aeval_def, eval₂_map]
    exact hp
  by_contra hp0
  exact transcendental_rational_parameter k' ⟨p.map i, fun h0 => hp0 (Polynomial.map_injective i i.injective
    (by rw [h0, Polynomial.map_zero])), h⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialRoots_1

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open Polynomial IntermediateField PolynomialRoots_1

theorem absolute_value_condition_holds : place_estimate_1 := by
  intro _ k F _ _ _ hC k' _ _ i
  obtain ⟨x, hx, hfin⟩ := hC.group_scheme_of_fiber_conditions
  let _ := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  let _ : Algebra k[X] (polynomial_field_space k') := (polynomial_to_rational_map i).toAlgebra
  have := finite_extension_of_rational_function_field x hx hfin
  have : Module.IsTorsionFree k[X] F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((transcendental_iff_injective).mp hx)
  have : Module.IsTorsionFree k[X] (polynomial_field_space k') :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (induced_ring_map_injective i)
  let j : F →ₐ[k[X]] polynomial_field_space k' := IsAlgClosed.lift
  have hj : ∀ p : k[X], j (aeval x p) = polynomial_to_rational_map i p := fun p => j.commutes p
  let F' := adjoin k' (Set.range j)
  let j' : F →+* F' := (j : F →+* polynomial_field_space k').codRestrict F'.toSubfield
    fun f => subset_adjoin k' _ ⟨f, rfl⟩
  refine ⟨F', inferInstance, inferInstance, j', ⟨fun a => ?_, ?_, ⟨x, ?_⟩⟩⟩
  · apply Subtype.ext
    change j (algebraMap k F a) = algebraMap k' (polynomial_field_space k') (i a)
    rw [← aeval_C x a, hj]
    simp [polynomial_to_rational_map]
  · have hm := adjoin_map k' (Set.range j') F'.val
    have hr : F'.val '' Set.range j' = Set.range j := by
      ext y
      simp [j']
    rw [hr] at hm
    rw [eq_top_iff]
    intro y _
    have hy : (y : polynomial_field_space k') ∈ (adjoin k' (Set.range j')).map F'.val := by
      rw [hm]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [show z = y from Subtype.ext hzy] at hz
  · rw [← transcendental_algebraMap_iff (algebraMap F' (polynomial_field_space k')).injective]
    change Transcendental k' (j x)
    rw [← aeval_X (R := k) x, hj]
    simpa [polynomial_to_rational_map] using transcendental_rational_parameter k'

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
