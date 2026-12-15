import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

def lift_generated_function {F E : Type} [Field F] [Field E] [Algebra F base_field] [Algebra E base_field]
    (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem algebra_map_restrict_eq {F E : Type} [Field F] [Field E] [Algebra F base_field] [Algebra E base_field]
    (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) : algebraMap E base_field (lift_generated_function h a) = algebraMap F base_field a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def generated_function_inclusion {F E : Type} [Field F] [Field E] [Algebra F base_field] [Algebra E base_field]
    (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) : F →+* E where
  toFun := lift_generated_function h
  map_one' := (algebraMap E base_field).injective (by rw [algebra_map_restrict_eq, map_one, map_one])
  map_mul' a b := (algebraMap E base_field).injective (by
    rw [algebra_map_restrict_eq, map_mul, map_mul, algebra_map_restrict_eq, algebra_map_restrict_eq])
  map_zero' := (algebraMap E base_field).injective (by rw [algebra_map_restrict_eq, map_zero, map_zero])
  map_add' a b := (algebraMap E base_field).injective (by
    rw [algebra_map_restrict_eq, map_add, map_add, algebra_map_restrict_eq, algebra_map_restrict_eq])

theorem finite_place_absolute_value_bound : factorial_absolute_height_bound := by
  intro finite_point_modification filtered_interpolant F _ _ _ E _ _ _ T h
  let : Algebra F E := (generated_function_inclusion h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have height_linear_forms_le : ∀ a : F, algebraMap E base_field (algebraMap F E a) = algebraMap F base_field a :=
    algebra_map_restrict_eq h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := filtered_interpolant F E
  choose S hS h_mem_2436 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F base_field a) = _
    rw [← height_linear_forms_le, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F base_field a) = _
    rw [← height_linear_forms_le, T.exists_finite_homogeneous_equations, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v wed_100 => (hS l v).2 wed_100)
  · intro φ
    rw [finite_point_modification F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v wed_100
      have eva_108 : φ (f v) ≠ 0 := right_ne_zero_of_mul wed_100
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, eva_108, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v wed_100 => by
        rw [(hS l v).1 wed_100]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, h_mem_2436 l, hrank]
      ring
    · intro l _ l' _ eva_108
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact eva_108 (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
