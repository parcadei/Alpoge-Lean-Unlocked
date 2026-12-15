module

public import P.CharacterEqZeroOfSubsingleton_M91716
public import P.CharacterMulInducedTrivial_M79939
public import P.ExistsFiniteBihomogeneousRelations_M77420

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module


theorem finite_group_property_1 : finite_family_condition_44 := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := exists_induced_trivial_decomposition G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * induced_function_condition (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * subgroup_character_value_1 (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← character_mul_induced_trivial]
          ring
  have hc : finite_group_norm_condition ρ.character := by
    have : finite_group_norm_condition (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * induced_function_condition (H i) (fun h => ρ.character (h : G)) g) := by
      refine finite_group_norm_condition.group_norm_finset_sum _ _ fun i _ => finite_group_norm_condition.int_cast_matrix_mul _ (finite_group_norm_condition.induced_function_condition (H i) ?_)
      exact character_group_norm (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end ExtendedRiemannHypothesis_1
