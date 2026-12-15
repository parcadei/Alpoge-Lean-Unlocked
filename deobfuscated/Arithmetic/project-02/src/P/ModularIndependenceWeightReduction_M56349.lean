import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_weight_reduction : modular_matrix_rank_condition := by
  intro hS L _ S submodule_valuation_law conn
  obtain ⟨hd, -, -, h_le_8549, h_arg_5286, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.level_seven_fiber_relations, β ∈ S.filtration_data_of_injective_cast := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.level_seven_fiber_relations, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((h_arg_5286 submodule_valuation_law β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.level_seven_fiber_relations, β.1 ∉ s ∧ (S.nonproportional_of_distinct_unit_residues β).1 ∈ s := by
    rintro s ⟨i, ist_101, ite_101⟩ ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.level_seven_fiber_relations, β.1 ∉ s ∧ (S.adj_100 β).1 = k} ⟨j, .inl ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.filtration_data_of_injective_cast
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((h_le_8549 β (hn β a) ((h_arg_5286 submodule_valuation_law β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.pointwise_refl_eq_1]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.not_mem_iff_fixed.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a ist_101
    · exact (hp β a).ne' ((submodule_valuation_law.2 β (hn β a)).2 ite_101)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.level_seven_fiber_relations, β.1 ≠ i ∧ (S.nonproportional_of_distinct_unit_residues β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (submodule_valuation_law.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (submodule_valuation_law.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (submodule_valuation_law.1 i).2 e.symm, FiniteFieldFamily.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.level_seven_fiber_relations := by_contra fun k => k ⟨_, (h_arg_5286 submodule_valuation_law γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.level_seven_fiber_relations.image (·.1))) fun i _ hi => (submodule_valuation_law.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((submodule_valuation_law.1 S.pos.some).1.trans (h1 _).le)

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
