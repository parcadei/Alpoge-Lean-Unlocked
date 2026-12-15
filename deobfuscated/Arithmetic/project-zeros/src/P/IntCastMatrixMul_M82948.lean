module

public import P.FiniteGroupNormCondition_M55825

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module


variable {G : Type*} [Group G] [Fintype G]

theorem finite_group_norm_zero : finite_group_norm_condition (fun _ : G => (0 : ℂ)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, fun g => by simp⟩

theorem finite_group_norm_condition.add {f f' : G → ℂ} (hf : finite_group_norm_condition f) (hf' : finite_group_norm_condition f') :
    finite_group_norm_condition (fun g => f g + f' g) := by
  obtain ⟨ι, _, H, ψ, n, hn⟩ := hf
  obtain ⟨ι', _, H', ψ', n', hn'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim H H', fun i => match i with
    | .inl i => ψ i
    | .inr i => ψ' i, Sum.elim n n', fun g => ?_⟩
  show f g + f' g = _
  rw [Fintype.sum_sum_type, hn g, hn' g]
  rfl

theorem finite_group_norm_condition.int_cast_matrix_mul (n : ℤ) {f : G → ℂ} (hf : finite_group_norm_condition f) : finite_group_norm_condition (fun g => (n : ℂ) * f g) := by
  obtain ⟨ι, _, H, ψ, m, hm⟩ := hf
  refine ⟨ι, inferInstance, H, ψ, fun i => n * m i, fun g => ?_⟩
  simp only [hm g, Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem finite_group_norm_condition.group_norm_finset_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, finite_group_norm_condition (f i)) : finite_group_norm_condition (fun g => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using (finite_group_norm_zero (G := G))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem subgroup_character_norm_condition (H : Subgroup G) (ψ : H →* ℂˣ) : finite_group_norm_condition (subgroup_character_value_1 H ψ) :=
  ⟨Unit, inferInstance, fun _ => H, fun _ => ψ, fun _ => 1, fun g => by simp⟩

theorem character_norm_condition (ψ : G →* ℂˣ) : finite_group_norm_condition (fun g => (ψ g : ℂ)) := by
  have hc : ∀ g x : G, ψ (x⁻¹ * g * x) = ψ g := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ x)⁻¹ (ψ g), inv_mul_cancel_right]
  have h : ∀ g, subgroup_character_value_1 (⊤ : Subgroup G) (ψ.comp (⊤ : Subgroup G).subtype) g = ψ g := by
    intro g
    have eva_108 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [subgroup_character_value_1, induced_function_condition, hc, Nat.card_eq_fintype_card, eva_108]
  rw [show (fun g => (ψ g : ℂ)) = subgroup_character_value_1 ⊤ (ψ.comp (⊤ : Subgroup G).subtype) from
    funext fun g => (h g).symm]
  exact subgroup_character_norm_condition _ _

end ExtendedRiemannHypothesis_1
