module

public import P.FiniteGroupNormCondition_M55825

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module


theorem group_prime_condition.exists_subgroup_of_finite_family {H : Type*} [Group H] [Finite H] (hH : group_prime_condition H)
    (S : Subgroup H) : group_prime_condition S := by
  obtain ⟨p, C, hp, hcyc, hN, hcop, k, hk⟩ := hH
  let f : C.subgroupOf S →* C := MonoidHom.mk' (fun x => ⟨((x : S) : H), x.2⟩) (fun a b => rfl)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : C => (y : H)) h))
  haveI := hN
  have hdvd : C.relIndex S ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.relIndex_dvd_index_of_normal (H := C) (K := S)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, C.subgroupOf S, hp, isCyclic_of_injective f hf, hN.subgroupOf S,
    Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_injective f hf) hcop, j, hj⟩

theorem group_prime_condition.prime_norm_descends_to_quotient {H Q : Type*} [Group H] [Group Q] [Finite H]
    (hH : group_prime_condition H) (π : H →* Q) (hπ : Function.Surjective π) : group_prime_condition Q := by
  obtain ⟨p, C, hp, hcyc, hN, hcop, k, hk⟩ := hH
  have hdvd : (C.map π).index ∣ p ^ k := by
    rw [← hk]
    exact Subgroup.index_map_dvd (H := C) hπ
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨p, C.map π, hp, isCyclic_of_surjective (π.subgroupMap C) (π.subgroupMap_surjective C),
    hN.map π hπ, Nat.Coprime.coprime_dvd_left (Subgroup.card_map_dvd (H := C) π) hcop, j, hj⟩

end ExtendedRiemannHypothesis_1
