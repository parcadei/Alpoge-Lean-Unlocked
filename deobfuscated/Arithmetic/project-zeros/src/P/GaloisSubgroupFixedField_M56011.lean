module

public import P.GaloisSeries_M82919

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def fixed_field_galois_equiv_subgroup (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def fixed_field_character (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (fixed_field_galois_equiv_subgroup H).toMonoidHom

theorem galois_subgroup_fixed_field (H : Subgroup Gal(M/ℚ)) : distinguished_galois_subgroup (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem fixed_field_character_induction (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    subgroup_character_value_1 H ψ = induced_function_condition (distinguished_galois_subgroup (fixedField H) M) (subgroup_character_sum (fun g => (fixed_field_character H ψ g : ℂ))) := by
  have e := galois_subgroup_fixed_field H
  funext g
  unfold subgroup_character_value_1 induced_function_condition
  have hc : Nat.card (distinguished_galois_subgroup (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ distinguished_galois_subgroup (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold subgroup_character_sum fixed_field_character
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ distinguished_galois_subgroup (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition
