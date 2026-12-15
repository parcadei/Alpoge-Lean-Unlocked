module

public import P.WeightedThetaSum_M70825

@[expose] public section

namespace ExtendedRiemannHypothesis_1.RelativeTrace

variable {G : Type*} [Group G]

theorem weighted_theta_sum_antitone {H H' : Subgroup G} (h : H ≤ H') : weighted_theta_sum H' ≤ weighted_theta_sum H :=
  fun f hf x hx g => hf x (h hx) g

theorem theta_sum_inf_eq_join (H₁ H₂ : Subgroup G) :
    weighted_theta_sum H₁ ⊓ weighted_theta_sum H₂ = weighted_theta_sum (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨weighted_theta_sum_antitone le_sup_left hf, weighted_theta_sum_antitone le_sup_right hf⟩

theorem weighted_theta_sum_stable (H : Subgroup G) (g : G) : ∀ f ∈ weighted_theta_sum H, regular_representation g f ∈ weighted_theta_sum H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem mem_theta_sum_of_invariant (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, regular_representation x f = f) :
    f ∈ weighted_theta_sum H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem distinguished_subgroup_antitone {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    distinguished_galois_subgroup L M ≤ distinguished_galois_subgroup K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem distinguished_subgroup_eq_fixing_group {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : distinguished_galois_subgroup K M = relative_galois_subgroup K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end ExtendedRiemannHypothesis_1.RelativeTrace
