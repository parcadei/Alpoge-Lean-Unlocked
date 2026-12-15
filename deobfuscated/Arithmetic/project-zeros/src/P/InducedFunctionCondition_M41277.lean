module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

variable {G : Type*} [Group G] [Fintype G]

noncomputable def induced_function_condition (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0

noncomputable def subgroup_character_value_1 (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  induced_function_condition H (fun h => (ψ h : ℂ)) g

def complex_character_condition (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re

def finite_family_condition_44 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
      ∀ g : G, ρ.character g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g

def finite_family_condition_38 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (θ : G → ℂ),
    complex_character_condition θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re

def cyclic_character_sum_eq_centralizer_card_ite : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (σ g : G),
    ∑ᶠ ψ : Subgroup.zpowers σ →* ℂˣ,
        starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * subgroup_character_value_1 (Subgroup.zpowers σ) ψ g =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0

def absolute_value_valuation_compatibility_6 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ) (g : G),
    ∑ j ∈ Finset.range (orderOf ψ), subgroup_character_value_1 H (ψ ^ j) g =
      subgroup_character_value_1 (ψ.ker.map H.subtype) 1 g

def subgroup_character_average_identity : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, subgroup_character_value_1 H ψ g = if ψ = 1 then 1 else 0

def finite_configuration_condition : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g = finrank ℂ ρ.invariants

def place_transport_fixing_four_places : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : G), c * c = 1 →
    ∃ a b : ℕ, ρ.character 1 = a + b ∧ ρ.character c = a - b ∧ finrank ℂ ρ.invariants ≤ a

def exists_rep_with_induced_character_and_invariants : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (W : Type) [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      (∀ g : G, ρ.character g = induced_function_condition H τ.character g) ∧
        finrank ℂ ρ.invariants = finrank ℂ τ.invariants

def character_invariance_condition : Prop :=
  finite_family_condition_44 ∧ finite_family_condition_38 ∧ cyclic_character_sum_eq_centralizer_card_ite ∧ absolute_value_valuation_compatibility_6 ∧ subgroup_character_average_identity ∧ finite_configuration_condition ∧ place_transport_fixing_four_places ∧ exists_rep_with_induced_character_and_invariants

end ExtendedRiemannHypothesis_1
