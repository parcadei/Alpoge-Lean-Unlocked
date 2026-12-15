import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def ideal_set_unit_subgroup (S : Finset (Ideal (𝓞 K))) : Subgroup Mˣ :=
  ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) ∉ S), prime_congruence_subgroup M Q 0

def galois_unit_subgroup : Subgroup Mˣ := (Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M)).range

def infinite_place_perm (σ : Gal(M/K)) : Equiv.Perm (InfinitePlace M) := MulAction.toPerm σ⁻¹

def galois_units_hom (σ : Gal(M/K)) : Mˣ →* Mˣ := Units.map (σ : M →* M)

end

noncomputable def restrict_additive_end {G : Type*} [CommGroup G] (φ : G →* G) (H : Subgroup G)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End (Additive H) :=
  to_additive_end ((φ.comp H.subtype).codRestrict H fun x => h x x.2)

noncomputable def induced_additive_quotient_end {G : Type*} [CommGroup G] (φ : G →* G) (H N : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) (hN : ∀ x ∈ N, φ x ∈ N) :
    AddMonoid.End (Additive (H ⧸ N.subgroupOf H)) :=
  to_additive_end (QuotientGroup.map (N.subgroupOf H) (N.subgroupOf H)
    ((φ.comp H.subtype).codRestrict H fun x => hH x x.2) (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hN _ hx))

def restrict_add_end {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (H : AddSubgroup A)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End H :=
  (φ.comp H.subtype).codRestrict H fun x => h x x.2

def integer_relation_subgroup (X : Type*) [Fintype X] : AddSubgroup (X → ℤ) :=
  (AddMonoidHom.mk' (fun f : X → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).ker

def permute_integer_functions {X : Type*} (π : Equiv.Perm X) : AddMonoid.End (X → ℤ) where
  toFun f := f ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
