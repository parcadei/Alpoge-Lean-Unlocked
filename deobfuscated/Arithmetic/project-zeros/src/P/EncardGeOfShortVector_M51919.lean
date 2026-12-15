import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def prime_congruence_subgroup (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def unit_subgroup_2 : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def localIndex_1 (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (prime_congruence_subgroup K p k ⊔ unit_subgroup_2 K M).index

def unit_subgroup_1 : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ real_places_1 K M, 0 < embedding_of_isReal v.2 (a : K)}

def s_unit_subgroup (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), prime_congruence_subgroup K q 0

def congruence_units (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  unit_subgroup_1 K M ⊓ ⨅ p ∈ S, (prime_congruence_subgroup K p (k p) ⊔ unit_subgroup_2 K M)

def ideal_index_1 (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def ideal_family_condition (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def encard_ge_of_short_vector (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def ultrametric_theta_torsion_criterion (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
