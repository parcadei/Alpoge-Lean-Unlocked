import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.LocalIndexProductLeIndex_M46498
import P.EnlargedSUnitInclusion_M88299

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem prod_union_prime_ideal_bound (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K M p → m ≤ p)
    (hM : ideal_family_condition M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ ultrametric_theta_torsion_criterion K m, localIndex_1 K M p (encard_ge_of_short_vector K m p)) * 2 ^ (real_places_1 K M).card ≤
      ideal_index_2 K M m *
        (congruence_units K M (T ∪ ultrametric_theta_torsion_criterion K m) (encard_ge_of_short_vector K m)).relIndex (s_unit_subgroup K (T ∪ ultrametric_theta_torsion_criterion K m)) := by
  classical
  set S := T ∪ ultrametric_theta_torsion_criterion K m with h_loc_17124
  set W := congruence_units K M S (encard_ge_of_short_vector K m) with hW
  set E := s_unit_subgroup K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := local_index_product_le_index (M := M) S hS (encard_ge_of_short_vector K m)
  have h2 := enlarged_s_unit_inclusion (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, localIndex_1 K M p (encard_ge_of_short_vector K m p)) * 2 ^ (real_places_1 K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * ideal_index_2 K M m := Nat.mul_le_mul_left _ h2
    _ = ideal_index_2 K M m * W.relIndex E := Nat.mul_comm _ _

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
