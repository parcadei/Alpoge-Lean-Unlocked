import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.ExistsMaximalIndependentSubset_M78090

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_finset_maximal_ideals (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (n : ℕ) (hn : n ≠ 0) (adjoint_relation_of_local_coordinates : Finset (Ideal (𝓞 K)))
    (adj_101 : ∀ q ∈ adjoint_relation_of_local_coordinates, (n : 𝓞 K) ∉ q ∧ ¬ m ≤ q) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ p ∈ S, p.IsMaximal) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) ∧ (∀ q ∈ adjoint_relation_of_local_coordinates, q ∉ S) ∧
      two_operator_vanishing_principle.submodule_group_condition_8.ideal_family_condition K (· ∈ S) := by
  classical
  set m0 : Ideal (𝓞 K) := m * Ideal.span {(n : 𝓞 K)} with h_arg_9096
  have hlo_136 : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hm0 : m0 ≠ ⊥ := by
    rw [h_arg_9096, Ne, Ideal.mul_eq_bot]
    push Not
    exact ⟨hm, hlo_136⟩
  set h_loc_21828 := adjoint_relation_of_local_coordinates.filter (· ≠ ⊥) with h_arg_11547
  set m' : Ideal (𝓞 K) := m0 * ∏ q ∈ h_loc_21828, q with h_arg_14448
  have hm' : m' ≠ ⊥ := by
    have height_bound_prod : (∏ q ∈ h_loc_21828, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    exact mul_ne_zero (show m0 ≠ 0 from hm0) height_bound_prod
  obtain ⟨T, hT, -, h_mem_910⟩ := two_operator_vanishing_principle.submodule_group_condition_8.witt_lift_exp_compatibility (M := K) m' hm'
  have h_loc_24250 : m0 ≠ 0 := hm0
  have hA : ∀ p : Ideal (𝓞 K), p.IsMaximal → m0 ≤ p →
      p ∈ UniqueFactorizationMonoid.normalizedFactors m0 := by
    intro p hp hle
    have hp0 : p ≠ ⊥ := by
      rintro rfl
      exact hm0 (le_bot_iff.mp hle)
    have hpr : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h_loc_24250
      hpr.irreducible (Ideal.dvd_iff_le.mpr hle)
    rwa [associated_iff_eq.mp hpq]
  have hB : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors m0, q.IsMaximal ∧ m0 ≤ q := by
    intro q hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    have tan_101 : q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
    refine ⟨(Ideal.isPrime_of_prime hqp).isMaximal tan_101, ?_⟩
    exact Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  refine ⟨T ∪ (UniqueFactorizationMonoid.normalizedFactors m0).toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · exact (hB p (Multiset.mem_toFinset.mp h)).1
  · intro p hp hle
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_left hle)))
  · intro p hp hn'
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_right ?_)))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hn'
  · intro q hq h_mem_1460
    rcases Finset.mem_union.mp h_mem_1460 with h | h
    · have hmax := (hT q h).1
      have hnle := (hT q h).2.1
      have tan_101 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax
        (NumberField.RingOfIntegers.not_isField K)
      apply hnle
      refine le_trans Ideal.mul_le_right ?_
      apply Ideal.le_of_dvd
      have hmem : q ∈ h_loc_21828 := by
        rw [h_arg_11547, Finset.mem_filter]
        exact ⟨hq, tan_101⟩
      exact Finset.dvd_prod_of_mem (fun q => q) hmem
    · obtain ⟨hmax, hle⟩ := hB q (Multiset.mem_toFinset.mp h)
      rcases hmax.isPrime.mul_le.mp hle with h1 | h1
      · exact (adj_101 q hq).2 h1
      · apply (adj_101 q hq).1
        exact h1 (Ideal.subset_span (Set.mem_singleton _))
  · intro I hI
    obtain ⟨J, a, b, ha, hb, blo_104, heq, hsupp⟩ := h_mem_910 I hI
    exact ⟨J, a, b, ha, hb, blo_104, heq, fun Q hQ h_loc_10616 => Finset.mem_union_left _ (hsupp Q hQ h_loc_10616)⟩

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
