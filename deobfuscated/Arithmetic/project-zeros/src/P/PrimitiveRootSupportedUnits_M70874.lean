import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.GaloisUnitExtensionCondition_M54757
import P.GaloisCyclicOfSingleGenerator_M58947
import P.PrimeCongruenceObstruction_M93762
import P.PrincipalIdealShortVectorBound_M93354
import P.IsComplexOfPrimitiveRoot_M55820
import P.CyclicGaloisExtensionCriterion_M25860

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem primitive_root_supported_units {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_on_closed_ball_of_frequently : two_operator_vanishing_principle.submodule_group_condition_8.ideal_family_condition K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k) :
    two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S ⊓ (unit_subgroup K n ⊔ ideal_unit_subgroup K S k) ≤ unit_subgroup K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have form_nonneg_of_mem : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := galois_unit_extension_condition form_nonneg_of_mem hζ {u}
  have hL' : unit_extension_condition K n L {u} := by simpa using hL
  have hcyc := galois_cyclic_of_single_generator form_nonneg_of_mem hζ hL'
  have hloc : ∀ p ∈ S, u ∈ unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := by
    intro p hp
    have hle : ideal_unit_subgroup K S k ≤ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := by
      unfold ideal_unit_subgroup
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ two_operator_vanishing_principle.ideal_galois_condition K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (principal_ideal_short_vector_bound form_nonneg_of_mem hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine prime_congruence_obstruction form_nonneg_of_mem hζ hL' p hp hnp ?_
      intro v wed_100
      rw [Set.mem_singleton_iff] at wed_100
      subst wed_100
      unfold two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have h_loc_15541 : ∀ p ∈ S, two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p = 1 := fun p hp =>
    (principal_ideal_short_vector_bound form_nonneg_of_mem hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    cyclic_galois_extension_criterion hcyc (is_complex_of_primitive_root hn hζ) h_loc_2301 S hS nonvanishing_on_closed_ball_of_frequently h_loc_15541
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have h_loc_24542 : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 h_loc_24542
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
