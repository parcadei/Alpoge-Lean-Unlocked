import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.DifferentConditionHolds_M30759
import P.ValuationSpecializationOfInjective_M51364
import P.PowRangeSupIndexLeCard_M33095
import P.CardRootsModPrimePowLe_M74590
import P.PowRangeIndexSubgroupBound_M28751
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem prime_congruence_index_ne_zero {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k).index ≠ 0 ∧
      (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have h_loc_16063 : two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k ≤ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p 0 :=
    two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup_antitone p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := place_indexed_space.different_condition_holds p hp
  obtain ⟨f, hf⟩ := place_indexed_space.valuation_specialization_of_injective p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := place_indexed_space.pow_range_sup_index_le_card n f _ hf
  have h3 := place_indexed_space.card_roots_mod_prime_pow_le hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := place_indexed_space.pow_range_index_subgroup_bound hn g _ _ hg h_loc_16063 h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
