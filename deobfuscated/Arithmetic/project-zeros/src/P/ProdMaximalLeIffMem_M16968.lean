import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.SumExEqIteDvd_M71685
import P.ErhDirichletSeriesCondition_M38374
import P.ExistsFinsetMaximalIdeals_M27748
import P.PrimitiveRootSupportedUnits_M70874
import P.PrimeCongruenceIndexNeZero_M15558
import P.UnitJoinIndexLeProd_M00739
import P.ExistsUniformIdealOrderBound_M52720
import P.IndexSupMulIndexSubgroupOf_M68893
import P.ExistsSUnitRepresentatives_M26586
import P.IsComplexOfPrimitiveRoot_M55820
import P.GaloisUnitExtensionCondition_M54757
import P.GaloisCommutativeAndPowEqOne_M05516
import P.PrimeCongruenceObstruction_M93762
import P.GaloisRatioEqOfPowEq_M64380
import P.ExistsIdealCharacter_M04071
import P.ExistsLocalAnalyticCoefficient_M86045
import P.FrobeniusCharacterEq_M28534
import P.SurjectiveOfInjectiveCard_M99723
import P.UnitSupIndexBound_M47437
import P.CharacterApplyFrobenius_M73752
import P.CardLeRelativeIndex_M61213

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem maximal_ideal_ne_bot_2 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem prod_maximal_le_iff_mem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem prod_maximal_ne_bot (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact maximal_ideal_ne_bot_2 p (hS p hp)

private theorem primitive_root_rank_estimate {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index
      ≤ ∏ p ∈ S, (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k).index := unit_join_index_le_prod n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (prime_congruence_index_ne_zero hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, exists_uniform_ideal_order_bound n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem primitive_root_auxiliary_ideals {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : IdealCharacterData K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (adjoint_relation_of_local_coordinates : Finset (Ideal (𝓞 K)))
    (adj_101 : ∀ q ∈ adjoint_relation_of_local_coordinates, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ adjoint_relation_of_local_coordinates, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ two_operator_vanishing_principle.ideal_galois_condition K L p ∧ c.toFun p = ψ (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p) := by
  classical
  have form_nonneg_of_mem : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := is_complex_of_primitive_root hn hζ
  have hemp : ∀ A : Finset {v : InfinitePlace K // v.IsReal}, A = ∅ := by
    intro A
    ext v
    exact iff_of_false (fun _ => not_isReal_iff_isComplex.mpr (hcx v.1) v.2)
      (Finset.notMem_empty v)
  have hr1 : nrRealPlaces K = 0 := by
    rw [nrRealPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun v => not_isReal_iff_isComplex.mpr (hcx v.1) v.2⟩
  have hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨S, h_arg_10381, h_loc_22687, hSn, h_le_1008, nonvanishing_on_closed_ball_of_frequently⟩ := exists_finset_maximal_ideals c.modulus c.modulus_ne_bot n (by omega) adjoint_relation_of_local_coordinates
    (fun q hq => ⟨(adj_101 q hq).2.1, (adj_101 q hq).2.2⟩)
  obtain ⟨k₁, h_arg_4418⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S) =
      (unit_subgroup K n).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S) := by
    intro k hk
    have hC := primitive_root_supported_units hn hζ S h_arg_10381 nonvanishing_on_closed_ball_of_frequently hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have h_ne_zero_784 : ∀ k, k₁ ≤ k → (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index ≠ 0 := fun k hk =>
    unit_sup_index_bound form_nonneg_of_mem hζ S h_arg_10381 k (fun p hp => by have := hk₁ k hk p hp; omega)
  have h_le_121 : ∀ k, k₁ ≤ k →
      (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    primitive_root_rank_estimate form_nonneg_of_mem hζ S h_arg_10381 hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (local_unit_subgroup K n S k).index *
      ((unit_subgroup K n).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S)).index =
        (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact index_sup_mul_index_subgroup_of _ _
  have hfin : ((unit_subgroup K n).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact h_ne_zero_784 k₁ le_rfl h.symm
  obtain ⟨F, h_loc_4166, h_loc_24323, h_arg_1169⟩ := exists_s_unit_representatives hn hζ S h_arg_10381
  have hei_109 : n ^ (S.card + nrComplexPlaces K) ≤
      ((unit_subgroup K n).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S)).index :=
    h_loc_4166.trans (card_le_relative_index _ _ hfin F h_loc_24323 h_arg_1169)
  obtain ⟨G₀, h_arg_1247, h_arg_11627⟩ :=
    closure_quotient_card_eq_index (unit_subgroup K n) (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S) hfin
  obtain ⟨L, fL, padic_prime_ideal, h_arg_7900, h_arg_4077, h_arg_3637⟩ := galois_unit_extension_condition form_nonneg_of_mem hζ G₀
  obtain ⟨hab, ten_101⟩ := galois_commutative_and_pow_eq_one form_nonneg_of_mem hζ h_arg_3637
  have h_loc_11276 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ two_operator_vanishing_principle.ideal_galois_condition K L p := by
    intro p hp hpS
    refine prime_congruence_obstruction form_nonneg_of_mem hζ h_arg_3637 p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := h_arg_1247 u hu
    simp only [two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have exists_weighted_homogeneous_monic_relation : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine hei_109.trans ?_
    rw [← h_arg_11627]
    exact ideal_character_count form_nonneg_of_mem hζ h_arg_3637
  have h_loc_4907 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact h_loc_11276 p hp hpS (ideal_galois_of_character_moduli hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus p :=
    ⟨_, rfl⟩
  have h_le_3705 : k₁ ≤ k := by omega
  have h_cont_126 : ∀ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have h_loc_11476 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L := by simp [is_admissible_shift.sum_ex_eq_ite_dvd_1]
    have h1 := Finset.single_le_sum
      (f := fun χ => two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L,
      two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := exists_ideal_character_1 n S k h_arg_10381 nonvanishing_on_closed_ball_of_frequently
  have h_ne_zero_983 : (local_unit_subgroup K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k h_le_3705
    rw [h0, zero_mul] at h
    exact h_ne_zero_784 k h_le_3705 h.symm
  have h_mem_608 : (local_unit_subgroup K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k h_le_3705
    have h2 := h_le_121 k h_le_3705
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos form_nonneg_of_mem _
    have h3 : (local_unit_subgroup K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (local_unit_subgroup K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (local_unit_subgroup K n S k).index * ((unit_subgroup K n).subgroupOf (two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S)).index :=
            Nat.mul_le_mul_left _ hei_109
        _ = (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ local_unit_subgroup K n S k) := Nat.finite_of_card_ne_zero h_ne_zero_983
  have h_le_1877 : Nat.card (Kˣ ⧸ local_unit_subgroup K n S k) ≤ Nat.card Gal(L/K) := h_mem_608.trans exists_weighted_homogeneous_monic_relation
  obtain ⟨h_mem_467, h_cont_15⟩ := exists_prime_kernel_factor n S k h_arg_10381 nonvanishing_on_closed_ball_of_frequently c (hemp _) h_loc_22687 h_cont_126 hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ local_unit_subgroup K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ local_unit_subgroup K n S k, ideal_unit_class_condition K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        ideal_support_condition_1 K S I → (θ (ρ' I) : ℂ) = (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun I :=
    fun χ => exists_prime_kernel_factor n S k h_arg_10381 nonvanishing_on_closed_ball_of_frequently _ (hemp _) (h_loc_4907 χ) (h_loc_11476 χ)
      (fun I hI hcop => ideal_character_pow_eq_one ten_101 χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ ideal_support_condition_1 K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((prod_maximal_le_iff_mem S h_arg_10381 p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, maximal_ideal_ne_bot_2 p hp⟩
    rwa [hp.eq_of_le (h_arg_10381 q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine frobenius_character_eq hab χ χ' (∏ q ∈ S, q) (prod_maximal_ne_bot S h_arg_10381) ?_
    intro p hp hpa h_loc_2301
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← character_apply_frobenius hab χ p hp h_loc_2301,
      ← character_apply_frobenius hab χ' p hp h_loc_2301, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := surjective_of_injective_card hab Θ hinj h_le_1877 h_mem_467
  refine ⟨L, fL, padic_prime_ideal, h_arg_7900, h_arg_4077, hab, ψ, ∏ q ∈ S, q, prod_maximal_ne_bot S h_arg_10381, ?_, ?_⟩
  · intro q hq hle
    exact h_le_1008 q hq ((prod_maximal_le_iff_mem S h_arg_10381 q (adj_101 q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have h_loc_2301 := h_loc_11276 p hp hnS
    refine ⟨h_loc_2301, ?_⟩
    rw [← h_cont_15 ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      character_apply_frobenius hab ψ p hp h_loc_2301]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
