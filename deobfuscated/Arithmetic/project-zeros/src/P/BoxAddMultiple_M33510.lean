import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.ProdUnionPrimeIdealBound_M61082
import P.CyclicExtensionIdealBound_M08558
import P.FinrankDivIndexLeLocalIndex_M91238
import P.ExistsMaximalIndependentSubset_M78090
import P.FinitePlacesGeTwo_M92301

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

private lemma ne_bot_of_is_maximal (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma box_add_multiple (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ submodule_group_condition_8.encard_ge_of_short_vector K m p := by
  have hp0 : p ≠ ⊥ := ne_bot_of_is_maximal K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have h_loc_18314 := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at h_loc_18314
  exact h_loc_18314

theorem galois_integrality_condition : galois_measure_principle := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := submodule_group_condition_8.finite_places_ge_two (K := K) (M := M)
  have h_loc_8506 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / submodule_group_condition_8.ideal_index_1 K M p ≤ submodule_group_condition_8.localIndex_1 K M p k :=
    fun p hp => (submodule_group_condition_8.finrank_div_index_le_local_index hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using h_loc_8506
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have h_ne_132 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact ne_bot_of_is_maximal K p ((hR p).1 hp).1)
  have h_loc_11040 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ ideal_galois_condition K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have h_loc_19374 : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := h_loc_19374.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro h_loc_2301
      have h_loc_18163 : p ∈ R := (hR p).2 ⟨hp, h_loc_2301⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_loc_18163)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, h_ne_132, h_loc_11040, fun m hm hle => ?_⟩
  obtain ⟨T, hT, h_arg_6774, h_arg_1677⟩ := submodule_group_condition_8.witt_lift_exp_compatibility (M := M) m hm
  set S := T ∪ submodule_group_condition_8.ultrametric_theta_torsion_criterion K m with h_loc_17124
  have h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K M p → m ≤ p :=
    fun p hp hr => hle.trans ((h_loc_11040 p hp).2 hr)
  have G := submodule_group_condition_8.prod_union_prime_ideal_bound m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) h_loc_2301 h_arg_6774
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have h_loc_20812 : submodule_group_condition_8.ideal_family_condition K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, blo_104, heq, hsupp⟩ := h_arg_1677 I hI
    exact ⟨J, a, b, ha, hb, blo_104, heq, fun Q hQ h_loc_10616 => Finset.mem_union_left _ (hsupp Q hQ h_loc_10616)⟩
  have h_loc_4176 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ submodule_group_condition_8.encard_ge_of_short_vector K m p := box_add_multiple K m p hm hp 1 (by rw [pow_one]; exact h_loc_2301 p hp hr)
    unfold submodule_group_condition_8.ultrametric_theta_torsion_criterion
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := submodule_group_condition_8.cyclic_extension_ideal_bound hcyc S hS h_loc_20812 h_loc_4176 (submodule_group_condition_8.encard_ge_of_short_vector K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, submodule_group_condition_8.localIndex_1 K M p (submodule_group_condition_8.encard_ge_of_short_vector K m p) with hΛ
  set X := ∏ p ∈ S, n / submodule_group_condition_8.ideal_index_1 K M p with hX
  set I := (submodule_group_condition_8.congruence_units K M S (submodule_group_condition_8.encard_ge_of_short_vector K m)).relIndex (submodule_group_condition_8.s_unit_subgroup K S) with hI
  set h := ideal_index_2 K M m with hh
  set r := (real_places_1 K M).card with hr
  have h_le_5375 : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : ideal_galois_condition K M p
    · have h_loc_18163 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p h_loc_18163
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ submodule_group_condition_8.encard_ge_of_short_vector K m p := by
        apply box_add_multiple K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_loc_18163))
      exact h1.trans h2
    · exact (submodule_group_condition_8.finrank_div_index_le_local_index hcyc p (hS p hp)).2 hpr _
  have h_lt_565 : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := submodule_group_condition_8.ideal_index_bounds (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have h_le_4404 : 0 < 2 ^ r := pow_pos (by norm_num) _
  have h_lt_314 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le h_lt_565 h_le_5375) h_le_4404
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ h_le_5375
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key h_lt_314

end two_operator_vanishing_principle

end Deduction_1
