import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EventualGaloisRankEstimate_M11754
import P.MaximalIdealGaloisAlternative_M38455
import P.FinitePlacesGeTwo_M92301
import P.LeOfEventuallyLogPoleLe_M05048

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem pow_mem_zpowers_pow_iff {G : Type*} [Group G] (g : G) {d : ℕ}
    (hd : d ∣ orderOf g) (k : ℕ) : g ^ k ∈ Subgroup.zpowers (g ^ d) ↔ d ∣ k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    have h1 : g ^ ((k : ℤ) - (d : ℤ) * j) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hj, mul_inv_cancel]
    have h2 : ((orderOf g : ℕ) : ℤ) ∣ (k : ℤ) - (d : ℤ) * j := orderOf_dvd_iff_zpow_eq_one.mpr h1
    have h3 : (d : ℤ) ∣ (k : ℤ) - (d : ℤ) * j := (Int.natCast_dvd_natCast.mpr hd).trans h2
    have h4 : (d : ℤ) ∣ (k : ℤ) := by
      have := h3.add (dvd_mul_right (d : ℤ) j)
      simpa using this
    exact Int.natCast_dvd_natCast.mp h4
  · rintro ⟨e, rfl⟩
    rw [pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) e

private theorem prod_prime_factors_dvd_order {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) : ∏ ℓ ∈ U, ℓ ∣ orderOf g :=
  (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)

private theorem mem_zpowers_prod_iff {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) (k : ℕ) :
    g ^ k ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ) ↔ ∀ ℓ ∈ U, g ^ k ∈ Subgroup.zpowers (g ^ ℓ) := by
  have hℓ : ∀ ℓ ∈ U, ℓ ∣ orderOf g := fun ℓ h => Nat.dvd_of_mem_primeFactors (hU h)
  rw [pow_mem_zpowers_pow_iff g (prod_prime_factors_dvd_order g U hU)]
  constructor
  · intro h ℓ h'
    exact (pow_mem_zpowers_pow_iff g (hℓ ℓ h') k).mpr ((Finset.dvd_prod_of_mem _ h').trans h)
  · intro h
    exact Finset.prod_primes_dvd k (fun ℓ h' => (Nat.prime_of_mem_primeFactors (hU h')).prime)
      (fun ℓ h' => (pow_mem_zpowers_pow_iff g (hℓ ℓ h') k).mp (h ℓ h'))

private theorem totient_inclusion_exclusion {r : ℕ} (hr : 0 < r) :
    0 < ∑ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) := by
  have hpos : ∀ ℓ ∈ r.primeFactors, (0 : ℝ) < ℓ := fun ℓ h =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have key : ∀ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) =
      (r : ℝ) * ((∏ ℓ ∈ U, (-(1 / (ℓ : ℝ)))) * ∏ ℓ ∈ r.primeFactors \ U, (1 : ℝ)) := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hd : ∏ ℓ ∈ U, ℓ ∣ r :=
      (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)
    have eva_108 : ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (hpos ℓ (hU h)).ne'
    rw [Nat.cast_div hd eva_108, Nat.cast_prod, Finset.prod_const_one, mul_one, Finset.prod_neg,
      Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.prod_add]
  refine mul_pos (Nat.cast_pos.mpr hr) (Finset.prod_pos fun ℓ h => ?_)
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have : 1 / (ℓ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private theorem abelian_galois_subgroup_estimate {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (D : Subgroup Gal(M/K))
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_loc_2301 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ ideal_galois_condition K M v.asIdeal) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ D}.primeIdealZetaSum s -
        (Nat.card D : ℝ) * Real.log (1 / (s - 1))| ≤ C := by
  have : D.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨C, hC⟩ := eventual_galois_rank_estimate (K := K) (F := IntermediateField.fixedField D) hm
  have h_loc_4613 : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ D} =
      valuation_matches_extension.distinguished_finite_places_1 K (IntermediateField.fixedField D) m := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (maximal_ideal_galois_alternative hab D v.isMaximal (h_loc_2301 v h1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (maximal_ideal_galois_alternative hab D v.isMaximal (h_loc_2301 v h1)).mpr h2⟩
  have exists_weighted_homogeneous_monic_relation : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) =
      (Nat.card Gal(M/K) : ℝ) := by
    rw [← IntermediateField.finrank_fixedField_eq_card D, IsGalois.card_aut_eq_finrank K M,
      ← Module.finrank_mul_finrank K (IntermediateField.fixedField D) M]
    push_cast
    ring
  refine ⟨(Nat.card D : ℝ) * C, hC.mono fun s hs => ?_⟩
  rw [h_loc_4613, ← exists_weighted_homogeneous_monic_relation]
  have : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) *
        (valuation_matches_extension.distinguished_finite_places_1 K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
      (Nat.card D : ℝ) * Real.log (1 / (s - 1)) =
      (Nat.card D : ℝ) * ((Module.finrank K (IntermediateField.fixedField D) : ℝ) *
        (valuation_matches_extension.distinguished_finite_places_1 K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))) := by ring
  rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem exists_maximal_ideal_of_abelian_galois {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (g : Gal(M/K))
    {𝔞 : Ideal (𝓞 K)} (depth_mul_dist_le : 𝔞 ≠ ⊥) :
    ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ IsCoprime q 𝔞 ∧ ¬ ideal_galois_condition K M q ∧
      ∃ u : ℕ, Nat.Coprime u (orderOf g) ∧ frobenius_scaling_of_pow_mem_subring K M q = g ^ u := by
  classical
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨R, hR⟩ := submodule_group_condition_8.finite_places_ge_two (K := K) (M := M)
  set m : Ideal (𝓞 K) := 𝔞 * ∏ p ∈ R, p with h_loc_5267
  have h_ne_zero_1222 : ∀ p ∈ R, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm : m ≠ ⊥ := by
    rw [h_loc_5267, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨depth_mul_dist_le, ?_⟩
    rw [← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
    rintro ⟨p, hp, h0⟩
    exact h_ne_zero_1222 p hp h0
  have h_loc_2301 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ ideal_galois_condition K M v.asIdeal := by
    intro v wed_100 hrv
    have h_mem_2323 : v.asIdeal ∈ R := (hR _).2 ⟨v.isMaximal, hrv⟩
    have hle : m ≤ v.asIdeal :=
      Ideal.le_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : Ideal (𝓞 K) => p) h_mem_2323) 𝔞)
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at wed_100
    exact v.isMaximal.ne_top wed_100
  by_contra eva_108
  have hT : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers g →
      ∃ ℓ ∈ (orderOf g).primeFactors, frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
    intro v wed_100 hC
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hC
    apply eva_108
    refine ⟨v.asIdeal, v.isMaximal, wed_100.of_mul_right_left, h_loc_2301 v wed_100, k, ?_, hk.symm⟩
    refine Nat.coprime_of_dvd fun ℓ hℓ h_le_2478 h_loc_7648 =>
      h ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, h_loc_7648, hr.ne'⟩) ?_
    rw [← hk]
    exact (pow_mem_zpowers_pow_iff g h_loc_7648 k).mpr h_le_2478
  have hsub : ∀ U ∈ (orderOf g).primeFactors.powerset, U ⊆ (orderOf g).primeFactors :=
    fun U hU => Finset.mem_powerset.mp hU
  choose C hC using fun U : Finset ℕ =>
    abelian_galois_subgroup_estimate hab (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) hm h_loc_2301
  have house_zero_2 : ∀ s : ℝ, 1 < s → ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
        frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s = 0 := by
    intro s hs
    have hsum := valuation_matches_extension.summable_abs_norm_neg_rpow K hs
    have e : ∀ U : Finset ℕ, Set.primeIdealZetaSum {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
        IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} s =
        ∑' v, Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
          (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v := fun U =>
      tsum_subtype _ (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
    simp_rw [e, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun U _ => (hsum.indicator _).mul_left _]
    refine (tsum_congr fun v => ?_).trans tsum_zero
    by_cases wed_100 : IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers g
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr wed_100.2
      obtain ⟨h_loc_1138, h_ne_zero_938, hmem⟩ := hT v wed_100.1 wed_100.2
      have h_loc_5629 : ∀ U ∈ (orderOf g).primeFactors.powerset,
          (-1 : ℝ) ^ U.card * Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
            (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v =
          ((∏ ℓ ∈ U, (-(if frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) then (1 : ℝ) else 0))) *
            ∏ ℓ ∈ (orderOf g).primeFactors \ U, (1 : ℝ)) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
        intro U hU
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole, Set.indicator_apply]
        have hiff : v ∈ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
            frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} ↔
            ∀ ℓ ∈ U, frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
          have hk' : frobenius_scaling_of_pow_mem_subring K M v.asIdeal = g ^ k := hk.symm
          show (IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) ↔ _
          rw [hk']
          exact (and_iff_right wed_100.1).trans (mem_zpowers_prod_iff g U (hsub U hU) k)
        by_cases szp_100 : ∀ ℓ ∈ U, frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ)
        · rw [ite_eq_left (hiff.mpr szp_100), ite_eq_left szp_100]
          ring
        · rw [ite_eq_right (fun h => szp_100 (hiff.mp h)), ite_eq_right szp_100]
          ring
      rw [Finset.sum_congr rfl h_loc_5629, ← Finset.sum_mul, ← Finset.prod_add]
      rw [Finset.prod_eq_zero h_ne_zero_938 (by rw [ite_eq_left hmem]; ring), zero_mul]
    · refine Finset.sum_eq_zero fun U hU => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      rintro ⟨h1, h2⟩
      refine wed_100 ⟨h1, ?_⟩
      exact (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)) h2
  have exi_115 : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), s ∈ Set.Ioi 1 ∧
      ∀ U ∈ (orderOf g).primeFactors.powerset,
        |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
          (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))| ≤ C U :=
    eventually_mem_nhdsWithin.and ((Filter.eventually_all_finset _).2 fun U _ => hC U)
  have hcard : ∀ U ∈ (orderOf g).primeFactors.powerset,
      Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) = orderOf g / ∏ ℓ ∈ U, ℓ := by
    intro U hU
    rw [Nat.card_zpowers, orderOf_pow_of_dvd _ (prod_prime_factors_dvd_order g U (hsub U hU))]
    exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (Nat.prime_of_mem_primeFactors (hsub U hU h)).ne_zero
  have hc : 0 < ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) := by
    have hs : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) =
        ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        ((orderOf g / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun U hU => by rw [hcard U hU]
    rw [hs]
    exact totient_inclusion_exclusion hr
  have hle := valuation_matches_extension.le_of_eventually_log_pole_le
    (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) 0
    (∑ U ∈ (orderOf g).primeFactors.powerset, C U) (exi_115.mono fun s ⟨hs, hb⟩ => by
      have h0 := house_zero_2 s hs
      have local_valuation_transfer_of_variable_family : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))) =
          (Nat.card Gal(M/K) : ℝ) * (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
              frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s) -
          (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [h0, mul_zero, zero_sub] at local_valuation_transfer_of_variable_family
      have habs := Finset.abs_sum_le_sum_abs (fun U => (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))))
        (orderOf g).primeFactors.powerset
      rw [local_valuation_transfer_of_variable_family, abs_neg] at habs
      have hb' : ∑ U ∈ (orderOf g).primeFactors.powerset, |(-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ frobenius_scaling_of_pow_mem_subring K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1)))| ≤
          ∑ U ∈ (orderOf g).primeFactors.powerset, C U := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hb U hU
      have := le_abs_self ((∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)))
      linarith)
  linarith

end

end two_operator_vanishing_principle

end Deduction_1
