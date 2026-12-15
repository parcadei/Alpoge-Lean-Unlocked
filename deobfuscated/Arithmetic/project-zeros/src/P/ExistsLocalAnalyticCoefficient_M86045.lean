import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.ExistsIdealCharacterExtension_M01691
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

section Aux

open scoped Classical

open UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

private lemma normalized_factor_maximal_and_contains (I q : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hq : q ∈ normalizedFactors I) : q.IsMaximal ∧ I ≤ q := by
  have tan_101 : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
  rw [Ideal.mem_normalizedFactors_iff hI] at hq
  exact ⟨hq.1.isMaximal tan_101, hq.2⟩

private lemma factor_count_zero_of_not_le (I q : Ideal (𝓞 K)) (h : ¬ I ≤ q) :
    Multiset.count q (normalizedFactors I) = 0 := by
  by_cases hI : I = ⊥
  · exact absurd (hI ▸ bot_le) h
  exact Multiset.count_eq_zero.mpr fun hq => h (normalized_factor_maximal_and_contains I q hI hq).2

private lemma eq_of_normalized_factor_counts (X Y : Ideal (𝓞 K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (h : ∀ q : Ideal (𝓞 K), q.IsMaximal →
      Multiset.count q (normalizedFactors X) = Multiset.count q (normalizedFactors Y)) :
    X = Y := by
  have exists_bounded_lattice_generators_1 : normalizedFactors X = normalizedFactors Y := by
    ext q
    by_cases hq : q.IsMaximal
    · exact h q hq
    · rw [Multiset.count_eq_zero.mpr (fun hm => hq (normalized_factor_maximal_and_contains X q hX hm).1),
        Multiset.count_eq_zero.mpr (fun hm => hq (normalized_factor_maximal_and_contains Y q hY hm).1)]
  rw [← Ideal.prod_normalizedFactors_eq_self hX, ← Ideal.prod_normalizedFactors_eq_self hY, exists_bounded_lattice_generators_1]

private lemma exists_local_analytic_coefficient (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ A B : Ideal (𝓞 K), I = A * B ∧ ideal_support_condition_3 K S A ∧ ideal_support_condition_1 K S B := by
  have key : ∀ N : Multiset (Ideal (𝓞 K)), N ≤ normalizedFactors I → ∀ Q : Ideal (𝓞 K),
      Q.IsMaximal → N.prod ≤ Q → ∃ a ∈ N, a = Q := by
    intro N hN Q hQ hle
    have hIN : I ≤ N.prod := by
      apply Ideal.le_of_dvd
      calc N.prod ∣ (normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hN
        _ = I := Ideal.prod_normalizedFactors_eq_self hI
    have h_ne_zero_368 : Q ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIN.trans hle))
    have hpr : Prime Q := Ideal.prime_of_isPrime h_ne_zero_368 hQ.isPrime
    obtain ⟨a, ha, hQa⟩ := hpr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
    refine ⟨a, ha, ?_⟩
    exact (normalized_factor_maximal_and_contains I a hI (Multiset.mem_of_le hN ha)).1.eq_of_le hQ.ne_top
      (Ideal.le_of_dvd hQa)
  refine ⟨((normalizedFactors I).filter (· ∈ S)).prod,
    ((normalizedFactors I).filter (fun a => ¬ a ∈ S)).prod, ?_, ?_, ?_⟩
  · rw [Multiset.prod_filter_mul_prod_filter_not, Ideal.prod_normalizedFactors_eq_self hI]
  · intro Q hQ hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) Q hQ hle
    exact (Multiset.mem_filter.mp ha).2
  · intro p hp hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) p (hS p hp) hle
    exact (Multiset.mem_filter.mp ha).2 hp

omit [NumberField K] in
private lemma ne_bot_of_mul_ne_bot (A B : Ideal (𝓞 K)) (h : A * B ≠ ⊥) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor <;> rintro rfl <;> simp at h

private lemma count_normalized_factors_eq (S : Finset (Ideal (𝓞 K))) (I A B : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (h_loc_13676 : I = A * B) (hA : ideal_support_condition_3 K S A) (hB : ideal_support_condition_1 K S B) (q : Ideal (𝓞 K))
    (hq : q.IsMaximal) :
    Multiset.count q (normalizedFactors B) =
      if q ∈ S then 0 else Multiset.count q (normalizedFactors I) := by
  obtain ⟨h_ne_zero_861, hB0⟩ := ne_bot_of_mul_ne_bot A B (h_loc_13676 ▸ hI)
  split_ifs with h_mem_1460
  · exact factor_count_zero_of_not_le B q (hB q h_mem_1460)
  · rw [h_loc_13676, normalizedFactors_mul h_ne_zero_861 hB0, Multiset.count_add,
      factor_count_zero_of_not_le A q (fun h => h_mem_1460 (hA q hq h)), zero_add]

private lemma mem_ideal_of_mem_prime_powers (S : Finset (Ideal (𝓞 K))) (k : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K m p ≤ k) (z : 𝓞 K) (hz : ∀ p ∈ S, z ∈ p ^ k) :
    z ∈ m := by
  by_cases h_loc_8439 : z = 0
  · rw [h_loc_8439]; exact m.zero_mem
  have hs0 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hm hs0, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors m
  · obtain ⟨hqm, parabolic_lie_automorphism_iff_real⟩ := normalized_factor_maximal_and_contains m q hm hq
    have h_mem_1460 := hsupp q hqm parabolic_lie_automorphism_iff_real
    have hirr : Irreducible q := (prime_of_normalized_factor q hq).irreducible
    have tan_101 : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
    have hdvd : q ^ k ∣ Ideal.span {z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hz q h_mem_1460))
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k tan_101) hs0).mp hdvd
    have hc := Multiset.count_le_of_le q hle
    rw [normalizedFactors_of_irreducible_pow hirr, normalize_eq, Multiset.count_replicate_self] at hc
    exact (hk q h_mem_1460).trans hc
  · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _

end Aux


variable {K : Type} [Field K] [NumberField K]

theorem exists_prime_kernel_factor (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_on_closed_ball_of_frequently : two_operator_vanishing_principle.submodule_group_condition_8.ideal_family_condition K (· ∈ S)) (d : IdealCharacterData K) (h_loc_17422 : d.real_places = ∅)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K d.modulus p ≤ k)
    (hd : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I d.modulus → d.toFun I ^ n = 1) :
    ∃ θ : Kˣ ⧸ local_unit_subgroup K n S k →* ℂˣ, ∀ ρ : Ideal (𝓞 K) → Kˣ ⧸ local_unit_subgroup K n S k,
      ideal_unit_class_condition K n S k ρ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ideal_support_condition_1 K S I → (θ (ρ I) : ℂ) = d.toFun I := by
  classical
  obtain ⟨δ, hδ⟩ := exists_ideal_character_extension_1 d S hS hsupp
  have hcop : ∀ B : Ideal (𝓞 K), ideal_support_condition_1 K S B → IsCoprime B d.modulus := by
    intro B hB
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hB Q (hsupp Q hQ (le_sup_right.trans hle)) (le_sup_left.trans hle)
  have eva_108 : ∀ x : 𝓞 K, x ≠ 0 → (x : K) ≠ 0 := fun x hx => RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hlo_136 : ∀ x : 𝓞 K, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : 𝓞 K, (∀ p ∈ S, x ∉ p) → ideal_support_condition_1 K S (Ideal.span {x}) :=
    fun x hx p hp h => hx p hp ((Ideal.span_singleton_le_iff_mem _).mp h)
  have h_loc_19293 : ∀ v : Kˣ, ∃ r s : 𝓞 K, ∃ (hr : r ≠ 0) (hs : s ≠ 0),
      v = Units.mk0 (r : K) (eva_108 r hr) * (Units.mk0 (s : K) (eva_108 s hs))⁻¹ ∧
        (v : K) * (s : K) = (r : K) := by
    intro v
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (v : K)
    have hs : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hr : r ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact v.ne_zero h
      · exact hs (RingOfIntegers.coe_eq_zero_iff.mp h)
    refine ⟨r, s, hr, hs, ?_, h⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [eq_mul_inv_iff_mul_eq₀ (eva_108 _ hs)]
    exact h
  have com_102 : ∀ (x : 𝓞 K) (hx : x ≠ 0), ∃ B : Ideal (𝓞 K), ideal_support_condition_1 K S B ∧ B ≠ ⊥ ∧
      (∃ A, Ideal.span {x} = A * B ∧ ideal_support_condition_3 K S A) ∧
        (δ (Units.mk0 (x : K) (eva_108 x hx)) : ℂ) = d.toFun B := by
    intro x hx
    obtain ⟨A, B, hAB, hA, hB⟩ := exists_local_analytic_coefficient S hS _ (hlo_136 x hx)
    exact ⟨B, hB, (ne_bot_of_mul_ne_bot A B (hAB ▸ hlo_136 x hx)).2, ⟨A, hAB, hA⟩,
      hδ x _ A B rfl hAB hA hB⟩
  have exists_det_difference_representation : local_unit_subgroup K n S k ≤ δ.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro u ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      have ten_101 : ∀ (x : 𝓞 K) (hx : x ≠ 0), δ (Units.mk0 (x : K) (eva_108 x hx)) ^ n = 1 := by
        intro x hx
        obtain ⟨B, hB, hB0, -, wed_100⟩ := com_102 x hx
        ext
        rw [Units.val_pow_eq_pow_val, wed_100, Units.val_one]
        exact hd B hB0 (hcop B hB)
      obtain ⟨r, s, hr, hs, wed_100, -⟩ := h_loc_19293 v
      rw [powMonoidHom_apply, map_pow, wed_100, map_mul, map_inv, mul_pow, inv_pow, ten_101 r hr,
        ten_101 s hs, inv_one, mul_one]
    · intro γ hγ
      rw [MonoidHom.mem_ker]
      have h_loc_18694 : ∀ p ∈ S, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (γ : K) * (y : K) = (x : K) ∧
          x - y ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        unfold ideal_unit_subgroup at hγ
        rw [Subgroup.mem_iInf] at hγ
        exact (two_operator_vanishing_principle.submodule_group_condition_8.mem_congruence_subgroup_iff p k γ).mp (Subgroup.mem_iInf.mp (hγ p) hp)
      choose! indexed_field_element adic_matrix_lifting_of_estimates hxf hyf h_arg_6371 h_arg_7569 using h_loc_18694
      obtain ⟨s, hs0, hsS, w, hw⟩ : ∃ s : 𝓞 K, s ≠ 0 ∧ (∀ p ∈ S, s ∉ p) ∧
          ∃ w : 𝓞 K, (s : K) * (γ : K) = (w : K) := by
        by_cases h_loc_16074 : S = ∅
        · obtain ⟨r, s, hr, hs, -, hrs⟩ := h_loc_19293 γ
          exact ⟨s, hs, by simp [h_loc_16074], r, by rw [mul_comm]; exact hrs⟩
        · let D : Ideal (𝓞 K) := Ideal.span {t | ∃ p ∈ S, t = adic_matrix_lifting_of_estimates p}
          have hD : ∀ t ∈ D, ∃ w : 𝓞 K, (t : K) * (γ : K) = (w : K) := by
            intro t ht
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨p, hp, rfl⟩ := ht
              exact ⟨indexed_field_element p, by rw [mul_comm]; exact h_arg_6371 p hp⟩
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨weight_add, hwa⟩ := ha
              obtain ⟨exists_diagonalizing_matrix, hwb⟩ := hb
              refine ⟨weight_add + exists_diagonalizing_matrix, ?_⟩
              rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add,
                map_add, add_mul]
              exact congrArg₂ (· + ·) hwa hwb
            | smul c a _ ha =>
              obtain ⟨weight_add, hwa⟩ := ha
              refine ⟨c * weight_add, ?_⟩
              rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
                map_mul, map_mul, mul_assoc]
              exact congrArg _ hwa
          have h_loc_6066 : ∀ p ∈ S, IsCoprime D p := by
            intro p hp
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h
            have heq := (hS p hp).eq_of_le h le_sup_right
            have hmem : adic_matrix_lifting_of_estimates p ∈ D ⊔ p := Ideal.mem_sup_left (Ideal.subset_span ⟨p, hp, rfl⟩)
            rw [← heq] at hmem
            exact hyf p hp hmem
          have hcp : IsCoprime D (∏ p ∈ S, p) := IsCoprime.prod_right h_loc_6066
          rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcp
          obtain ⟨s, h_loc_15195, t, ht, hst⟩ := hcp
          have hsS : ∀ p ∈ S, s ∉ p := by
            intro p hp commuting_matrix_polynomial_relation
            have htp : t ∈ p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp) ht
            exact (hS p hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hst ▸ p.add_mem commuting_matrix_polynomial_relation htp))
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr h_loc_16074
          exact ⟨s, fun h => hsS p0 hp0 (h ▸ p0.zero_mem), hsS, hD s h_loc_15195⟩
      have hr0 : w ≠ 0 := by
        rintro rfl
        have h0 : ((0 : 𝓞 K) : K) = 0 := map_zero _
        rw [h0, mul_eq_zero] at hw
        exact hw.elim (eva_108 s hs0) γ.ne_zero
      have hwy : ∀ p ∈ S, w * adic_matrix_lifting_of_estimates p = s * indexed_field_element p := by
        intro p hp
        have h1 := h_arg_6371 p hp
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_mul]
        linear_combination (-((adic_matrix_lifting_of_estimates p : 𝓞 K) : K)) * hw + (s : K) * h1
      have hrS : ∀ p ∈ S, w ∉ p := by
        intro p hp hwp
        have := (hS p hp).isPrime
        have h2 : s * indexed_field_element p ∈ p := hwy p hp ▸ p.mul_mem_right _ hwp
        rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h | h
        exacts [hsS p hp h, hxf p hp h]
      have h_mem_1741 : ∀ p ∈ S, w - s ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        have h1 : (w - s) * adic_matrix_lifting_of_estimates p ∈ p ^ k := by
          have e : (w - s) * adic_matrix_lifting_of_estimates p = s * (indexed_field_element p - adic_matrix_lifting_of_estimates p) := by
            rw [sub_mul, hwy p hp]; ring
          rw [e]; exact Ideal.mul_mem_left _ _ (h_arg_7569 p hp)
        rcases Ideal.IsPrime.mem_pow_mul p h1 with h | h
        exacts [h, absurd h (hyf p hp)]
      have h_lt_729 : w - s ∈ d.modulus :=
        mem_ideal_of_mem_prime_powers S k d.modulus d.modulus_ne_bot hsupp hk _ h_mem_1741
      obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 K, a ≠ 0 ∧ s * a - 1 ∈ d.modulus := by
        have hc := hcop _ (exists_ad_nilpotent_eigenvector_of_row_pairings s hsS)
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hc
        obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, hy⟩ := hc
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
        have hsa : s * a - 1 ∈ d.modulus := by
          have e : s * a - 1 = -y2 := by linear_combination hy
          rw [e]; exact d.modulus.neg_mem hy2
        by_cases ha0 : a = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (1 : 𝓞 K) ∈ d.modulus := by simpa [ha0] using d.modulus.neg_mem hsa
          rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
        · exact ⟨a, ha0, hsa⟩
      have height_bound_prod : ∀ x : 𝓞 K, x ≠ 0 → x * a - 1 ∈ d.modulus →
          d.toFun (Ideal.span {x}) * d.toFun (Ideal.span {a}) = 1 := by
        intro x hx hxa
        rw [← d.map_mul, Ideal.span_singleton_mul_span_singleton,
          d.map_span _ (mul_ne_zero hx ha0) hxa, h_loc_17422, Finset.prod_empty]
      have hwa : w * a - 1 ∈ d.modulus := by
        have e : w * a - 1 = (w - s) * a + (s * a - 1) := by ring
        rw [e]; exact d.modulus.add_mem (d.modulus.mul_mem_right _ h_lt_729) ha
      have h1 := height_bound_prod w hr0 hwa
      have h2 := height_bound_prod s hs0 ha
      have hda : d.toFun (Ideal.span {a}) ≠ 0 := fun h => by
        rw [h, mul_zero] at h2; exact zero_ne_one h2
      have heq : d.toFun (Ideal.span {w}) = d.toFun (Ideal.span {s}) :=
        mul_right_cancel₀ hda (h1.trans h2.symm)
      have h_loc_5722 : ∀ (x : 𝓞 K) (hx : x ≠ 0), (∀ p ∈ S, x ∉ p) →
          (δ (Units.mk0 (x : K) (eva_108 x hx)) : ℂ) = d.toFun (Ideal.span {x}) := by
        intro x hx hxS
        refine hδ x _ ⊤ _ rfl (by rw [Ideal.top_mul]) ?_ (exists_ad_nilpotent_eigenvector_of_row_pairings x hxS)
        intro Q hQ hle
        exact (hQ.ne_top (top_le_iff.mp hle)).elim
      have hγ' : γ = Units.mk0 (w : K) (eva_108 w hr0) * (Units.mk0 (s : K) (eva_108 s hs0))⁻¹ := by
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [eq_mul_inv_iff_mul_eq₀ (eva_108 s hs0), mul_comm]
        exact hw
      rw [hγ', map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_loc_5722 w hr0 hrS, h_loc_5722 s hs0 hsS, heq]
    · intro u hu
      rw [MonoidHom.mem_ker]
      obtain ⟨r, s, hr, hs, wed_100, hrs⟩ := h_loc_19293 u
      obtain ⟨monodromy_comparison_condition, h_subset_119, h_le_467, ⟨ConjugateIntegralOrder, h_loc_16908, h_le_3989⟩, h_loc_306⟩ := com_102 r hr
      obtain ⟨AnalyticParametrization, hBs, h_le_4388, ⟨As, h_le_5298, hAs⟩, hvs⟩ := com_102 s hs
      have hB : monodromy_comparison_condition = AnalyticParametrization := by
        apply eq_of_normalized_factor_counts monodromy_comparison_condition AnalyticParametrization h_le_467 h_le_4388
        intro q hq
        rw [count_normalized_factors_eq S _ ConjugateIntegralOrder monodromy_comparison_condition (hlo_136 r hr) h_loc_16908 h_le_3989 h_subset_119 q hq,
          count_normalized_factors_eq S _ As AnalyticParametrization (hlo_136 s hs) h_le_5298 hAs hBs q hq]
        split_ifs with h_mem_1460
        · rfl
        · have h_loc_10071 : u ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K q 0 := by
            unfold two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup at hu
            rw [Subgroup.mem_iInf] at hu
            exact Subgroup.mem_iInf.mp (hu q) ⟨hq, h_mem_1460⟩
          have := hq.isPrime
          obtain ⟨x, y, hx, hy, hxy, -⟩ := (two_operator_vanishing_principle.submodule_group_condition_8.mem_congruence_subgroup_iff q 0 u).mp h_loc_10071
          have hx0 : x ≠ 0 := fun h => hx (h ▸ q.zero_mem)
          have hy0 : y ≠ 0 := fun h => hy (h ▸ q.zero_mem)
          have hint : r * y = s * x := by
            apply RingOfIntegers.coe_injective
            rw [map_mul, map_mul]
            linear_combination (-(y : K)) * hrs + (s : K) * hxy
          have h := congrArg
            (fun z => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})))
            hint
          simp only [← Ideal.span_singleton_mul_span_singleton] at h
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (hlo_136 r hr) (hlo_136 y hy0),
            UniqueFactorizationMonoid.normalizedFactors_mul (hlo_136 s hs) (hlo_136 x hx0),
            Multiset.count_add, Multiset.count_add,
            factor_count_zero_of_not_le (Ideal.span {y}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            factor_count_zero_of_not_le (Ideal.span {x}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            add_zero, add_zero] at h
          exact h
      rw [wed_100, map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_loc_306, hvs, hB]
  refine ⟨QuotientGroup.lift _ δ exists_det_difference_representation, ?_⟩
  intro ρ hρ I hI hIS
  obtain ⟨J, a, b, ha, hb, blo_104, hab, h_loc_8545⟩ := nonvanishing_on_closed_ball_of_frequently I hI
  have hu : ((Units.mk0 (b : K) (eva_108 b hb) * (Units.mk0 (a : K) (eva_108 a ha))⁻¹ : Kˣ) : K) *
      (a : K) = b := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel_right₀ (eva_108 a ha) _
  rw [hρ I J a b _ hI blo_104 ha h_loc_8545 hab hu, QuotientGroup.lift_mk, map_mul, map_inv]
  obtain ⟨Dua_101, h_le_6021, h_arg_2145, ⟨eventual_valuation_property, h_arg_13138, hAa⟩, hva⟩ := com_102 a ha
  obtain ⟨block_fractional_action, h_loc_7283, h_arg_5444, ⟨Ab, h_arg_9956, h_loc_23078⟩, hvb⟩ := com_102 b hb
  have hBI : Dua_101 * I = block_fractional_action := by
    apply eq_of_normalized_factor_counts _ _ (fun h => (Ideal.mul_eq_bot.mp h).elim h_arg_2145 hI) h_arg_5444
    intro q hq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul h_arg_2145 hI, Multiset.count_add,
      count_normalized_factors_eq S _ eventual_valuation_property Dua_101 (hlo_136 a ha) h_arg_13138 hAa h_le_6021 q hq,
      count_normalized_factors_eq S _ Ab block_fractional_action (hlo_136 b hb) h_arg_9956 h_loc_23078 h_loc_7283 q hq]
    split_ifs with h_mem_1460
    · rw [factor_count_zero_of_not_le I q (hIS q h_mem_1460)]
    · have h := congrArg (fun X => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors X)) hab
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (hlo_136 a ha) hI,
        UniqueFactorizationMonoid.normalizedFactors_mul (hlo_136 b hb) blo_104, Multiset.count_add,
        Multiset.count_add, factor_count_zero_of_not_le J q (fun h => h_mem_1460 (h_loc_8545 q hq h)), add_zero] at h
      exact h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hvb, hva, ← hBI, d.map_mul]
  have hda : d.toFun Dua_101 ≠ 0 := fun h => ((d.eq_zero_iff Dua_101 h_arg_2145).mp h) (hcop Dua_101 h_le_6021)
  rw [mul_comm (d.toFun Dua_101), mul_assoc, mul_inv_cancel₀ hda, mul_one]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
