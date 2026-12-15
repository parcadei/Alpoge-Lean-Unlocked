import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.FinitePlacesGeTwo_M92301

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem exists_coprime_ideal_representative {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (lie_103 : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, h_loc_14671, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr h_loc_14671)
  have h_ne_zero_1191 : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have h_le_529 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, blo_104⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h_le_529)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at blo_104
    exact hc0 blo_104
  · rw [blo_104, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [blo_104]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem exists_maximal_independent_subset {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (lie_103 : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ field_absolute_value : (Ideal R)⁰, ClassGroup.mk0 field_absolute_value = c :=
    fun c => ClassGroup.mk0_surjective c
  choose field_absolute_value hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (field_absolute_value c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine exists_coprime_ideal_representative N _ ?_ lie_103
    have := nonZeroDivisors.coe_ne_zero (field_absolute_value c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb blo_104 he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro complex_sequence_estimate h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨blo_104 c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring

theorem witt_lift_exp_compatibility (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ ideal_galois_condition K M p) ∧
    ideal_family_condition M (fun Q => Q.under (𝓞 K) ∈ T) ∧ ideal_family_condition K (· ∈ T) := by
  classical
  obtain ⟨local_pair_relation, hlo_118⟩ := finite_places_ge_two (K := K) (M := M)
  have h_ne_72 : ∀ p ∈ local_pair_relation, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hlo_118 p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set analytic_continuity_condition_10 : Ideal (𝓞 K) := m * ∏ p ∈ local_pair_relation, p with analytic_extension_condition_14
  have h_ne_231 : analytic_continuity_condition_10 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, analytic_extension_condition_14]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact h_ne_72 p hp
  set finite_pair_index_1 : Ideal (𝓞 M) := analytic_continuity_condition_10.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have h_loc_12700 : finite_pair_index_1 ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact h_ne_231
  obtain ⟨h_loc_5598, h_arg_13354, h_arg_156⟩ := exists_maximal_independent_subset analytic_continuity_condition_10 h_ne_231
  obtain ⟨stabilizer_lift_compatibility, h_arg_10448, h_arg_3847⟩ := exists_maximal_independent_subset finite_pair_index_1 h_loc_12700
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ analytic_continuity_condition_10 ≤ p → ¬ m ≤ p ∧ ¬ ideal_galois_condition K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((hlo_118 p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨h_loc_5598.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    stabilizer_lift_compatibility.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, blo_104, h_le_8376⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_arg_13354 J blo_104).1] at h_le_8376
      have hp0 : p ≠ ⊥ := fun h0 => (h_arg_13354 J blo_104).1 (eq_bot_iff.mpr (h0 ▸ h_le_8376.2))
      have hmax : p.IsMaximal := h_le_8376.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (h_arg_13354 J blo_104).2]
      exact sup_le h_le_8376.2 hN
    · obtain ⟨J, blo_104, h_le_8376⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h_le_8376
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_arg_10448 J blo_104).1] at hQ
      have h_ne_zero_368 : Q ≠ ⊥ := fun h0 => (h_arg_10448 J blo_104).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have h_loc_17785 : Q.IsMaximal := hQ.1.isMaximal h_ne_zero_368
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => h_loc_17785.ne_top ?_⟩
      rw [eq_top_iff, ← (h_arg_10448 J blo_104).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, blo_104, a, b, ha, hb, he⟩ := h_arg_3847 I hI
    refine ⟨J, a, b, ha, hb, (h_arg_10448 J blo_104).1, he, fun Q hQ h_loc_10616 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, blo_104, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_arg_10448 J blo_104).1]
    exact ⟨hQ.isPrime, h_loc_10616⟩
  · intro I hI
    obtain ⟨J, blo_104, a, b, ha, hb, he⟩ := h_arg_156 I hI
    refine ⟨J, a, b, ha, hb, (h_arg_13354 J blo_104).1, he, fun Q hQ h_loc_10616 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, blo_104, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_arg_13354 J blo_104).1]
    exact ⟨hQ.isPrime, h_loc_10616⟩

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
