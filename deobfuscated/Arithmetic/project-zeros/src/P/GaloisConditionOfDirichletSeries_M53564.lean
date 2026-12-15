import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.LogSeriesCharacterSumBound_M07671
import P.GaloisIndexInclusion_M66800
import P.PrimeZetaSumLeDegreeMulAdd_M34319
import P.NonprimeNormZetaSumLe_M20776
import P.LogDedekindZetaPrimeSumBounds_M76263
import P.DedekindZetaLogBound_M88879
import P.IdealNormLseriesSummable_M32530
import P.IdealCharacterSeriesBounded_M18406
import P.LeOfEventuallyLogPoleLe_M05048
import P.CardGaloisIndexType_M27301
import P.ExistsRightInverseOfIndependentRows_M62525
import P.PrimeIdealZetaSumMono_M79085
import P.IdealCharacterCondition_M62945
import P.DistinguishedFinitePlaces_M35599
import P.IdealCharacterOfGaloisCharacter_M68879
import P.IdealCharacterSeriesSummable_M64436

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

private lemma exists_character_bound (hH : ideal_character_series_continuation) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (valuation_matches_extension.galois_index_type K M m)] [Finite (valuation_matches_extension.galois_index_type K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : valuation_matches_extension.galois_index_type K M m →* ℂˣ, Real.log ‖(valuation_matches_extension.ideal_character_of_galois_character_1 hm χ).ideal_character_series_1 s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : valuation_matches_extension.galois_index_type K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(valuation_matches_extension.ideal_character_of_galois_character_1 hm χ).ideal_character_series_1 s‖ ≤ B := fun χ hχ =>
    valuation_matches_extension.ideal_character_series_bounded_1 hH _ (valuation_matches_extension.ideal_character_condition_2 hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (valuation_matches_extension.galois_index_type K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 det_eq_weight_two_minor => ?_⟩
  have twisted_real_part_cosine_bound : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : valuation_matches_extension.galois_index_type K M m →* ℂˣ, 0 < ‖(valuation_matches_extension.ideal_character_of_galois_character_1 hm χ).ideal_character_series_1 s‖ :=
    fun χ => norm_pos_iff.mpr (IdealCharacterData.ideal_character_series_ne_zero_1 _ twisted_real_part_cosine_bound)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : valuation_matches_extension.galois_index_type K M m →* ℂˣ))]
  have h1 : Real.log ‖(valuation_matches_extension.ideal_character_of_galois_character_1 hm (1 : valuation_matches_extension.galois_index_type K M m →* ℂˣ)).ideal_character_series_1 s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (valuation_matches_extension.norm_character_series_le_dedekind_zeta _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : valuation_matches_extension.galois_index_type K M m →* ℂˣ),
      Real.log ‖(valuation_matches_extension.ideal_character_of_galois_character_1 hm χ).ideal_character_series_1 s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : valuation_matches_extension.galois_index_type K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 det_eq_weight_two_minor).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : valuation_matches_extension.galois_index_type K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma ideal_character_count (hH : ideal_character_series_continuation) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (valuation_matches_extension.galois_index_type K M m)] [Finite (valuation_matches_extension.galois_index_type K M m →* ℂˣ)] :
    (Nat.card (valuation_matches_extension.galois_index_type K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := valuation_matches_extension.dedekind_zeta_log_bound K
  obtain ⟨C₂, hC₂⟩ := valuation_matches_extension.dedekind_zeta_log_bound M
  obtain ⟨C₃, h_loc_13037⟩ := valuation_matches_extension.log_dedekind_zeta_prime_sum_bounds M
  obtain ⟨C₄, h_loc_13704⟩ := valuation_matches_extension.prime_zeta_sum_le_degree_mul_add (K := K) (M := M) hm
  obtain ⟨C₅, h_le_3560⟩ := valuation_matches_extension.nonprime_norm_zeta_sum_le M
  obtain ⟨C₆, h_loc_16794⟩ := exists_character_bound hH K M m hm
  set h : ℝ := (Nat.card (valuation_matches_extension.galois_index_type K M m) : ℝ) with h_loc_9194
  set n : ℝ := (Module.finrank K M : ℝ) with h_arg_13580
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine valuation_matches_extension.le_of_eventually_log_pole_le h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := hs
  have hb := (h_loc_13037 s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := valuation_matches_extension.prime_ideal_zeta_sum_mono hcov hs1
  have nor_101 := valuation_matches_extension.prime_ideal_zeta_sum_union_le {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := h_loc_13704 s hs1
  have hlo_110 := h_le_3560 s hs1
  have hd := valuation_matches_extension.prime_ideal_zeta_sum_mono (valuation_matches_extension.galois_index_inclusion K M m) hs1
  have he := valuation_matches_extension.log_series_character_sum_bound (M := M) hm s hs1
  have hf := h_loc_16794 s hs1 det_eq_weight_two_minor.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have ist_101 := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have ite_101 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (valuation_matches_extension.distinguished_finite_places_1 K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have ite_102 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have fou_104 := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have iterate_five_apply := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [ist_101, ite_101, ite_102, fou_104, iterate_five_apply]

theorem galois_condition_of_dirichlet_series (hH : ideal_character_series_continuation) : galois_coefficient_condition := by
  intro K M _ _ _ _ _ _ m hm
  rw [← valuation_matches_extension.card_galois_index_type K M m]
  rcases finite_or_infinite (valuation_matches_extension.galois_index_type K M m) with hfin | hinf
  · have := valuation_matches_extension.galois_index_is_cancel_mul K M m
    have : Finite (valuation_matches_extension.galois_index_type K M m →* ℂˣ) := valuation_matches_extension.finite_unramified_algebra_homs
    exact_mod_cast ideal_character_count hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end two_operator_vanishing_principle

end Deduction_1
