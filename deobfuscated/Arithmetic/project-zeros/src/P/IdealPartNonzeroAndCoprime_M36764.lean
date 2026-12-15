import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.CardGaloisIndexType_M27301
import P.ExistsInverseModPrimePow_M93924

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def ideal_part_away_from_set (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem ideal_part_nonzero_and_coprime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : ultrametric_theta_torsion_criterion K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : ideal_part_away_from_set S I ≠ ⊥ ∧ IsCoprime (ideal_part_away_from_set S I) m := by
  constructor
  · intro h
    have hd : ideal_part_away_from_set S I ∣ I := by
      have h1 : ideal_part_away_from_set S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, h_mem_1460⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have tan_101 : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have h_loc_17231 : q.IsPrime := (Ideal.prime_iff_isPrime tan_101).mp hqp
    have h_loc_19743 : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime tan_101 h_loc_17231
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', h_monic_5, h_loc_18293⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at h_loc_18293
      apply h_mem_1460
      apply hS
      unfold ultrametric_theta_torsion_criterion
      rw [Multiset.mem_toFinset, h_loc_18293]
      exact h_monic_5
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra eva_108
    exact hnot ((h_loc_19743.eq_of_le eva_108 le_sup_left).symm ▸ le_sup_right)

private theorem ideal_restriction_mul (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (blo_104 : J ≠ ⊥) : ideal_part_away_from_set S (I * J) = ideal_part_away_from_set S I * ideal_part_away_from_set S J := by
  unfold ideal_part_away_from_set
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem ideal_restriction_top (S : Finset (Ideal (𝓞 K))) : ideal_part_away_from_set S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold ideal_part_away_from_set
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem coprime_ideal_class_congr (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (blo_104 : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : valuation_matches_extension.coprime_ideal_class (M := M) hI = valuation_matches_extension.coprime_ideal_class blo_104 := by
  subst h
  rfl

private theorem galois_index_is_unit (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : valuation_matches_extension.galois_index_type K M m) :
    IsUnit x := by
  have : IsCancelMul (valuation_matches_extension.galois_index_type K M m) := valuation_matches_extension.galois_index_is_cancel_mul K M m
  have : Finite (valuation_matches_extension.galois_index_type K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [valuation_matches_extension.card_galois_index_type]
    exact (ideal_index_pos (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : valuation_matches_extension.galois_index_type K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem galois_index_eq_coprime_class (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : ultrametric_theta_torsion_criterion K m ⊆ S) :
    ∃ Φ : Kˣ →* (valuation_matches_extension.galois_index_type K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : valuation_matches_extension.galois_index_type K M m) =
        valuation_matches_extension.coprime_ideal_class (ideal_part_nonzero_and_coprime m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : valuation_matches_extension.galois_index_type K M m →* (valuation_matches_extension.galois_index_type K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => galois_index_is_unit m hm x)
  let c : 𝓞 K → (valuation_matches_extension.galois_index_type K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (valuation_matches_extension.coprime_ideal_class (ideal_part_nonzero_and_coprime m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← valuation_matches_extension.coprime_ideal_class_of_extension (K := K) (M := M) (m := m)]
    apply coprime_ideal_class_congr
    rw [Ideal.span_singleton_one, ideal_restriction_top]
  have h_loc_18593 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← valuation_matches_extension.coprime_ideal_class_mul]
    apply coprime_ideal_class_congr
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact ideal_restriction_mul S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← h_loc_18593 x y' hx hy', ← h_loc_18593 x' y hx' hy, h]
  have h_inj_48 : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have h_loc_18223 : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply h_inj_48
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ h_inj_48).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ h_inj_48).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (valuation_matches_extension.galois_index_type K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [h_loc_18223 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [h_loc_18223 (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          h_loc_18593 _ _ (hnum a) (hnum b), h_loc_18593 _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (valuation_matches_extension.galois_index_type K M m)ˣ) : valuation_matches_extension.galois_index_type K M m) = _
  rw [h_loc_18223 a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
