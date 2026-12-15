import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid in
private def modify_ideal (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma normalized_factor_is_maximal {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have eva_108 : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P eva_108

private lemma modify_ideal_mul (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (blo_104 : J ≠ ⊥) : modify_ideal S (I * J) = modify_ideal S I * modify_ideal S J := by
  classical
  unfold modify_ideal
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI blo_104, Multiset.filter_add,
    Multiset.prod_add]

private lemma modify_ideal_top (S : Finset (Ideal (𝓞 K))) : modify_ideal S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold modify_ideal
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma modify_ideal_mul_of_disjoint_support (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : ideal_support_condition_3 K S A) (hB : ideal_support_condition_1 K S B) : modify_ideal S (A * B) = B := by
  classical
  have h_ne_zero_861 : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [modify_ideal_mul S h_ne_zero_861 hB0]
  have h1 : modify_ideal S A = ⊤ := by
    unfold modify_ideal
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (normalized_factor_is_maximal hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : modify_ideal S B = B := by
    unfold modify_ideal
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP h_loc_14536
      exact hB P h_loc_14536 (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma modify_ideal_ne_bot (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : modify_ideal S I ≠ ⊥ := by
  classical
  unfold modify_ideal
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma modify_ideal_coprime (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : ideal_support_condition_1 K S (modify_ideal S I) := by
  classical
  intro p hp hle
  unfold modify_ideal at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have h_monic_31 := normalized_factor_is_maximal hQ.1
  have : Q = p := h_monic_31.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem exists_ideal_character_extension_1 (d : IdealCharacterData K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → ideal_support_condition_3 K S A → ideal_support_condition_1 K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have eva_108 : ∀ I : Ideal (𝓞 K), d.toFun (modify_ideal S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (modify_ideal_ne_bot S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact modify_ideal_coprime S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (modify_ideal S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, modify_ideal_top, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          modify_ideal_mul S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (modify_ideal S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact eva_108 _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B h_loc_24253 hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using h_loc_24253)
  have hlo_136 : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, h_loc_24253, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (modify_ideal S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, modify_ideal_mul_of_disjoint_support S (hAB ▸ hlo_136) hA hB]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
