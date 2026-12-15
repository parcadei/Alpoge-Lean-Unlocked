import P.IntegralConjugateFamily_M50007
import Mathlib.RingTheory.Algebraic.Denominator

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_1.analytic_polynomial_condition

open NumberField IsDedekindDomain Polynomial

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_lt_one_iff (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    FinitePlace.mk v (algebraMap (𝓞 F) F a) < 1 ↔ a ∈ v.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F v a

theorem valuation_le_one_of_is_integral (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem integral_of_finite_places_le_one_1 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F u fun v => by
    have h := hu (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
    exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem nat_cast_le_one_of_nonarchimedean_2 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using valuation_le_one_of_is_integral w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem finite_place_nat_eq_one_of_lt_prime (w : FinitePlace F) {q c : ℕ} (hq : q.Prime) (hc : ¬ q ∣ c)
    (hw : w (q : F) < 1) :
    w (c : F) = 1 := by
  refine le_antisymm (nat_cast_le_one_of_nonarchimedean_2 w c) (not_lt.1 fun h => ?_)
  have mem : ∀ n : ℕ, w (n : F) < 1 → (n : 𝓞 F) ∈ (FinitePlace.maximalIdeal w).asIdeal :=
      fun n hn =>
    (finite_place_lt_one_iff _ _).1 (by rwa [FinitePlace.mk_maximalIdeal, map_natCast])
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hc)).map
    (Int.castRingHom (𝓞 F))
  simp only [eq_intCast, Int.cast_natCast] at hab
  refine (FinitePlace.maximalIdeal w).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem q hw)) (Ideal.mul_mem_left _ _ (mem c h))

theorem exists_integral_power_quotient {q : ℕ} (hq : q.Prime) {u : F} (hu : IsIntegral ℤ u)
    (hw : ∀ w : FinitePlace F, w (q : F) < 1 → w u < 1) : ∃ k : ℕ,
        IsIntegral ℤ (u ^ (k + 1) / q) := by
  let a : 𝓞 F := ⟨u, hu⟩
  have ha : algebraMap (𝓞 F) F a = u := rfl
  have h_loc_1568 : a ∈ (Ideal.span {(q : 𝓞 F)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨blo_104, h_prime_5⟩
    have tan_101 : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    have h_loc_16021 : J ≠ ⊥ := fun h => tan_101 (by simpa [h] using blo_104 (Ideal.mem_span_singleton_self _))
    let v : HeightOneSpectrum (𝓞 F) := ⟨J, h_prime_5, h_loc_16021⟩
    have hqv : FinitePlace.mk v (q : F) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 F) F), finite_place_lt_one_iff]
      exact blo_104 (Ideal.mem_span_singleton_self _)
    have := hw _ hqv
    rw [← ha] at this
    exact (finite_place_lt_one_iff v a).1 this
  obtain ⟨n, hn⟩ := h_loc_1568
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hn
  have hb' := congrArg (algebraMap (𝓞 F) F) hb
  simp only [map_mul, map_pow, map_natCast, ha] at hb'
  have tan_101 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  refine ⟨n, ?_⟩
  have heq : u ^ (n + 1) / q = u * algebraMap (𝓞 F) F b := by
    rw [div_eq_iff tan_101, pow_succ, ← hb']
    ring
  rw [heq]
  exact hu.mul (RingOfIntegers.isIntegral_coe b)

theorem evaluate_eisenstein_pair (τ : F →+* ℂ) (x : F) (R : ℚ[X]) : aeval (τ x) R = τ (aeval x R) :=
  aeval_algHom_apply τ.toRatAlgHom x R

omit [NumberField F] in
theorem is_integral_embedding_iff (τ : F →+* ℂ) (u : F) : IsIntegral ℤ (τ u) ↔ IsIntegral ℤ u :=
  isIntegral_algHom_iff τ.toIntAlgHom τ.injective

end ExplicitBounds_1.NumberFieldIdeals_1.analytic_polynomial_condition

namespace ExplicitBounds_1.NumberFieldIdeals_1

open NumberField Polynomial NumberFieldIdeals_1.analytic_polynomial_condition

theorem dedekind_prime_estimate : finite_place_eval_integrality_criterion := by
  intro F _ _ τ m q x R h_loc_1568 hq hqm hw
  have tan_101 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have halg : IsAlgebraic ℤ ((q : F) * aeval x R) :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.mpr (.of_finite ℚ _)
  obtain ⟨e, c, hqc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd halg.natDenominator_ne_zero q
      hq.ne_one
  have h_mem_2318 := Algebra.isIntegral_natDenominator_smul ((q : F) * aeval x R)
  rw [nsmul_eq_mul, hD] at h_mem_2318
  push_cast at h_mem_2318
  have hc : IsIntegral ℤ ((c : F) * ((q : F) * aeval x R)) :=
      integral_of_finite_places_le_one_1 fun w => by
    by_cases hwq : w (q : F) < 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg w _) (nat_cast_le_one_of_nonarchimedean_2 w c)).trans (hw w hwq).le
    · have h1 : w (q : F) = 1 := le_antisymm (nat_cast_le_one_of_nonarchimedean_2 w q) (not_lt.1 hwq)
      have := valuation_le_one_of_is_integral w h_mem_2318
      simpa [map_mul, map_pow, h1] using this
  obtain ⟨k, hk⟩ := exists_integral_power_quotient hq hc fun w hwq => by
    rw [map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg w _) (nat_cast_le_one_of_nonarchimedean_2 w c)).trans_lt (hw w hwq)
  have hR : aeval (τ x) (C ((c : ℚ) * q) * R) = τ ((c : F) * ((q : F) * aeval x R)) := by
    rw [evaluate_eisenstein_pair]
    simp [mul_assoc]
  have hτ : IsIntegral ℤ (aeval (τ x) (C ((c : ℚ) * q) * R) ^ (k + 1) / q) := by
    rw [hR, ← map_pow, ← map_natCast τ q, ← map_div₀, is_integral_embedding_iff]
    exact hk
  have h_mem_2362 := h_loc_1568 (C ((c : ℚ) * q) * R) q k hq hqm hτ
  rw [hR, ← map_natCast τ q, ← map_div₀, is_integral_embedding_iff,
    show (c : F) * ((q : F) * aeval x R) / q = c * aeval x R by field_simp] at h_mem_2362
  intro w hwq
  have := valuation_le_one_of_is_integral w h_mem_2362
  rwa [map_mul, analytic_polynomial_condition.finite_place_nat_eq_one_of_lt_prime w hq hqc hwq, one_mul] at this

end ExplicitBounds_1.NumberFieldIdeals_1
