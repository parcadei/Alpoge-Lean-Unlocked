import P.PrimeStabilizerCondition_M41859
import Mathlib.NumberTheory.NumberField.Discriminant.Different

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.radical_discriminant_support
open CountingFields_1

open NumberField IsDedekindDomain Polynomial

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem minpoly_derivative_at_unramified_prime {l : ℕ} (hl : l ≠ 0) (P : Ideal (𝓞 M)) [hP : P.IsPrime]
    (x : 𝓞 M) (c : 𝓞 K) (hx : x ^ l = algebraMap (𝓞 K) (𝓞 M) c)
    (hc : c ∉ P.comap (algebraMap (𝓞 K) (𝓞 M))) (h_loc_11775 : (l : 𝓞 M) ∉ P) :
    aeval x (derivative (minpoly (𝓞 K) x)) ∉ P := by
  have scaled_root_bound : aeval x (X ^ l - C c) = 0 := by simp [hx]
  have hint : IsIntegral (𝓞 K) x := ⟨X ^ l - C c, monic_X_pow_sub_C c hl, by
    rw [← aeval_def, scaled_root_bound]⟩
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint scaled_root_bound
  have has_deriv_at_radial_eval := congrArg (fun q => aeval x (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero, map_natCast, aeval_X_pow] at has_deriv_at_radial_eval
  intro hmem
  have h1 : (l : 𝓞 M) * x ^ (l - 1) ∈ P := by
    rw [has_deriv_at_radial_eval]
    exact P.mul_mem_right _ hmem
  rcases hP.mem_or_mem h1 with h2 | h2
  · exact h_loc_11775 h2
  · apply hc
    rw [Ideal.mem_comap, ← hx]
    exact P.pow_mem_of_mem (hP.mem_of_pow_mem _ h2) l (Nat.pos_of_ne_zero hl)

theorem clear_denominator_pow {D y z n : K} (k : ℕ) (h : z / y ^ (k + 1) * D = n) :
    (D / y) ^ (k + 1) * z = D ^ k * n := by
  rw [← h]
  ring

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.radical_discriminant_support

namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel
open CountingFields_1

open NumberField IsDedekindDomain Polynomial radical_discriminant_support

theorem radical_discriminant_support_holds : radical_discriminant_support := by
  intro K M _ _ _ _ _ m l p z θ hz hθ hadj ten_101 hp hM
  by_contra! h
  obtain ⟨hlm, hK⟩ := h
  have hl : ¬ p ∣ l := fun h' => hlm (dvd_mul_of_dvd_left h' m)
  have hm : ¬ p ∣ m := fun h' => hlm (dvd_mul_of_dvd_right h' l)
  have hlo_200 : l ≠ 0 := by rintro rfl; exact hl (dvd_zero p)
  have key := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M)
  have h_loc_2611 : p ∣ Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 M)) := by
    have h1 : p ∣ (discr M).natAbs := Int.natCast_dvd.mp hM
    rw [key] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact h2
    · exact absurd (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h2)) hK
  obtain ⟨P, h_loc_1119, h_arg_9980, h_loc_22298⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ h_loc_2611
  have h_loc_19178 : differentIdeal (𝓞 K) (𝓞 M) ≤ P := Ideal.le_of_dvd h_loc_22298
  have h_loc_20965 : ∀ n : ℕ, (n : 𝓞 M) ∈ P ↔ p ∣ n := by
    intro n
    have h1 : ((n : ℤ) : 𝓞 M) ∈ P ↔ (n : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under, Ideal.mem_comap, algebraMap_int_eq, eq_intCast]
    rw [h_arg_9980, Ideal.mem_span_singleton, Int.cast_natCast] at h1
    exact h1.trans Int.natCast_dvd_natCast
  set Q : Ideal (𝓞 K) := P.comap (algebraMap (𝓞 K) (𝓞 M)) with h_loc_22225
  have h_prime_13 : Q.IsPrime := Ideal.comap_isPrime _ _
  have h_le_1333 : ∀ n : ℕ, (n : 𝓞 K) ∈ Q ↔ p ∣ n := by
    intro n
    rw [h_loc_22225, Ideal.mem_comap, map_natCast]
    exact h_loc_20965 n
  have h_ne_zero_983 : Q ≠ ⊥ := by
    intro h
    have h1 := (h_le_1333 p).mpr dvd_rfl
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h1
    exact hp.ne_zero h1
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, h_prime_13, h_ne_zero_983⟩
  have hmw : (m : 𝓞 K) ∉ w.asIdeal := fun h => hm ((h_le_1333 m).mp h)
  obtain ⟨y, hy⟩ := ten_101 w hmw
  have bounded_specialize_integer_variables : w.valuation K z ≠ 0 := by simpa using hz
  have uniform_points_of_field_descent : w.valuation K y ^ l ≠ 0 := hy ▸ bounded_specialize_integer_variables
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply uniform_points_of_field_descent
    rw [map_zero, zero_pow hlo_200]
  set u : K := z / y ^ l with h_arg_9824
  have hu : w.valuation K u = 1 := by
    rw [h_arg_9824, map_div₀, map_pow, hy, div_self uniform_points_of_field_descent]
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w u hu.le
  have hd : (d : 𝓞 K) ∉ Q := d.prop
  have hn : n ∉ Q := by
    have h1 := congrArg (w.valuation K) hnd
    rw [map_mul, hu, one_mul, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      (w.intValuation_eq_one_iff_mem_primeCompl (d : 𝓞 K)).mpr d.prop, eq_comm,
      w.intValuation_eq_one_iff_mem_primeCompl] at h1
    exact h1
  set c : 𝓞 K := (d : 𝓞 K) ^ (l - 1) * n with h_arg_12545
  have hc : c ∉ Q := by
    intro h1
    rcases h_prime_13.mem_or_mem h1 with h2 | h2
    · exact hd (h_prime_13.mem_of_pow_mem _ h2)
    · exact hn h2
  set x0 : M := algebraMap K M (algebraMap (𝓞 K) K d / y) * θ with h_arg_6084
  have hx0 : x0 ^ l = algebraMap (𝓞 K) M c := by
    rw [h_arg_6084, mul_pow, hθ, ← map_pow, ← map_mul, IsScalarTower.algebraMap_apply (𝓞 K) K M]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hlo_200)).symm⟩
    rw [h_arg_12545, map_mul, map_pow, Nat.add_sub_cancel]
    exact clear_denominator_pow k hnd
  have h_loc_13030 : IsIntegral (𝓞 K) x0 := ⟨X ^ l - C c, monic_X_pow_sub_C c hlo_200, by
    rw [← aeval_def]
    simp [hx0]⟩
  let x : 𝓞 M := ⟨x0, isIntegral_trans x0 h_loc_13030⟩
  have hx : x ^ l = algebraMap (𝓞 K) (𝓞 M) c := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact hx0.trans (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M c)
  have h_loc_17339 : IntermediateField.adjoin K {x0} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_simple_le_iff]
    have h1 : θ = algebraMap K M (y / algebraMap (𝓞 K) K d) * x0 := by
      have has_matrix_derivative_at_ratio : algebraMap (𝓞 K) K d ≠ 0 := by
        intro h2
        apply hd
        rw [(IsFractionRing.injective (𝓞 K) K).eq_iff.mp (h2.trans (map_zero _).symm)]
        exact Q.zero_mem
      rw [h_arg_6084, ← mul_assoc, ← map_mul, div_mul_div_cancel₀ has_matrix_derivative_at_ratio, div_self hy0, map_one, one_mul]
    rw [h1]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self K x0)
  have h_loc_23110 : Algebra.adjoin K {algebraMap (𝓞 M) M x} = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (h_loc_13030.tower_top (A := K)).isAlgebraic
    change Algebra.adjoin K {x0} = ⊤
    rw [← h1, h_loc_17339, IntermediateField.top_toSubalgebra]
  have hmem := aeval_derivative_mem_differentIdeal (A := 𝓞 K) (K := K) (L := M) x h_loc_23110
  exact minpoly_derivative_at_unramified_prime hlo_200 P x c hx hc (fun h1 => hl ((h_loc_20965 l).mp h1)) (h_loc_19178 hmem)

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel
