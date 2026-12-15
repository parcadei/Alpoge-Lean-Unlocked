import Mathlib
import P.DedekindExtensionCondition_M60708

namespace w_arith.E.MultiplicativeMajorantFamily
open NumberField IsDedekindDomain

noncomputable def complex_auxiliary_function_1 : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem map_mem_map_ideal_iff (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : complex_auxiliary_function_1 x ∈ I.map complex_auxiliary_function_1 ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective complex_auxiliary_function_1 complex_auxiliary_function_1.surjective).1 h
    exact complex_auxiliary_function_1.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem complex_auxiliary_function_1

theorem abs_norm_map_rational_integers (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map complex_auxiliary_function_1) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map complex_auxiliary_function_1) complex_auxiliary_function_1 rfl).toEquiv

theorem span_abs_norm_eq_map (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map complex_auxiliary_function_1 := by
  rw [abs_norm_map_rational_integers]
  exact Int.ideal_span_absNorm_eq_self _

theorem int_cast_mem_iff_abs_norm_dvd (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_abs_norm_eq_map, ← map_mem_map_ideal_iff, map_intCast, Int.cast_id]

theorem prime_abs_norm_height_one_rational (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have blo_104 : (v.asIdeal.map complex_auxiliary_function_1).IsPrime := Ideal.map_isPrime_of_equiv complex_auxiliary_function_1
  rw [← span_abs_norm_eq_map] at blo_104
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 blo_104)

theorem height_one_ideal_criterion_2 : dedekind_extension_condition_39 := by
  intro v
  refine ⟨prime_abs_norm_height_one_rational v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← int_cast_mem_iff_abs_norm_dvd, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem height_one_ideal_comparison : rat_prime_abs_norm_injective := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map complex_auxiliary_function_1 = w.asIdeal.map complex_auxiliary_function_1 := by
    rw [← span_abs_norm_eq_map, ← span_abs_norm_eq_map, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← map_mem_map_ideal_iff, h', map_mem_map_ideal_iff]

end w_arith.E.MultiplicativeMajorantFamily
