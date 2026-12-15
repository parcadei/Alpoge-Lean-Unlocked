import Mathlib
import P.NumberFieldNormBound_M08264
import P.PrimeMemOfAbsNormPowEq_M25078
import P.DedekindWeightPrimePower_M57149
import P.SumDirichletCharactersPrimePower_M87750

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem sum_twisted_mangoldt_with_correction (n : ℕ) :
    (DedekindSeries.number_field_von_mangoldt K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (number_field_norm_bound N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have val_151 : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [sum_dirichlet_characters_prime_power (N := N) hp val_151]
    by_cases h_loc_6042 : p ∣ N
    · have key : DedekindSeries.number_field_von_mangoldt K (p ^ k) = number_field_norm_bound N K (p ^ k) := by
        unfold DedekindSeries.number_field_von_mangoldt number_field_norm_bound
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have h_loc_17970 := prime_mem_of_abs_norm_pow_eq v hp hj1 h
          have h_loc_15339 : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := h_loc_6042
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ h_loc_17970
          rw [if_pos h, if_pos ⟨h_loc_15339, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 h_loc_6042), zero_mul, zero_add, key]
    · have h_loc_9509 : number_field_norm_bound N K (p ^ k) = 0 := by
        unfold number_field_norm_bound
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨h_loc_15339, h⟩
        exact coprime_nat_not_mem_prime_ideal v (prime_mem_of_abs_norm_pow_eq v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 h_loc_6042) h_loc_15339
      rw [h_loc_9509, dedekind_weight_prime_power (N := N) (K := K) hp h_loc_6042 val_151, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨h_loc_6042, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : DedekindSeries.number_field_von_mangoldt K n = 0 := by
      unfold DedekindSeries.number_field_von_mangoldt
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ is_prime_pow_abs_norm_pow v hj1)
    have h_loc_9509 : number_field_norm_bound N K n = 0 := by
      unfold number_field_norm_bound
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ is_prime_pow_abs_norm_pow v hj1)
    rw [hK, h_loc_9509, hΛ]
    simp

end SchemeSetting_1

end Deduction_1
