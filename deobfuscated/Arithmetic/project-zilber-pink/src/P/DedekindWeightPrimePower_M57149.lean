import Mathlib
import P.NumberFieldNormBound_M08264
import P.PrimeMemOfAbsNormPowEq_M25078
import P.AbsNormEqPrimePowOrder_M10433
import P.CardPrimesMulOrderEqTotient_M03382

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dedekind_weight_prime_power {p k : ℕ} (hp : p.Prime) (h_loc_6042 : ¬ p ∣ N)
    (hk : 1 ≤ k) :
    DedekindSeries.number_field_von_mangoldt K (p ^ k) =
      if orderOf (p : ZMod N) ∣ k then (N.totient : ℝ) * Real.log p else 0 := by
  classical
  have hcard := card_primes_mul_order_eq_totient (K := K) hp h_loc_6042
  set f := orderOf (p : ZMod N) with hf
  have h_le_3987 : 0 < N.totient := Nat.totient_pos.mpr (NeZero.pos N)
  have eq_zero_of_rat_mul_integral : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hcard; omega
    · exact h
  have hS : Set.Finite {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul] at hcard
    omega
  have hinner : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ j ∈ Finset.Icc 1 (p ^ k), if Ideal.absNorm v.asIdeal ^ j = p ^ k then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
        if (p : 𝓞 K) ∈ v.asIdeal then (if f ∣ k then (f : ℝ) * Real.log p else 0) else 0 := by
    intro v
    by_cases wed_100 : (p : 𝓞 K) ∈ v.asIdeal
    · rw [if_pos wed_100]
      have hN : Ideal.absNorm v.asIdeal = p ^ f := abs_norm_eq_prime_pow_order v hp h_loc_6042 wed_100
      rw [hN]
      have key : ∀ j, (p ^ f) ^ j = p ^ k ↔ f * j = k := fun j => by
        rw [← pow_mul]; exact (Nat.pow_right_injective hp.two_le).eq_iff
      simp_rw [key]
      split_ifs with h_inj_122
      · obtain ⟨m, rfl⟩ := h_inj_122
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]; push_cast; rw [Real.log_pow]
        · intro j _ hj
          rw [if_neg]
          intro h
          exact hj (Nat.eq_of_mul_eq_mul_left eq_zero_of_rat_mul_integral h)
        · intro hm'
          exfalso
          apply hm'
          rw [Finset.mem_Icc]
          refine ⟨hm, ?_⟩
          calc m ≤ p ^ m := (Nat.lt_pow_self hp.one_lt).le
            _ ≤ p ^ (f * m) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left m eq_zero_of_rat_mul_integral)
      · apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h
        exact h_inj_122 ⟨j, h.symm⟩
    · rw [if_neg wed_100]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro h
      exact wed_100 (prime_mem_of_abs_norm_pow_eq v hp (Finset.mem_Icc.mp hj).1 h)
  rw [DedekindSeries.number_field_von_mangoldt, finsum_congr hinner]
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => if f ∣ k then (f : ℝ) * Real.log p else 0)
      (fun v wed_100 => if_pos (show (p : 𝓞 K) ∈ v.asIdeal from (Set.Finite.mem_toFinset hS).mp wed_100))]
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    split_ifs with h_inj_122
    · rw [← mul_assoc]
      have hc : (({v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard : ℕ) : ℝ) * (f : ℝ) =
          (N.totient : ℝ) := by exact_mod_cast hcard
      rw [hc]
    · simp
  · intro v wed_100
    rw [Function.mem_support] at wed_100
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact wed_100 (if_neg h)


end SchemeSetting_1

end Deduction_1
