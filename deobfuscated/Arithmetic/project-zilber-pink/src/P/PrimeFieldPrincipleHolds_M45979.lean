import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.ExistsBoundedAnnihilatorOfAeval_M86903

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open finitary_prime_condition (PadicComplexValuation)

theorem valuation_nat_eq_one_of_not_dvd_4 {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) (m : ℕ) (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  have e := v.nm (m : ℚ_[l])
  rw [map_natCast] at e
  rw [e]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem integral_of_coprime_multiple (valuation_condition_of_degree_bounds : finitary_prime_condition.kernel_generator_valuation_condition_1) (p : ℕ) (w : ℂ)
    (hw : ∀ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l), l ≠ p → v.ν w ≤ 1) :
    ∀ m : ℕ, 0 < m → m.Coprime p → IsIntegral ℤ ((m : ℂ) * w) → IsIntegral ℤ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro m0 com_124 hm
  by_cases h1 : m = 1
  · subst h1; simpa using hm
  obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd h1
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' l hl.ne_one
  have lp : l ≠ p := by
    rintro rfl
    have : l ∣ Nat.gcd (l ^ e * k) l := Nat.dvd_gcd hlm dvd_rfl
    rw [com_124] at this
    exact hl.ne_one (Nat.dvd_one.1 this)
  have com_109 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at m0)
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hlm
    exact hk hlm
  have hex : ∃ a : ℕ, IsIntegral ℤ ((l : ℂ) ^ a * ((k : ℂ) * w)) :=
    ⟨e, by simpa [mul_assoc] using hm⟩
  classical
  have key : IsIntegral ℤ ((k : ℂ) * w) := by
    rcases h : Nat.find hex with _ | a
    · have := Nat.find_spec hex
      rw [h] at this
      simpa using this
    · have s := Nat.find_spec hex
      rw [h] at s
      have exists_bezout_on_zero_locus := Nat.find_min hex (show a < Nat.find hex by omega)
      obtain ⟨v, wed_100⟩ := (valuation_condition_of_degree_bounds l).2.2 _ a _ le_rfl s exists_bezout_on_zero_locus
      have h2 : v.ν ((k : ℂ) * w) ≤ 1 := by
        rw [map_mul, valuation_nat_eq_one_of_not_dvd_4 v k hk, one_mul]
        exact hw l v lp
      have h3 : v.ν ((k : ℂ) * w) ^ (2 * (minpoly ℚ ((k : ℂ) * w)).natDegree) ≤ 1 :=
        pow_le_one₀ (v.ν.nonneg _) h2
      have h4 : (1 : ℝ) < (l : ℝ) ^ (a + 1) :=
        one_lt_pow₀ (by exact_mod_cast hl.one_lt) (Nat.succ_ne_zero a)
      linarith
  have siegel_uniformization_of_valuation_extension : k < l ^ e * k := by
    have : 1 < l ^ e := Nat.one_lt_pow e0 hl.one_lt
    nlinarith
  exact ih k siegel_uniformization_of_valuation_extension com_109 (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) com_124) key

theorem prime_field_principle_of_valuation (valuation_condition_of_degree_bounds : finitary_prime_condition.kernel_generator_valuation_condition_1) : prime_field_principle := by
  intro p z hp hz wed_100
  obtain ⟨y, frame_residual, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz).exists_integral_multiple
  have hN : IsIntegral ℤ (((y.natAbs : ℕ) : ℂ) * z) := by
    rcases Int.natAbs_eq y with h | h
    · rw [h] at hy; simpa [zsmul_eq_mul] using hy
    · have : IsIntegral ℤ (-(y • z)) := hy.neg
      rw [h] at this; simpa [zsmul_eq_mul] using this
  have is_compatible_lie_extension : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 frame_residual
  obtain ⟨j, m, hmp, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd is_compatible_lie_extension p hp.ne_one
  rw [hm] at hN
  refine ⟨j, integral_of_coprime_multiple valuation_condition_of_degree_bounds p _ ?_ m ?_ ?_ ?_⟩
  · intro l _ v hl
    have lp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h)
    rw [map_mul, map_pow, valuation_nat_eq_one_of_not_dvd_4 v p lp, one_pow, one_mul]
    exact wed_100 l v hl
  · exact Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hm; exact is_compatible_lie_extension hm)
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  · convert hN using 1; push_cast; ring

theorem prime_field_principle_holds_1 : prime_field_principle := prime_field_principle_of_valuation finitary_prime_condition.EventuallyRingHom.valuation_condition_of_degree_bounds

end finite_scale_index.integral_polynomial_hypothesis
