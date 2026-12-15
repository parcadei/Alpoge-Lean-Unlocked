module
public import P.Bounded_M84184

@[expose] public section

open scoped BigOperators

namespace w_arith.exists_symplectic_action_with_shift.Loc

open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_nat_eq_one_of_coprime_1 {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {m : ℕ}
    (hm : Nat.Coprime q m) : w.valuation L (m : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hm
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (x : 𝓞 L) * (q : 𝓞 L) + (y : 𝓞 L) * (m : 𝓞 L) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hxy
    push_cast at this
    exact this
  rw [← h1]
  exact add_mem (Ideal.mul_mem_left _ _ hq.2) (Ideal.mul_mem_left _ _ hmem)

theorem valuation_nat_cast_eq_pow {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {m : ℕ} (hm : m ≠ 0) :
    w.valuation L (m : L) = w.valuation L (q : L) ^ padicValNat q m := by
  rw [← Nat.factorization_def m hq.1]
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m q]
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    valuation_nat_eq_one_of_coprime_1 hq (Nat.coprime_ordCompl hq.1 hm), mul_one]

theorem valuation_int_cast {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {z : ℤ} (hz : z ≠ 0) :
    w.valuation L (z : L) = w.valuation L (q : L) ^ padicValNat q z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using valuation_nat_cast_eq_pow hq (m := n) (by omega)
  · simpa [Valuation.map_neg] using valuation_nat_cast_eq_pow hq (m := n) (by omega)

theorem valuation_rat_cast {w : IntegralFieldRealization L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    w.valuation L (r : L) = w.valuation L (q : L) ^ padicValRat q r := by
  have tan_101 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  rw [Rat.cast_def, map_div₀, valuation_int_cast hq (Rat.num_ne_zero.2 hr), valuation_nat_cast_eq_pow hq r.den_nz,
    ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ tan_101]
  rfl

theorem number_field_finite_index_condition_1 : domain_values_of_padic_coeff_bounds := by
  intro L _ _ ι _ Φ w q B N a hq hB exists_weighted_homogeneous_monic_relation hcoeff i
  have exc_101 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have mem_base_of_mem_dvr_localizations : w.valuation L (q : L) ≤ 1 := by
    simpa using w.valuation_le_one (K := L) (q : 𝓞 L)
  have anti : ∀ {m n : ℤ}, m ≤ n → w.valuation L (q : L) ^ n ≤ w.valuation L (q : L) ^ m :=
    fun h => zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 exc_101) mem_base_of_mem_dvr_localizations h
  have hρ : w.valuation L (Φ.ρ i) ≤ w.valuation L (q : L) ^ (-(B : ℤ)) := by
    have := hB.1 i
    unfold domain_vector_condition at this
    rwa [map_zpow₀] at this
  unfold domain_vector_condition
  rw [map_zpow₀, aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  by_cases hk : a.coeff k = 0
  · simp [hk]
  · have h_cont_126 : k < Fintype.card ι := by
      have := (le_degree_of_ne_zero hk).trans_lt exists_weighted_homogeneous_monic_relation
      exact_mod_cast this
    have h_loc_22265 : (k : ℤ) ≤ Fintype.card ι := by exact_mod_cast h_cont_126.le
    have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    rw [Rat.smul_def, map_mul, map_pow, valuation_rat_cast hq hk]
    calc w.valuation L (q : L) ^ padicValRat q (a.coeff k) * w.valuation L (Φ.ρ i) ^ k
        ≤ w.valuation L (q : L) ^ (N + Fintype.card ι * B) *
            (w.valuation L (q : L) ^ (-(B : ℤ))) ^ k :=
          mul_le_mul' (anti (hcoeff k hk)) (pow_le_pow_left' hρ k)
      _ = w.valuation L (q : L) ^ (N + Fintype.card ι * B + -(B : ℤ) * k) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ exc_101]
      _ ≤ w.valuation L (q : L) ^ N := anti (by nlinarith)

end w_arith.exists_symplectic_action_with_shift.Loc
