import P.ModelLiftingPrinciples_M96061

open KaehlerDifferential

namespace w_arith.dyadic_derivation_condition.ValuationFamily_1

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem prime_tower_comparison {O : ValuationSubring E} {S : Set E} {x : E} (hx : x ∈ O) {ω : Ω[E⁄k]}
    (h : ω ∈ dis_101 k O S) : x • ω ∈ dis_101 k O S :=
  (dis_101 k O S).smul_mem ⟨x, hx⟩ h

theorem galois_invariant_descent {O : ValuationSubring E} {S : Set E} {y : E} (hy : y ∈ S) : derivation_eval_quotient k y ∈ dis_101 k O S :=
  Submodule.subset_span ⟨y, hy, rfl⟩

theorem derivation_mul_div_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : derivation_eval_quotient k (x * y) = derivation_eval_quotient k x + derivation_eval_quotient k y := by
  have h1 : (x * y)⁻¹ * x = y⁻¹ := by field_simp
  have h2 : (x * y)⁻¹ * y = x⁻¹ := by field_simp
  simp only [derivation_eval_quotient, Derivation.leibniz, smul_add, smul_smul, h1, h2, add_comm]

theorem derivation_quotient_one : derivation_eval_quotient k (1 : E) = 0 := by simp [derivation_eval_quotient]

theorem log_derivative_pow_1 {x : E} (hx : x ≠ 0) (n : ℕ) : derivation_eval_quotient k (x ^ n) = n • derivation_eval_quotient k x := by
  induction n with
  | zero => simp [derivation_quotient_one]
  | succ n ih => rw [pow_succ, derivation_mul_div_mul (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem valuation_eq_one_of_off_boundary {O : ValuationSubring E} {x : E} (hx0 : x ≠ 0) (hx : x ∈ O) (hx' : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have h1 := (O.valuation_le_one_iff x).2 hx
  have h2 := (O.valuation_le_one_iff x⁻¹).2 hx'
  rw [map_inv₀] at h2
  have h0 : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem valuation_nat_cast_eq_pow [CharZero k] {O : ValuationSubring E} (hk : ∀ a : k, algebraMap k E a ∈ O) {n : ℕ}
    (hn : n ≠ 0) : O.valuation (n : E) = 1 := by
  have e1 : (n : E) = algebraMap k E n := (map_natCast _ n).symm
  have e2 : (n : E)⁻¹ = algebraMap k E (n : k)⁻¹ := by rw [map_inv₀, map_natCast]
  have h0 : (n : E) ≠ 0 := e1 ▸ (map_ne_zero (algebraMap k E)).2 (Nat.cast_ne_zero.2 hn)
  exact valuation_eq_one_of_off_boundary h0 (e1 ▸ hk _) (e2 ▸ hk _)

theorem derivation_algebra_map_mem {K : Type} [Field K] [Algebra K E] {O : ValuationSubring E} {a : K}
    (ha : algebraMap K E a ∈ O) : D k E (algebraMap K E a) ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  have key : ∀ b : K, O.valuation (algebraMap K E b) = 1 →
      D k E (algebraMap K E b) ∈ dis_101 k O (Set.range (algebraMap K E)) := by
    intro b hb
    have analytic_polynomial_condition_of_special_linear : algebraMap K E b ≠ 0 := by
      intro h
      rw [h, map_zero] at hb
      exact zero_ne_one hb
    have e : D k E (algebraMap K E b) = algebraMap K E b • derivation_eval_quotient k (algebraMap K E b) := by
      simp [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear]
    rw [e]
    exact prime_tower_comparison ((O.valuation_le_one_iff _).1 hb.le) (galois_invariant_descent ⟨b, rfl⟩)
  rcases ((O.valuation_le_one_iff _).2 ha).lt_or_eq with h | h
  · have h1 : O.valuation (algebraMap K E (1 + a)) = 1 := by
      rw [map_add, map_one]
      rw [← map_one O.valuation] at h
      rw [Valuation.map_add_eq_of_lt_left _ h, map_one]
    have h2 := key _ h1
    simpa [map_add] using h2
  · exact key a h

end w_arith.dyadic_derivation_condition.ValuationFamily_1
