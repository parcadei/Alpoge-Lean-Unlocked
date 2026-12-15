module
public import P.ArithmeticPolynomialHypothesis_M53876

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion w_arith.V.EffectiveForm_1

namespace NumberFieldPolynomialRing

private theorem one_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end NumberFieldPolynomialRing

open NumberFieldPolynomialRing in
theorem number_field_polynomial_reduction_8 : arithmetic_polynomial_hypothesis_3 := by
  intro h_loc_7245 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 dif_105 wed_100 h_lt_581
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : w_arith.V.number_field_polynomial_relation_1.derivation_scalar_integrality S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    h_loc_7245 S d _ _ _ (by positivity) (one_le_prime_power_window hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, dif_105, wed_100, h_lt_581⟩

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
