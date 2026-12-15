module
public import P.IntegralPolynomialBound_M01553

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

namespace computable_ternary_threshold

theorem computable_polynomial_bound {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => integral_polynomial_bound T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem computable_scaled_polynomial_threshold {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (integral_polynomial_bound T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (computable_polynomial_bound hT))

theorem computable_polynomial_family_bound_1 (hB : effective_polynomial_estimate) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => coefficient_bound_of_doubled_height x.1 x.2.1 (integral_polynomial_bound T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, integral_polynomial_bound T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (computable_polynomial_bound hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end computable_ternary_threshold

open computable_ternary_threshold in
theorem ternary_threshold_of_polynomial_threshold :
    ∀ (_ : computable_polynomial_threshold) (_ : effective_polynomial_estimate), computable_ternary_threshold := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((computable_scaled_polynomial_threshold hT).pair (computable_polynomial_family_bound_1 hB hT)))))).of_eq
    fun _ => rfl

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
