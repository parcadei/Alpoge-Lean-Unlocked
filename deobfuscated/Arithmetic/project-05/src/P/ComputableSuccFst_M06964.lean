module
public import P.IntegralPolynomialBound_M01553

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

namespace computable_auxiliary_bounds

theorem computable_succ_fst {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem computable_binary_polynomial_bound_1 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (polynomial_iteration_bound T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (computable_succ_fst hT)

theorem computable_unary_polynomial_bound {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (integral_polynomial_bound T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end computable_auxiliary_bounds

open computable_auxiliary_bounds in
theorem computable_auxiliary_bounds_1 : computable_auxiliary_bounds := fun _ hT =>
  ⟨computable_binary_polynomial_bound_1 hT, computable_unary_polynomial_bound hT⟩

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
