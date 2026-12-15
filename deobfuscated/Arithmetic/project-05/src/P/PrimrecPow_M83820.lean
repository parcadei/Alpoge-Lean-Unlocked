module
public import P.IntegralPolynomialBound_M01553

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

private theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_polynomial_finset_bound :
    Primrec fun x : ℕ × ℕ × ℕ => polynomial_height_bound_3 x.1 x.2.1 x.2.2 :=
  primrec_pow.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem primrec_polynomial_finset_cutoff :
    Primrec fun x : ℕ × ℕ × ℕ => coefficient_bound_of_doubled_height x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) primrec_polynomial_finset_bound))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem recursive_threshold_condition : effective_polynomial_estimate :=
  primrec_polynomial_finset_cutoff.to_comp

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
