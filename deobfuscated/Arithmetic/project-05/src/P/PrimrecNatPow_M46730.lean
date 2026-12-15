module
public import P.PowTwoPrimeLogCutoffBound_M92472
public import Mathlib.Computability.Primrec.Basic

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace computable_prime_log_bound_1

theorem primrec_nat_pow_4 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_prime_log : Primrec pow_two_prime_log_cutoff_bound := by
  unfold pow_two_prime_log_cutoff_bound prime_log_bound prime_log_cutoff
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    primrec_nat_pow_4.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact primrec_nat_pow_4.comp (Primrec.const 2) parabolic_lie_automorphism_exp_of_nilpotent_ad

end computable_prime_log_bound_1

open computable_prime_log_bound_1 in
public theorem prime_log_estimate_2 : computable_prime_log_bound_1 :=
  primrec_prime_log.to_comp

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
