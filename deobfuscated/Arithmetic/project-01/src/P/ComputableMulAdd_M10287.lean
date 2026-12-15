module
public import P.WeierstrassGrowthBound_M76998

@[expose] public section

namespace Corollaries_1

private theorem primrec_binary_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_mul_add (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem natural_computability_property : real_weierstrass_condition_3 := by
  intro C hC
  have mem_of_coeff_mem : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (computable_mul_add 4 5)
  have h_loc_18205 : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) mem_of_coeff_mem)
      (Computable.const 14)
  have h_loc_12932 : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    primrec_binary_nat_pow.to_comp.comp (Computable.const 3) h_loc_18205
  have h_loc_14702 : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    primrec_binary_nat_pow.to_comp.comp (computable_mul_add 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp h_loc_12932 h_loc_14702

end Corollaries_1
