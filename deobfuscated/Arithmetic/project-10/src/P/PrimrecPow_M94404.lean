module
public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem primrec_three_mul_add_two : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem primrec_polynomial_degree_bound_3 : Primrec two_parameter_polynomial_degree_bound :=
  primrec_pow.comp (Primrec.const 2) (primrec_pow.comp (Primrec.const 2) Primrec.succ)

private theorem primrec_prime_measure : Primrec measure_partition_size :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (primrec_pow.comp (primrec_polynomial_degree_bound_3.comp primrec_three_mul_add_two) (Primrec.const 3))

private theorem computable_prime_bound_combine {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (combined_prime_bound C₁ C₂) := by
  have hs := primrec_three_mul_add_two.to_comp
  have hω : Computable fun n => two_parameter_polynomial_degree_bound (3 * n + 2) ^ 2 :=
    (primrec_pow.comp (primrec_polynomial_degree_bound_3.comp primrec_three_mul_add_two)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => iterated_prime_bound C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_prime_measure.comp primrec_three_mul_add_two)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * prime_threshold))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    primrec_prime_measure.to_comp) h₁

theorem primitive_recursive_prime_bound : prime_finset_sum_condition := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact computable_prime_bound_combine hS hN

end Corollaries_1.ConductorCount_1
