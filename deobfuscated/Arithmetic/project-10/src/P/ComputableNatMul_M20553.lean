module
public import P.RationalFiberCardBound_M40494

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computable_nat_add_3 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pointwise_max {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrec_pow.to_comp.comp hf hg

private theorem computable_polynomial_degree_bound_4 : Computable two_parameter_polynomial_degree_bound :=
  computable_polynomial_part_pow (Computable.const 2)
    (computable_polynomial_part_pow (Computable.const 2) (computable_nat_add_3 Computable.id (Computable.const 1)))

private theorem computable_auxiliary_measure_bound {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (affine_index_majorant_product K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    computable_nat_add_3 (com_126 (Computable.const 80) Computable.id) (Computable.const 79)
  exact com_126 (com_126 (com_126 (com_126
    (Computable.const (36 * combined_arithmetic_bound)) (computable_polynomial_degree_bound_4.comp hs)) (hC.comp hs))
    (computable_pointwise_max (Computable.const 1) (hK.comp hs))) (Computable.const (prime_threshold_2 K))

private theorem computable_combined_measure_bound {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (combined_measure_bound K C) :=
  com_126 (computable_auxiliary_measure_bound hK hC)
    (computable_nat_add_3 (Computable.const (1 + combined_arithmetic_bound * prime_threshold_2 K))
      (com_126 (Computable.const 36) (computable_nat_add_3 Computable.id (Computable.const 1))))

private theorem computable_combined_growth_bound {C : ℕ → ℕ} (hC : Computable C) :
    Computable (combined_growth_bound_1 C) :=
  computable_nat_add_3 (computable_nat_add_3 (com_126 (Computable.const 104)
    (computable_polynomial_part_pow (computable_polynomial_degree_bound_4.comp (computable_nat_add_3
      (com_126 (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem measure_bound_computability : finite_computation_bound := by
  intro K C hK hC
  have hS := computable_combined_measure_bound hK hC
  have hN := computable_combined_growth_bound hS
  exact ⟨hS, hN, com_126 (Computable.const 5) (computable_nat_add_3 hS hN),
    computable_nat_add_3 (Computable.const 1044) hS⟩

end Corollaries_1.PrimeWeights_3
