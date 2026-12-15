module

public import P.CombinedIterationBound_M18188

@[expose] public section

namespace Corollaries_1

variable {α : Type} [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_pointwise_max {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_mul_add (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  computable_nat_add_3 (com_126 (Computable.const a) Computable.id) (Computable.const b)

private theorem computable_succ : Computable fun n : ℕ => n + 1 :=
  computable_nat_add_3 Computable.id (Computable.const 1)

private theorem computable_comp_affine {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (computable_mul_add a b)

private theorem computable_iteration_bound : Computable iteration_bound :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_polynomial_part_pow (com_126 (Computable.const 2) computable_succ)
      (computable_polynomial_part_pow (Computable.const 2) computable_succ)

private theorem computable_measure_transform {C : ℕ → ℕ} (hC : Computable C) :
    Computable (elliptic_growth_bound C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    computable_polynomial_part_pow (computable_comp_affine hC 2 1) (Computable.const 2)

private theorem computable_combined_measure_bound_1 {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (curve_count_bound S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    com_126 (com_126 (Computable.const 64) (computable_comp_affine hS 4 3))
      (computable_comp_affine hC 4 3)

private theorem computable_curve_measure_bound : Computable iterated_elliptic_curve_count_bound :=
  computable_combined_measure_bound_1 (computable_measure_transform computable_iteration_bound)
    computable_iteration_bound

private theorem computable_parametric_measure_bound (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (scaled_quadratic_mul_odd_eval c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    com_126 (com_126 (Computable.const _)
      (computable_polynomial_part_pow computable_succ (Computable.const 2)))
      (computable_comp_affine hP 2 1)

private theorem computable_measure_constant : Computable arithmetic_growth_function :=
  computable_parametric_measure_bound measure_scale_5 computable_curve_measure_bound

private theorem computable_szpiro_bound {K : ℕ → ℕ} (hK : Computable K) :
    Computable (szpiro_bound_of_unary_function K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    com_126 (Computable.const _)
      (computable_polynomial_part_pow (computable_pointwise_max (computable_comp_affine hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem computable_real_estimate (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (combined_iteration_bound c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    com_126 (com_126 (com_126 (Computable.const _)
      (com_126 (Computable.const 72)
        (computable_polynomial_part_pow computable_succ (Computable.const 2))))
      (computable_comp_affine hP 3 2)) (computable_nat_add_3 hS (Computable.const 1))

theorem computable_nat_bound : computable_real_bound_1 :=
  ⟨computable_iteration_bound, computable_curve_measure_bound, computable_measure_constant,
    fun _ hK => computable_real_estimate measure_scale_5 computable_curve_measure_bound
      (computable_szpiro_bound hK)⟩

end Corollaries_1
