module
public import P.PrimeEstimateOfTableBound_M18976
public import P.PrimrecPow_M37319

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace computable_recursive_and_iterated_bounds

variable {α : Type*} [Primcodable α]

theorem com_126 : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem computable_nat_add_3 : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem computable_polynomial_part_pow : Computable₂ fun a n : ℕ => a ^ n := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.primrec_pow.to_comp

theorem computable_factorial_1 : Computable Nat.factorial := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.primrec_factorial_1.to_comp

theorem computable_degree_height_bound_1 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => recursive_parameter_bound_2 T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (computable_nat_add_3.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    computable_polynomial_part_pow.comp (Computable.const 3)
      (com_126.comp (com_126.comp hd hT') (computable_nat_add_3.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem computable_binary_transform {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (iterated_bound T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      recursive_parameter_bound_2 T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    computable_nat_add_3.comp
      (computable_degree_height_bound_1 hT hk
        (computable_factorial_1.comp (computable_nat_add_3.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end computable_recursive_and_iterated_bounds

open computable_recursive_and_iterated_bounds in
theorem effective_prime_polynomial_condition : computable_recursive_and_iterated_bounds := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have exists_mvpolynomial_of_bivariate := computable_degree_height_bound_1 hT hd hH hj
  have hshift := computable_binary_transform hT
  refine ⟨exists_mvpolynomial_of_bivariate, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        iterated_bound T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      com_126.comp
        (computable_polynomial_part_pow.comp
          (hshift.comp hk
            (computable_nat_add_3.comp (com_126.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (computable_polynomial_part_pow.comp (computable_nat_add_3.comp hk (Computable.const 1))
          (com_126.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * recursive_parameter_bound_2 T x.1 x.2.1 x.2.2 :=
      com_126.comp
        (com_126.comp (computable_nat_add_3.comp hd (Computable.const 1)) hH) exists_mvpolynomial_of_bivariate
    exact h.of_eq fun _ => rfl

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
