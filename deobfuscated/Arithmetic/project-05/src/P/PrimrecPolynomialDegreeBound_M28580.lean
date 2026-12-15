module
public import P.ComputablePair_M46888

@[expose] public section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

namespace computable_pair

theorem four_pow_eq_iterate (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem primrec_polynomial_degree_bound (q : ℕ) : Primrec (pow_four_half_size_sub_one q) := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Primrec fun l : ℕ => (l + add_four q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate parabolic_lie_automorphism_exp_of_nilpotent_ad (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [pow_four_half_size_sub_one, four_pow_eq_iterate]

theorem primrec_degree_size_bound (q : ℕ) :
    Primrec fun l => 2 * (8 * (pow_four_half_size_sub_one q l + 1) ^ 2 * (l + (polynomial_size_bound_8 q + 2))) := by
  have hsucc : Primrec fun l => pow_four_half_size_sub_one q l + 1 :=
    Primrec.nat_add.comp (primrec_polynomial_degree_bound q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (polynomial_size_bound_8 q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem primrec_polynomial_complexity (q : ℕ) : Primrec (polynomial_complexity_bound_9 q) := by
  have h_loc_371 : Primrec fun l => 2 * pow_four_half_size_sub_one q l :=
    Primrec.nat_mul.comp (.const 2) (primrec_polynomial_degree_bound q)
  have exists_square_parameter_configuration : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate h_loc_371 (primrec_degree_size_bound q) exists_square_parameter_configuration).of_eq fun l => rfl

end computable_pair

open computable_pair in
theorem pair_computable : computable_pair :=
  fun q => ⟨(primrec_polynomial_degree_bound q).to_comp, (primrec_polynomial_complexity q).to_comp⟩

end w_arith.ridout_form_condition.ValuationOperatorBounds
