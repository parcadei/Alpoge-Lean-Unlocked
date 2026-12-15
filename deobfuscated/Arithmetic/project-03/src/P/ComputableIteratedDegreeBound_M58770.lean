module
public import P.DegreeGrowthLeEliminationBound_M41319
public import P.ComputableSub_M64500

@[expose] public section

noncomputable section
namespace w_arith.Roth_1

theorem computable_elimination_degree {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => level_elimination_degree_bound (n a) (d a) (t a) := by
  have hr : Computable fun a => level_degree_growth_bound (n a) (d a) (t a) :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hn) (add_residue_representatives hd (computable_const_nat 1))) (add_residue_representatives ht (computable_const_nat 1))
  have hν : Computable fun a => degree_growth_bound_6 (d a) (t a) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 3) hd) (computable_const_nat 4)) (add_residue_representatives ht (computable_const_nat 1))
  have rea_104 : Computable fun a => level_degree_growth_bound (n a) (d a) (t a) ^ 2 := cartier_operator_pow_sub_pow hr (computable_const_nat 2)
  exact add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives rea_104 (computable_const_nat 1))
      (add_residue_representatives (add_residue_representatives (computable_elimination_degree_bound hn hd ht)
        (cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives hd (coeff_mul_sub_extremes_mem (computable_const_nat 2) hν)) (computable_const_nat 2)) (computable_const_nat 8))) (computable_const_nat 1)))
    (coeff_mul_sub_extremes_mem (computable_const_nat 2) rea_104)) (computable_const_nat 7)

theorem computable_iterated_degree_bound_1 {α : Type} [Primcodable α] {B : ℕ → ℕ} (coordinate_transform : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => iterated_degree_bound_of_growth_function B (n a) (d a) (t a) := by
  have hk := computable_elimination_degree hn hd ht
  have hB : Computable fun a => B (level_elimination_degree_bound (n a) (d a) (t a)) := coordinate_transform.comp hk
  have hL : Computable fun a =>
      auxiliary_degree_bound (B (level_elimination_degree_bound (n a) (d a) (t a))) (B (level_elimination_degree_bound (n a) (d a) (t a)))
        (level_elimination_degree_bound (n a) (d a) (t a)) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives hB hB) (computable_const_nat 1)) (cartier_operator_pow_sub_pow (add_residue_representatives hk (computable_const_nat 1)) (computable_const_nat 2))
  exact coeff_mul_sub_extremes_mem (add_residue_representatives hL (computable_const_nat 1)) (cartier_operator_pow_sub_pow (add_residue_representatives hd (computable_const_nat 2)) (computable_const_nat 2))

theorem computability_criterion_6 : iterated_degree_and_uniform_bounds_computable := by
  intro B coordinate_transform
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_iterated_degree_bound_1 coordinate_transform h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have has_deriv_at_linear_mul_difference : Computable fun a : ℕ × ℕ => a.1 + 2 := add_residue_representatives hd (computable_const_nat 2)
  have hN : Computable fun a : ℕ × ℕ => degree_growth_bound_3 (a.1 + 2) a.2 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 12) (add_residue_representatives (primrec_log_two.to_comp.comp has_deriv_at_linear_mul_difference) (computable_const_nat 1)))
      (cartier_operator_pow_sub_pow (add_residue_representatives ht (computable_const_nat 1)) (computable_const_nat 2))) (computable_const_nat 2)
  have hT : Computable fun a : ℕ × ℕ => unary_polynomial_degree_bound a.2 := add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 12) ht) (computable_const_nat 11)
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives hd (computable_const_nat 6)) (add_residue_representatives (computable_iterated_degree_bound_1 coordinate_transform hN has_deriv_at_linear_mul_difference hT)
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (add_residue_representatives hd (computable_const_nat 4))) (add_residue_representatives ht (computable_const_nat 1)))))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 6) (add_residue_representatives ht (computable_const_nat 1))) hN)

end w_arith.Roth_1
