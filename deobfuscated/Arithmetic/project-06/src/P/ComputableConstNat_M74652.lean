import P.DerivedDegreeBound_M63155

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem add_residue_representatives (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem combine_coordinate_families (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem coeff_mul_sub_extremes_mem (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem cartier_operator_pow_sub_pow (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem computable_const_nat (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_triple_fst : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem cross_ratio_height : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem computable_pow_pair {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_add_add_two : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  add_residue_representatives (add_residue_representatives computable_triple_fst cross_ratio_height) (computable_const_nat 2)

private theorem computable_polynomial_degree_bound_5 : Computable fun p : ℕ × ℕ => polynomial_degree_bound_1 p.1 p.2 := by
  unfold polynomial_degree_bound_1 degree_sum_le_cubic_bound w_arith.D.cross_ratios_in_subfield
  exact add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) computable_triple_fst) (cartier_operator_pow_sub_pow cross_ratio_height 2)) (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 2)))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) computable_triple_fst) (combine_coordinate_families cross_ratio_height (computable_const_nat 1)))) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow computable_triple_fst 2)) (cartier_operator_pow_sub_pow cross_ratio_height 4))) (computable_const_nat 5)

private theorem computable_auxiliary_degree_bound :
    Computable fun p : ℕ × ℕ => auxiliary_degree_bound_2 p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := coeff_mul_sub_extremes_mem cross_ratio_height (add_residue_representatives cross_ratio_height (computable_const_nat 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives cross_ratio_height (computable_const_nat 1)) (add_residue_representatives cross_ratio_height (computable_const_nat 2))) (cartier_operator_pow_sub_pow (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1)) 2)
  unfold auxiliary_degree_bound_2
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (primrec_factorial_1.to_comp.comp cross_ratio_height) (computable_pow_pair hbase hN1)) hN1

private theorem computable_derived_degree_bound : Computable fun p : ℕ × ℕ => derived_degree_bound p.1 p.2 := by
  unfold derived_degree_bound
  exact coeff_mul_sub_extremes_mem (add_residue_representatives computable_auxiliary_degree_bound (computable_const_nat 1)) (coeff_mul_sub_extremes_mem (computable_const_nat 64) (cartier_operator_pow_sub_pow computable_add_add_two 8))

private theorem computable_recursive_degree_bound_2 : Computable fun p : ℕ × ℕ => ternary_function_degree_bound p.1 p.2 := by
  unfold ternary_function_degree_bound
  exact coeff_mul_sub_extremes_mem (computable_const_nat 64) (cartier_operator_pow_sub_pow computable_add_add_two 8)

private theorem computable_auxiliary_bound_1 : Computable fun p : ℕ × ℕ => arithmetic_parameter_cutoff p.1 p.2 := by
  unfold arithmetic_parameter_cutoff
  exact cartier_operator_pow_sub_pow computable_add_add_two 24

private theorem computable_iteration_bound_2 : Computable fun p : ℕ × ℕ => iteration_bound p.1 p.2 := by
  unfold iteration_bound
  exact cartier_operator_pow_sub_pow computable_add_add_two 24

private theorem computable_combined_degree_bound : Computable fun p : ℕ × ℕ => combined_degree_bound_3 p.1 p.2 := by
  unfold combined_degree_bound_3
  exact add_residue_representatives computable_auxiliary_bound_1 computable_iteration_bound_2

private theorem computable_base_bound_1 : Computable fun p : ℕ × ℕ => natural_parameter_bound_2 p.1 p.2 := by
  unfold natural_parameter_bound_2
  exact cartier_operator_pow_sub_pow computable_add_add_two 16

private theorem computable_of_component_bounds {cm cartier_operator_of_perfect_field cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => cartier_operator_of_perfect_field p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp B p.1 p.2 := by
  have hk := computable_polynomial_degree_bound_5
  unfold stable_lift_of_fibre_and_high
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) hk) (add_residue_representatives hm (computable_const_nat 1))) (add_residue_representatives hq (computable_const_nat 1)))
    (add_residue_representatives (add_residue_representatives hd hp) (computable_const_nat 1))) (add_residue_representatives (hB.comp hk) (computable_const_nat 1))

theorem computable_combined_growth_bound {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => combined_growth_bound_1 B p.1 p.2 := by
  unfold combined_growth_bound_1
  exact computable_of_component_bounds computable_derived_degree_bound computable_recursive_degree_bound_2 computable_combined_degree_bound
    computable_base_bound_1 hB

theorem computable_scaled_growth_bound {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * combined_growth_bound_1 B p.1 p.2 * (combined_growth_bound_1 B p.1 p.2).factorial := by
  have hc := computable_combined_growth_bound hB
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 9) hc) (primrec_factorial_1.to_comp.comp hc)

private theorem computable_sum_range_3 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (add_residue_representatives Computable.id (computable_const_nat 1)) (computable_const_nat 0)
      (add_residue_representatives (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_diagonal_combined_growth {B : ℕ → ℕ} (hB : Computable B) :
    Computable (diagonal_growth_bound_3 (combined_growth_bound_1 B)) := by
  have hc := computable_combined_growth_bound hB
  have hg : Computable₂ fun δ N : ℕ => combined_growth_bound_1 B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (coeff_mul_sub_extremes_mem (computable_const_nat 28) (cartier_operator_pow_sub_pow Computable.fst 9)) Computable.snd)).to₂
  unfold diagonal_growth_bound_3
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 4) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) 216)) (add_residue_representatives (computable_sum_range_3 hg) (computable_const_nat 1))

end w_arith.AllDegreesForm_1
