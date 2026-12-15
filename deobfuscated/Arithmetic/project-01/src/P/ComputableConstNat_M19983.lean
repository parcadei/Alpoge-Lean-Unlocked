module
public import P.VanishingOfOppositeLinearForms_M23309

@[expose] public section

noncomputable section
namespace w_arith
open translated_modular_norm

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem add_residue_representatives (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeff_mul_sub_extremes_mem (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem cartier_operator_pow_sub_pow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const_nat (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem computable_height_degree_bound {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => height_degree_bound_3 (d a) (t a) :=
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 22) (add_residue_representatives ht (computable_const_nat 2))) (cartier_operator_pow_sub_pow (computable_const_nat 2) (add_residue_representatives hd (computable_const_nat 2)))
theorem computable_finite_place_weight (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => height_one_prime_weight s (d a) (t a) :=
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat (40 * (s + 1))) (add_residue_representatives ht (computable_const_nat 2))) (cartier_operator_pow_sub_pow (computable_const_nat 2) (add_residue_representatives hd (computable_const_nat 2)))
theorem computable_pow_mul_unit (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => pow_mul_unit_identity (d a) (r a) s (l a) (m a) (κ a) :=
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) hd) (cartier_operator_pow_sub_pow hr (computable_const_nat 4)))
    (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (cartier_operator_pow_sub_pow (add_residue_representatives hm (computable_const_nat 1)) (computable_const_nat 2))) (add_residue_representatives (add_residue_representatives hl (computable_const_nat s)) (computable_const_nat 1)))
      (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (coeff_mul_sub_extremes_mem (computable_const_nat 8) hd) (add_residue_representatives hd (computable_const_nat 1))) (add_residue_representatives hκ (computable_const_nat 1))))
theorem computable_theta_inverse_matrix {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (blo_104 : Computable J) (hQ : Computable Q) : Computable fun a => theta_conjugation_inverse_matrix cF (d a) (t a) (J a) (Q a) :=
  add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_height_degree_bound hd ht) (hc.comp hd (computable_height_degree_bound hd ht))) blo_104) hQ) (computable_const_nat 1)
end Calculus

theorem computable_bounds_of_block_and_field {constantSizeC_1 blockSize_1 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (tot_100 : Computable constantSizeC_1) (h_mem_1919 : Computable blockSize_1)
    (cc : Computable₂ cF) (hM : number_field_polynomial_condition_10) (hE : finite_arithmetic_family_condition_1) (hC : constant_size_condition constantSizeC_1) (hO : block_size_condition blockSize_1)
    (hF : is_field_bound cF) (hA : number_field_polynomial_condition_17) (hG : PoleBoundData) : AbcStatement_1.rational_abc_inequality_4 := by
  obtain ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, hB⟩ := hM
  obtain ⟨s, matrix_coordinate_polynomial_of_nondegenerate, kf, cm, arithmetic_analytic_parametrization_base_change, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t))
  have cl := computable_finite_place_weight s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computable_pow_mul_unit s Computable.fst (computable_height_degree_bound Computable.fst Computable.snd) cl (cm.comp cl) (arithmetic_analytic_parametrization_base_change.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize_1 (k a.1 a.2) := h_mem_1919.comp hk
  have h2 : Computable fun a : ℕ × ℕ => constantSizeC_1 (blockSize_1 (k a.1 a.2)) := tot_100.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (constantSizeC_1 (blockSize_1 (k a.1 a.2))) := coordinate_transform.comp h2
  refine ⟨fun d t => theta_conjugation_inverse_matrix cF d t ((B (constantSizeC_1 (blockSize_1 (k d t))) + B (constantSizeC_1 (blockSize_1 (k d t))) + 1) * constantSizeC_1 (blockSize_1 (k d t)))
    (((B (constantSizeC_1 (blockSize_1 (k d t))) + 1) * constantSizeC_1 (blockSize_1 (k d t)) + 1) * blockSize_1 (k d t)),
    computable_theta_inverse_matrix cc Computable.fst Computable.snd (coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives h3 h3) (computable_const_nat 1)) h2)
      (coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives h3 (computable_const_nat 1)) h2) (computable_const_nat 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact vanishing_of_opposite_linear_forms _ _
  obtain ⟨𝒯, hT, h⟩ := exists_list_of_polynomial_bound hC hO hF hA hG hd (hs (height_one_prime_weight s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (mul_pair_indexed_matrix_apply (hT T hT').2) (mul_pair_indexed_matrix_apply (hT T hT').2)

end w_arith
