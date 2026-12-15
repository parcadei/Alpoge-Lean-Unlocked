module
public import P.PolynomialSolutionSizeLeIterate_M89147
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223

@[expose] public section

noncomputable section

open NumberField Polynomial
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem recursive_composition_size_le {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size E ≤ b) :
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (recursive_polynomial_comp r (indexed_polynomial_transform r (outer_coeff n E))) ≤ jump_1^[2] G b ∧
      ∀ a, (field_weight_filtration F J).size (recursive_matrix_polynomial_data r (indexed_polynomial_transform r (outer_coeff n E)) a) ≤ jump_1^[2] G b := by
  have hd : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (outer_coeff n E) ≤ G^[9] b :=
    (field_weight_filtration F J).outer_coeff_size_le hG (hG.hei_100 0 hn) hE
  have hm : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (indexed_polynomial_transform r (outer_coeff n E)) ≤ G^[9 + 8] b :=
    polynomial_transform_size_le hG (hG.hei_100 9 hr) hd
  have hH : Num_100 (jump_1^[1] G) := hG.prime_power_window_iterate_jump_1 1
  have hm' : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (indexed_polynomial_transform r (outer_coeff n E)) ≤ (jump_1^[1] G)^[1] b :=
    hG.le_jump_of_le_iterate (by norm_num) hm
  have hr' : r ≤ (jump_1^[1] G)^[1] b := hH.hei_100 1 hr
  obtain ⟨h₁, h₂⟩ := WeightedRingFiltration.polynomial_size_estimate_1 (field_weight_filtration F J) hG size_inv_nat_cast_le hr' hm'
  have height_linear_forms_le : ∀ {x : ℕ}, x ≤ jump_1 G ((jump_1^[1] G)^[1] b) → x ≤ jump_1^[2] G b := fun hx =>
    hG.le_jump_succ_of_le_iterate (k := 1) (n := 2) (by norm_num) (hG.le_iterate_jump_succ (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨height_linear_forms_le h₁, fun a => height_linear_forms_le (h₂ a)⟩

end w_arith.scalar_extension_condition_1
