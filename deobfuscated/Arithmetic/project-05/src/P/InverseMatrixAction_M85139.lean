module
public import P.BinaryFormChangeOfVariables_M07793

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open Matrix

namespace number_field_prime_ideal_condition_1

variable {F : Type} [Field F]

def selected_row_matrix (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![derivation_expansion_comparison a b * c 0, derivation_expansion_comparison b c * a 0; derivation_expansion_comparison a b * c 1, derivation_expansion_comparison b c * a 1]

theorem det_selected_row_matrix (a b c : Fin 2 → F) :
    (selected_row_matrix a b c).det = -(derivation_expansion_comparison a b * derivation_expansion_comparison b c * derivation_expansion_comparison a c) := by
  simp only [selected_row_matrix, Matrix.det_fin_two_of, derivation_expansion_comparison]
  ring

theorem selected_matrix_mul_first (a b c : Fin 2 → F) :
    selected_row_matrix a b c *ᵥ ![1, 0] = derivation_expansion_comparison a b • c := by
  ext i
  fin_cases i <;> simp [selected_row_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem selected_matrix_mul_second (a b c : Fin 2 → F) :
    selected_row_matrix a b c *ᵥ ![0, 1] = derivation_expansion_comparison b c • a := by
  ext i
  fin_cases i <;> simp [selected_row_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem selected_matrix_mul_ones (a b c : Fin 2 → F) :
    selected_row_matrix a b c *ᵥ ![1, 1] = derivation_expansion_comparison a c • b := by
  ext i
  fin_cases i <;> simp [selected_row_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, derivation_expansion_comparison] <;> ring

theorem inverse_matrix_action (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end number_field_prime_ideal_condition_1

open number_field_prime_ideal_condition_1 in
theorem number_field_prime_ideal_condition_holds : number_field_prime_ideal_condition_1 := by
  intro h_arg_4026 polynomial_product_bound_holds h_loc_23907 F _ δ f a b c ha hb hc hab hac hbc
  have dif_105 : (selected_row_matrix a b c).det ≠ 0 := by
    rw [det_selected_row_matrix]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (selected_row_matrix a b c) dif_105
  have h_loc_2047 : (P : Matrix (Fin 2) (Fin 2) F) = selected_row_matrix a b c := rfl
  obtain ⟨g, hg⟩ := h_arg_4026 F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → selected_row_matrix a b c *ᵥ v = s • x → f.projective_iterates_proportional x →
      g.projective_iterates_proportional v := by
    intro v x s hs wed_100 hx
    have h := (polynomial_product_bound_holds F δ f g P⁻¹ hg (s • x)).2 ((h_loc_23907 F δ f s x hs).2 hx)
    rwa [← wed_100, ← h_loc_2047, inverse_matrix_action] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (selected_matrix_mul_second a b c) ha,
    key _ b _ hac (selected_matrix_mul_ones a b c) hb, key _ c _ hab (selected_matrix_mul_first a b c) hc⟩

end w_arith.uniform_boundedness_of_preperiodic_points
