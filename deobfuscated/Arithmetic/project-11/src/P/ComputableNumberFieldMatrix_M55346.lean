import P.CombinedIndependenceBoundOfFueterPolya_M32913
import P.Kappa29_M37149
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
variable {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 : ℕ → ℕ}

def primitive_recursion_condition : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30_1 (kappa29_1 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem computable_number_field_matrix : Computable matrix_dimension_bound_2 :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (computable_const_nat 4) Computable.id) Computable.id) (add_residue_representatives Computable.id (computable_const_nat 1))

theorem computable_recursive_combination
    (h_arg_918 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_6314 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h_loc_2858 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2838 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_7516 : Computable h_arg_10363)
    (hH : fueter_polya_bound_spec complex_transform_condition) (hG : arithmetic_matrix_condition_5) (hE : combined_independence_bound_criterion)
    (h1 : exists_adelic_basis_of_local_frames) (h3 : uniform_absolute_bound_condition C₃) (he : uniform_height_estimate_1 h_arg_1109) (hcb :
        absolute_value_condition_8) (hdm : archimedean_bound_hypothesis)
    (hdu : absolute_value_bound_condition_7) (hw : absolute_value_extension_condition_3) (h7 : uniform_ternary_bound_spec C₇) (h_loc_1577 :
        number_field_submodule_condition) (hn : local_absolute_value_condition_1)
    (hs : uniform_height_bound_1 Cₛ) (hp : admissible_height_bound h_arg_10363) : uniform_independence_condition_1 :=
  ⟨fun p => combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 p.1 p.2.1 p.2.2.1 p.2.2.2, matrix_dimension_bound_2,
    computable_of_computable_components h_arg_918 c₃ h_arg_6314 h_loc_2858 h_arg_2838 h_arg_7516 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computable_number_field_matrix, combined_independence_bound_of_fueter_polya hH hG hE h1 h3 he hcb hdm hdu hw h7 h_loc_1577 hn hs hp⟩

theorem computable_triple_bound
    (h_arg_918 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_6314 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h_loc_2858 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2838 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_7516 : Computable h_arg_10363)
    (hH : fueter_polya_bound_spec complex_transform_condition) (hG : arithmetic_matrix_condition_5) (hE : combined_independence_bound_criterion)
    (h1 : exists_adelic_basis_of_local_frames) (h3 : uniform_absolute_bound_condition C₃) (he : uniform_height_estimate_1 h_arg_1109) (hcb :
        absolute_value_condition_8) (hdm : archimedean_bound_hypothesis)
    (hdu : absolute_value_bound_condition_7) (hw : absolute_value_extension_condition_3) (h7 : uniform_ternary_bound_spec C₇) (h_loc_1577 :
        number_field_submodule_condition) (hn : local_absolute_value_condition_1)
    (hs : uniform_height_bound_1 Cₛ) (hp : admissible_height_bound h_arg_10363) (hF :
        integral_field_condition_1) : uniform_linear_form_condition :=
  ⟨fun p => max (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 p.1 p.2.1 p.2.2.1 p.2.2.2) (matrix_dimension_bound_2 p.1),
    Primrec.nat_max.to_comp.comp
      (computable_of_computable_components h_arg_918 c₃ h_arg_6314 h_loc_2858 h_arg_2838 h_arg_7516 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_number_field_matrix.comp Computable.fst),
    height_bound_of_matrix_estimates hH hG hE h1 h3 he hcb hdm hdu hw h7 h_loc_1577 hn hs hp hF⟩

theorem computable_iterated_triple_bound
    (h_arg_918 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_6314 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h_loc_2858 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (h_arg_7516 : Computable h_arg_10363)
    (hH : fueter_polya_bound_spec complex_transform_condition) (hG : arithmetic_matrix_condition_5) (hE : linear_independence_bound_criterion)
    (h1 : exists_adelic_basis_of_local_frames) (h3 : uniform_absolute_bound_condition C₃) (he : uniform_height_estimate_1 h_arg_1109) (hcb :
        absolute_value_condition_8) (hdm : archimedean_bound_hypothesis)
    (hdu : absolute_value_bound_condition_7) (hw : absolute_value_extension_condition_3) (h7 : uniform_ternary_bound_spec C₇) (hp :
        admissible_height_bound h_arg_10363)
    (hsub : not_integer_exponent_of_sum_zero_and_tail_mem) : exists_computable_independence_bound_1 :=
  ⟨fun p => kappa39_1 complex_transform_condition C₃ h_arg_1109 C₇ h_arg_10363 p.1 p.2.1 p.2.2,
    computable_of_computable_components (Cₛ := fun _ _ _ => 0) h_arg_918 c₃ h_arg_6314 h_loc_2858 (Computable.const 0) h_arg_7516 Computable.fst
      (add_residue_representatives Computable.fst (computable_const_nat 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    fueter_polya_bound_of_estimates hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end ExplicitBounds_1.EffectiveSubspace_1
