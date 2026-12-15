import P.HomCongruenceOfTraceNondegenerate_M05927
import P.ExistsLipschitzRemainder_M16272
import P.EffectiveFormBoundMono_M83746

noncomputable section
namespace w_arith.NumberFieldNorms
open NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ArithmeticValuations w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace valued_extension_transfer

theorem valuation_descent_of_reduction (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : MonotoneChainCompleteness.number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6) (h_loc_6143 : adapted_derivation_basis)
    (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115) (h_arg_8610 : MonotoneChainCompleteness.local_valuation_condition_1)
    (h_arg_7048 : local_number_field_condition) (h_loc_8050 : satisfies_product_formula) (h_arg_195 : ArithmeticValuations.local_valuation_condition_1) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (h_loc_9701 : vojta_conjecture G₀)
    (hE : effective_vojta_conjecture (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    effective_vojta_height_bound := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := weighted_ideal_sheaf_reduction.exists_lipschitz_remainder hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 h_loc_9701
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, int_109, h_le_452⟩ := hg {B}
  refine ⟨B, Z, int_109, fun h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808 => ?_⟩
  obtain ⟨C, hC⟩ := h_le_452 h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have h_lt_325 := div_nonneg (log_abs_number_field_discr_nonneg_1 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have mem_of_coeff_mem := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu h_lt_325))
  rw [he, add_mul]
  linarith

end valued_extension_transfer

theorem valued_extension_transfer_holds : valued_extension_transfer :=
  fun hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 _ h_loc_9701 h =>
    valued_extension_transfer.valuation_descent_of_reduction hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 (E := algebraic_iteration_bound) h_loc_9701 h

end w_arith.NumberFieldNorms
