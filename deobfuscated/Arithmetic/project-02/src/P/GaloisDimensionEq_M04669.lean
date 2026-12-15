import P.MemPlaceRingIff_M59725

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) {P : Place_1 k F} {z : F}

noncomputable def laurent_coefficient_linear_map_1 (co : local_expansion_and_residue_laws) (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := eval_two_relation_of_algebraic_coefficients X n z P i
  map_add' f g := by simp only [eval_two_relation_of_algebraic_coefficients, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem galois_dimension_eq (co : local_expansion_and_residue_laws) (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n i : ℤ) (q : F) : laurent_coefficient_linear_map_1 X co hz n i q = eval_two_relation_of_algebraic_coefficients X n z P i q := rfl

theorem local_order_iff_coeff_vanish (co : local_expansion_and_residue_laws) (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n i : ℤ) (q : F) :
    P.finrank_le_sum_local_contributions (i - n * X.K P) q ↔ ∀ l < i, eval_two_relation_of_algebraic_coefficients X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem divisor_space_mono (cl : Bou_101) (n : ℤ) {E E' : CartierDivisor k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  theta_translate_mono cl.algebraic_extension_condition_1 (add_le_add_right h _)

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
