import P.NatFunctionGrowthCondition_M40368
import P.PeriodGrowthBounds_M74800
import P.ExistsQuarticDuplicationMatrix_M21137

set_option autoImplicit false
namespace ArithmeticAlgebra.R
open finite_scale_index PolynomialMethods PolynomialMethods.NumberFieldPolynomials_5
theorem number_field_of_finite_algebra (operator_relations_of_anticommutation : ∀ (S : DerivationEmbeddingInvariance) D, H.graded_family_valuation_condition (S.C D)) (finite_family_condition_holds_5 : PolynomialMethods.H.bounded_dependent_valuation_witness) (inv_product_pos_and_le_inv_mul_pow : local_valuation_bound_of_finite_reduction) {F : ℕ → ℕ} (g : GradedFractionGenerators F) {S : DerivationEmbeddingInvariance}
    (h : ∀ D R, HeightGrowthBounds D R → PolynomialMethods.H.GeneratedFunctionAlgebra S D (F R)) : square_corner_number_field_condition (mem_succ_of_bounded_iteration F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have definable_vector_combination := i.derivation_eq_on_transcendence_basis.exi_138
  have u : F R ≤ A 20 (F R) := polynomial_sum_range_bound le_rfl
  obtain ⟨ζ, al, z, e, m, b, cont_diff_at_smul_fderiv_apply⟩ := finite_family_condition_holds_5 D _ _ definable_vector_combination i.r i.cl i.cont_diff_at_smul_fderiv_apply
  obtain ⟨c, l, w⟩ := image_kernel_factorizations (i := 380) (inv_product_pos_and_le_inv_mul_pow S D ζ _ m ⟨i.derivation_eq_on_transcendence_basis.up u, z, ⟨exi_138 definable_vector_combination, i.r.trans u, al, PolynomialMethods.H.exists_stable_lattice_span i.cl u⟩, analytic_at_of_local_condition i.scaled_det_eq_of_mem_span, analytic_at_of_local_condition i.pairing_bound_of_geometric_decay, e⟩
    (operator_relations_of_anticommutation S D) (b.trans u) (analytic_at_of_local_condition cont_diff_at_smul_fderiv_apply))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (auxiliary_value_le_iteration_bound g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.polynomial_valuation_bound_mono · this) (ArithmeticMatrix.R.C.differential_height_data_mono · (fun _ => id) (add_le_add le_rfl this))
end ArithmeticAlgebra.R
