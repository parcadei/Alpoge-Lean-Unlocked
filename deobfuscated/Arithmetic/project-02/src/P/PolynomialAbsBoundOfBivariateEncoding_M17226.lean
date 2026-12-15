import P.DegreeOfVarSubConstLeOne_M34654
import P.ValueDirectSumGeLogCard_M68668
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial IntermediateFieldIndependence_2 PolynomialSubfield

theorem polynomial_abs_bound_of_bivariate_encoding : polynomial_abs_bound_of_valuation_chain := by
  intro hC h_loc_13041 hP K _ _ _ u v D hu wed_100
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => constant_eq_zero_of_relation hC P h1 h2 D y hy,
    fun H => exists_place_of_relations hC h_loc_13041 hP u v D hu wed_100 H⟩, ?_⟩
  intro Φ ψ hx
  have h_loc_14607 : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D y) = 0 →
      aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := value_direct_sum_ge_log_card Φ.D ![u, v] (cont_diff_and_polynomial_of_linear_generators D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h_loc_14607, mul_one] at this
    rw [pderiv_first_coeff, pderiv_second_coordinate_expansion]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at h_loc_14607; exact zero_ne_one h_loc_14607
    obtain ⟨G, hG, exists_det_difference_representation, exists_normalized_moment_derivative, has_matrix_derivative_at_ratio⟩ := exists_irreducible_relation hC h_loc_13041 hP u v (Or.inl hu')
    let frame_residual := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : cont_diff_and_polynomial_of_linear_generators D frame_residual = G := hP.exists_theta_mem_mul_with_smul_identity G D (fun j => by
      fin_cases j
      · exact has_matrix_derivative_at_ratio.trans wed_100.le
      · exact exists_normalized_moment_derivative.trans hu.le)
    have h0 : aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D frame_residual) = 0 := by rw [he]; exact (exists_det_difference_representation G).2 dvd_rfl
    have h1 := H frame_residual h0
    have h2 := fwd frame_residual h0
    rw [pderiv_second_coordinate_expansion, he] at h1 h2
    have eva_108 := aeval_pderiv_second_ne_zero u v (transcendental_of_not_complex hu') hG exists_det_difference_representation
    apply mul_left_cancel₀ eva_108
    linear_combination h1 - h2

end w_arith.EffectiveForm_1
