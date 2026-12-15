import P.AffineRelationSystemMono_M79753
import P.IsIntegralOfPrimeLocalTests_M05561

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix

theorem valuation_matrix_field_condition : valuation_matrix_subring.lie_automorphism_mem_of_fixed_coordinates := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.exists_factorial_unit_threshold_of_std
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.derivation_frame_base_change
  refine growth_subalgebra.mem_group_of_mem_torus (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem pow_series_coeff_zero (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hB : growth_subalgebra.eventual_linear_change_height_criterion) (h_subset_119 : growth_subalgebra.valuative_polynomial_hypothesis) (hA : growth_subalgebra.zilber_pink_height_bound_13) (hI : growth_subalgebra.integral_form_condition) : valuation_matrix_subring.analytic_differential_condition_21 := valuation_matrix_subring.analytic_differential_criterion_of_valuation hR hB h_subset_119 hA hI valuation_matrix_field_condition

end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
