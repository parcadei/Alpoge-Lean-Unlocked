import P.SmallRangeSequence_M91970
import P.DifferentialGeneratingSystem_M53092
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

theorem valuation_extension_of_hypersurface_estimates : SmoothHypersurfaceEstimates → SmoothHypersurfaces_1.valuation_comparison_condition_8 → log_derivative_unit_det_criterion := by
  intro lm adjoin_bound_of_polynomial_relation k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, definable_bounded_exists, conditional_height_data, complex_cross_ratio⟩ := spanning_family_vanishing_criterion.first fg t
  obtain ⟨δ, hδ⟩ := (adjoin_bound_of_polynomial_relation k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm.scheme_criterion_1 k E ⟨M, x, x0, definable_bounded_exists, conditional_height_data⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (definable_bounded_exists 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.exists_chart_for_parameter_fiber b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s commuting_span_involution_bound using fun b => spanning_family_vanishing_criterion.integral_coordinate_specialization (A := Y.exists_chart_for_parameter_fiber b) (P := fun σ => DifferentialSpectrum.DifferentialGeneratingSystem p (Y.exists_chart_for_parameter_fiber b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := h b q u
    rw [← w]
    exact DifferentialSpectrum.exists_column_choice_for_det_product rfl (spanning_family_vanishing_criterion.map_coefficients_of_algebra_compatibility Y.integral_comparison_eq Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (definable_bounded_exists _) (definable_bounded_exists _))) (fun i => ⟨(map_zeta_ratio_inv_action i).1, (map_zeta_ratio_inv_action i).2.1⟩) determinant_product_equations_of_fintype unit_equation_ratio_height_le (four_tuple_coordinates 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.exists_chart_for_parameter_fiber (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (definable_bounded_exists _) (definable_bounded_exists _), fun a u => ?_, (d _).1⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := complex_cross_ratio a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.exists_chart_for_parameter_fiber (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := spanning_family_vanishing_criterion.valuation_polynomial_family_bound Y.x_ne O o
    obtain ⟨σ, u, v⟩ := commuting_span_involution_bound b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.exists_chart_for_parameter_fiber ν.1, a ∈ O) ∧ (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧
      O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, fun j i => ?_, ?_⟩
    · rw [(d ⟨b, σ, u⟩).2]
      split_ifs
      exacts [c _ σ.2, zero_mem _]
    · have dg : (Matrix.of fun j i => D ⟨b, σ, u⟩ j (z ⟨b, σ, u⟩ i) / z ⟨b, σ, u⟩ i) = Matrix.diagonal fun _ => (σ : E) := Matrix.ext fun j i => (d ⟨b, σ, u⟩).2 j i
      rw [dg, Matrix.det_diagonal, map_prod]
      exact Finset.prod_eq_one fun _ _ => v

end ProjectiveVarieties_1
