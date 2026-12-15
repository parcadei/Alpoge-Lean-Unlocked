import P.HasPointCoordinates_M99558

noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition

theorem number_field_polynomial_of_prime_conditions (h : ∀ T : FiniteVariableData, T.AdmissibleHeightParameters → modular_variable_condition T) : exists_polynomial_trace_realization_2 := by
  intro T hT
  by_contra eva_108
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ derivation_finset_prod M ≤ T.k * J ∧ ¬ has_point_coordinates T J y M := by
    intro i
    have hi : ¬ T.PolynomialTraceRealization i i := fun hh => eva_108 ⟨i, i, hh⟩
    simp only [FiniteVariableData.PolynomialTraceRealization, not_forall, exists_prop] at hi
    obtain ⟨J, blo_104, y, hy, M, hM, mul_map_div_of_fixed, hc⟩ := hi
    exact ⟨J, y, M, blo_104, hy, hM, mul_map_div_of_fixed, hc⟩
  choose J y M blo_104 using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(blo_104 i).1, (blo_104 i).2.1, (blo_104 i).2.2.1, (blo_104 i).2.2.2.1⟩
  exact (blo_104 i).2.2.2.2 hi

theorem number_field_polynomial_of_prime_power_measures (hD : determinant_product_condition_3 Pri_101.canonical_determinant_equations) (hL : determinant_product_condition_1 Pri_101.canonical_determinant_equations) (hA : determinant_product_lift_condition Pri_101.canonical_determinant_equations)
    (hR : determinant_system_condition Pri_101.canonical_determinant_equations) (hB : determinant_product_residue_condition_1 Pri_101.canonical_determinant_equations) : exists_polynomial_trace_realization_2 :=
  number_field_polynomial_of_prime_conditions (hB hL (hA hD) hR)

theorem prime_power_residue_estimate (hP : ∀ R : UltrafilterScale, 0 < R.n → Nonempty (Pri_101.EventualResidueModel Pri_101.canonical_determinant_equations R))
    (hD : determinant_product_condition_3 Pri_101.canonical_determinant_equations) (hW : determinant_product_condition Pri_101.canonical_determinant_equations) (hA : determinant_product_lift_condition Pri_101.canonical_determinant_equations)
    (hR : determinant_system_condition Pri_101.canonical_determinant_equations) (hB : determinant_product_residue_condition_1 Pri_101.canonical_determinant_equations) : exists_polynomial_trace_realization_2 :=
  number_field_polynomial_of_prime_power_measures hD (hW hP) hA hR hB

end w_arith.G
