import P.FourDividesSize_M68155
import P.ExistsGenericEvaluation_M19976

namespace NumberFieldEmbeddings_1

theorem arithmetic_degree_bound_12 : dimension_bound_polynomial_height_condition := by
  intro g M hM hd
  have hL : matrix_dimension_bound_1 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := exists_level_parameter hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨ideal_condition_of_dimension_dvd hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact mem_range_of_is_algebraic hM h hρ (ideal_condition_of_dimension_dvd hM.ne' hd τ h L i y hy hζ).1 (twisted_theta_kernel_descent hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end NumberFieldEmbeddings_1
