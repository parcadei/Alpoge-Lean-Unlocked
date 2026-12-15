import P.ConstantSizeC_M35199
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem weight_filtration_finrank_le {b : Submodule K (height_parameter_space p dep K N)} {F : Pol_101 K dep} {z : WittCoordinateLift p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weight_filtration p dep K 1 θ, F * Q ∈ homogeneous_dehomogenization_bound p dep K N b) :
    (Module.finrank K (weight_filtration p dep K 1 θ) : ℝ) ≤
        subspace_distance_3 (exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K z (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  have := finrank_add_le_finrank_sup (a := exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K z (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ)) (b := b)
    (M := (weight_filtration p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [polynomial_submodule_eq_inf, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : trdeg_of_independent_coordinate_polynomials dep K z Q ∈ weighted_polynomial_space p dep K 1 θ := mem_weight_filtration_of_mul_1 hF h2
      have h4 := weight_filtration_preserved (fun _ => zero_le_one) z hQ
      have h5 : trdeg_of_independent_coordinate_polynomials dep K z Q = 0 := by
        by_contra abv_100
        obtain ⟨a, ha⟩ := support_nonempty.2 abv_100
        exact lt_asymm (mem_weight_submodule_iff.1 h3 a ha) (mem_weighted_submodule_iff_support.1 h4 a ha)
      have h7 := period_uniformization_add (-z) z Q
      rw [h5, map_zero, neg_add_cancel, period_action_zero] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [subspace_distance_3, le_sub_iff_add_le]
  exact_mod_cast this
end

end w_arith.ConstantTuple_1
