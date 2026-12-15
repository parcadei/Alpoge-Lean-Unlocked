import P.IntegralValuationPresentation_M93984
import P.ExistsEtaleAlgebraOfPolynomials_M51114
import P.ExistsBoundedLocalIdealExpansion_M47885
set_option autoImplicit false

namespace ProjectiveVarieties_1.B
open MvPolynomial Module

theorem number_field_polynomial_of_local_equations : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → is_local_equation_pair → prime_ideal_condition_1 → polynomial_height_control_under_specialization := by
  intro o admissible_polynomial_family_estimate hy exists_subst_hom_preserving_constant N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw exists_uniform_factorial_threshold tr transfer_definable_iff_from_distinguished_model
  obtain ⟨t, χ, t1, t2, matrix_submodule_bound_combined⟩ := hy n p _ R' _ tr transfer_definable_iff_from_distinguished_model
  obtain ⟨T, rational_box_approximation_of_coordinates, hT⟩ := exists_subst_hom_preserving_constant N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) exists_uniform_factorial_threshold t1 matrix_submodule_bound_combined
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := rational_box_approximation_of_coordinates.to_subtype
  obtain ⟨v, wed_100⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.eventually_transfer_to_alg_closed_fields K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.sizeRoot_1 p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, affine_combination_mem_target, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := elliptic_derivative_bound.polynomial_specialization_compatibility_1 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => affine_combination_mem_target (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, euler_derivation_extension⟩, up⟩ := (admissible_polynomial_family_estimate N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have lift_compatibility_of_intertwining := (up R₂ j g2 euler_derivation_extension).1
  have integral_polynomial_hypothesis_of_aux_conditions : eval_eq_zero_of_aeval_eq_zero_of_indep ψ (eval_eq_zero_of_aeval_eq_zero_of_indep μ G) = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap F L) (exi_113 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have eval_zero_combination_eq_sq : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) spe_100)
  obtain ⟨t', evr_100, blm_100⟩ := hT A (eval_eq_zero_of_aeval_eq_zero_of_indep μ G) (map ν χ) L R₂ ψ _ (fun z m => affine_combination_mem_target (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) eval_zero_combination_eq_sq (integral_polynomial_hypothesis_of_aux_conditions.symm ▸ lift_compatibility_of_intertwining)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), lift_compatibility_of_intertwining, evr_100,
    ne_zero_iff.2 ⟨β, ?_⟩, blm_100, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← eval_zero_combination_eq_sq, coeff_map] at wed_100
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, affine_combination_mem_target (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext wed_100)).trans (map_one ψ)))
  rw [map_map, finite_prime_condition_of_max_valuation_diff, coeff_map]
  by_cases a : α ∈ χ.support
  · exact SmoothHypersurfaces_1.PolynomialLifting.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.logarithmic_height_condition_8 F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (SmoothHypersurfaces_1.PolynomialLifting.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact SmoothHypersurfaces_1.PolynomialLifting.up SmoothHypersurfaces_1.PolynomialLifting.exists_bounded_local_ideal_expansion (SmoothHypersurfaces_1.PolynomialLifting.tendsto_of_flat_valuation_transfer H1 (by omega))

end ProjectiveVarieties_1.B
