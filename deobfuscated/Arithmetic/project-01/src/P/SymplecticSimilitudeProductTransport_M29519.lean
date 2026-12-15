import P.RationalBoxApproximation_M48317
import P.ContDiffAtSmulFderivApply_M31350
set_option autoImplicit false

open Matrix CanonicalHeights_1.P.OrderedFamilyIso in
theorem CanonicalHeights_1.P.symplectic_similitude_product_transport (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (dyadic_quadratic_valuation_bound : CanonicalHeights_1.uniform_valuative_condition) (cn : CanonicalHeights_1.polynomial_arithmetic_valuation_condition) (transfer_invariant_valuation_predicate : CanonicalHeights_1.graded_vanishing_filtration_bound_1) (auxiliary_polynomial_substitution_1 : CanonicalHeights_1.arithmetic_geometry_condition_3) (gradient_eq_fderiv_sum : CanonicalHeights_1.polarization_eq_of_height_agreement) (mul_le_small_rpow : CanonicalHeights_1.geometric_descent_condition) : CanonicalHeights_1.square_corner_polynomial_hypothesis := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F uniform_arithmetic_bounds cp derivation_coordinate_eq_sum deriv_eq_sub_base_value exists_invariant_of_bounded_degree de st exists_unimodular_congr_lower_bound_of_diag
  obtain ⟨L, G, eq, -⟩ := dyadic_quadratic_valuation_bound ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', h_loc_19482, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : ProjectiveThetaUniformization e Λ' u' H' h_loc_19482 fun a => s ∘ x a := ⟨F₀.base, F₀.aeval_mem_span_of_quotient_span, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := transfer_invariant_valuation_predicate g ι T e Λ u H ϑ x F L s g' Λ' u' H' h_loc_19482 Γ eq.mem_of_coordinate_extension F' de exists_unimodular_congr_lower_bound_of_diag
  obtain ⟨f, f1, f2⟩ := auxiliary_polynomial_substitution_1.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' h_loc_19482 _ F' rfl N n1
  have map_ring_bifiltration_exp_mul_exp : ∀ a ∈ Γ, f a = a := fun a o => (F.base.exists_theta_mem_mul_with_smul_identity a).elim fun z p => sta_101 F'.base (f1 z a p) (power_growth_estimate_of_le_pow z a o p)
  have e1 : Nᴴ * H' * N = H := gradient_eq_fderiv_sum g ι T e Λ u H ϑ x F W ρ ι _ _ Γ uniform_arithmetic_bounds f2 de st
    ((mul_le_small_rpow ι T D k R β x ξ τ m).subset fun a o => ⟨exists_invariant_of_bounded_degree a o.1, o.2⟩)
    (stabilizer_realization_eq_on Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (map_ring_bifiltration_exp_mul_exp a o)))
  have c1 := exists_bounded_eliminant_of_invariant_family F₀.base F₀.aeval_mem_span_of_quotient_span F₀.ne F₀.val J derivation_coordinate_eq_sum deriv_eq_sub_base_value
  have d1 := abs_val_form_le N F₀.aeval_mem_span_of_quotient_span.diff
  choose M hM using fun i => cp (fun z => h_loc_19482 (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, exists_homogeneous_of_bounded_polynomial, exists_homogeneous_of_bounded_polynomial]
    exact (congrArg (fun w => h_loc_19482 w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := polynomial_expression_bound_map_of_monomials F.base F.aeval_mem_span_of_quotient_span F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [map_ring_bifiltration_exp_mul_exp a o] at this
