import P.DefinableCoordinateBounds_M63038
import P.MapAevalEqZeroOfKerLe_M84306
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntermediateFieldLinearAlgebra.S
open Set TensorProduct MvPolynomial IntermediateField UniformPoints_1.S
theorem mem_of_same_polynomial_relations (finite_algebra_of_coeff_lifts : UniformPoints_1.S.general_type_transfer_of_coordinate_bounds) (germ_rigidity_of_local_constancy : UniformBounds_1.polynomial_descent_of_iterate) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) : UniformPoints_1.S.hypersurface_adjoined_field_image_subsingleton := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w fg ir hR
  rintro _ ⟨p, ⟨mp, bp, exists_finite_level_representatives, ap, dp, gp⟩, rfl⟩
  obtain ⟨F, _, _, η, pol_113, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k L fg F
  have ld := (exists_ring_model_of_product_independence.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have int_109 (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : exists_rational_intertwiner_of_weight_vanishing (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, tensor_map_pure]
  have e2 (o) : exists_rational_intertwiner_of_weight_vanishing (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, tensor_map_pure]
  have weighted_idempotent_presentation (q : π → k) : w q = fun o => exists_rational_intertwiner_of_weight_vanishing (aeval q) (.id k L) (a (some o)) / exists_rational_intertwiner_of_weight_vanishing (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, h_arg_235⟩ : ∃ w' : Option σ → L', (w' = definable_coordinate_bounds (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => exists_rational_intertwiner_of_weight_vanishing (aeval η) j (a (some o)) / exists_rational_intertwiner_of_weight_vanishing (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : CanonicalAnticommutationRelations k (w q ∘ some) c) : CanonicalAnticommutationRelations F (w' ∘ some) (j ∘ c) := by
    rw [weighted_idempotent_presentation] at h
    rw [h_arg_235]
    exact partial_derivative_relations ld int_109 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := unit_relations_iff_algebraic_independent.1 (by simpa [Function.comp_def] using r p mp bp (unit_relations_iff_algebraic_independent.2 ap))
  have local_pair_relation : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => exists_finite_level_representatives (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [h_arg_235]
    refine rel ld int_109 ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← weighted_idempotent_presentation]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := coefficient_bound_of_algebraic_independence a' local_pair_relation z
  replace d : definable_total_degree_le F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := germ_rigidity_of_local_constancy k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact finite_algebra_of_coeff_lifts k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (pol_113 c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => local_pair_relation (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (aeval_eq_zero_iff_of_prime_relation : map (eval q) R ≠ 0) (matrix_relation_of_mem : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ definable_total_degree_le k (w q)) : adjoin k (range (w q)) = C :=
    eq (coefficient_bound_of_algebraic_independence matrix_relation_of_mem aeval_eq_zero_iff_of_prime_relation (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [h_arg_235] at this
      rw [weighted_idempotent_presentation]
      exact pow_mul_mem_of_span_mul_le ld int_109 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) pol_113 this) fun ν _ c com_124 h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (com_124 n)))) (linear_independent_over_adjoin (r q m n (anticommutation_of_bounded matrix_relation_of_mem h)))).trans (d.trans dq)
  rintro _ ⟨q, ⟨minpoly_eq_of_monic_irreducible, normalized_inverse_data_of_eval, aeval_eq_zero_iff_of_prime_relation, matrix_relation_of_mem, dq, -⟩, rfl⟩
  exact (key p mp bp exists_finite_level_representatives ap dp).trans (key q minpoly_eq_of_monic_irreducible normalized_inverse_data_of_eval aeval_eq_zero_iff_of_prime_relation matrix_relation_of_mem dq).symm
end UniformPoints_1.IntermediateFieldLinearAlgebra.S
