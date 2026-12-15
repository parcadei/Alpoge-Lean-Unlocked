import P.ExistsSubstHomPreservingConstant_M19671
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.CoefficientBoundOfAlgebraicIndependenc_M42770

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuedFieldPolynomial
open MvPolynomial IntermediateField Set
open Filter hiding map

theorem weighted_monomial_mem (d0 : UniformPoints_1.coeff_mem_adjoin_and_nonzero_criterion) (adjoin_bound_of_polynomial_relation : UniformPoints_1.ideal_tuple_product_and_comparison_laws) : UniformPoints_1.tagged_matrix_inverse_separation_condition := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb R hR
  have s : ∀ c : K, scaled_from_cols_weight_le c R = ev (RingHom.id K) c R := fun c => aeval_option_map_of_fixed c R
  obtain ⟨g, B, E, nz⟩ := continuous_at_gram_of_coordinates ((s _).symm.trans_ne (hR 0))
  obtain ⟨δ, h_le_1636⟩ := (d0 k K fg ι ac ne (Option τ) y tb B).2.1 fun z => nz K (RingHom.id K) 0 (by rw [z, map_zero])
  have symmetric_shear_conjugation : ∀ c, g.eval (algebraMap k K c) ≠ 0 := fun c z => hR c (by rw [s, E, z, map_zero, zero_mul])
  refine ⟨δ, B, h_le_1636, fun c => ⟨_, inv_ne_zero (symmetric_shear_conjugation c), fun O o => ?_⟩, ?_⟩
  · have b : ∀ β, O.valuation (B.coeff β) ≤ adjoin_image_eq_top_of_base_change O B := fun β => by
      by_cases u : β ∈ B.support
      · exact Finset.le_sup (f := fun α => O.valuation (B.coeff α)) u
      · rw [notMem_support_iff.1 u, map_zero]
        exact zero_le
    have : adjoin_image_eq_top_of_base_change O (scaled_from_cols_weight_le (algebraMap k K c) R) ≤ O.valuation (g.eval (algebraMap k K c)) * adjoin_image_eq_top_of_base_change O B := Finset.sup_le fun α _ => by
      rw [s, E, coeff_C_mul, map_mul]
      exact mul_le_mul' le_rfl (val _ b (O.valuation_le_one ⟨_, o.1 c⟩) α)
    rw [pow_zero, mul_one, map_inv₀]
    exact (mul_le_mul' le_rfl this).trans_eq (inv_mul_cancel_left₀ ((map_ne_zero _).2 (symmetric_shear_conjugation c)) _)
  obtain ⟨c₀, c0, P, coordinate_components_invariant_1, component_mul_projection_apply⟩ := h_le_1636
  have := tb.isAlgebraic_field
  have := (fg.top (adjoin k (range y))).fin
  have : Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K) := minpoly.AlgHom.fintype _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →ₐ[k] AlgebraicClosure K, φ = aeval (algebraMap K (AlgebraicClosure K) ∘ y) := ⟨_, rfl⟩
  have inj : Function.Injective φ.toRingHom := hφ ▸
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have key : ∀ t, ∏ σ : K →ₐ[adjoin k (range y)] AlgebraicClosure K, ev σ.toRingHom t B = C c₀ * ev φ.toRingHom t P := fun t => by
    have := congrArg (ev (RingHom.id _) t) component_mul_projection_apply
    rw [sum_sq_norm_inner_matrix_mul_vec_eq, finprod_eq_prod_of_fintype, map_prod, map_mul, ev_const, specialize_coefficients, ← hφ] at this
    simpa only [eval_frobenius_scaling, RingHom.id_comp, RingHom.id_apply] using this
  have h2 : ∀ t, ev φ.toRingHom t P ≠ 0 := fun t =>
    right_ne_zero_of_mul ((key t).symm.trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => nz _ _ _))
  filter_upwards [exists_primitive_residue_multiple (k := k) inj coordinate_components_invariant_1.1 h2, coefficient_bound_of_algebraic_independence (P := P) fun z => h2 0 (by rw [z, map_zero])] with c p1 p2
  have bounded_polynomial_projection : ideal_tuple_condition k y δ (ev (RingHom.id K) (algebraMap k K c) B) := ⟨c₀, c0, _, ⟨p1, p2.trans coordinate_components_invariant_1.2⟩, by
    have q : φ.toRingHom (algebraMap k _ c) = algebraMap k _ c := φ.commutes c
    rw [sum_sq_norm_inner_matrix_mul_vec_eq, finprod_eq_prod_of_fintype, specialize_coefficients, ← hφ, map_coordinate_eval, RingHom.comp_id, q, ← key]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have q' : σ.toRingHom (algebraMap k K c) = algebraMap k _ c := (σ.restrictScalars k).commutes c
    rw [map_coordinate_eval, RingHom.comp_id, q']⟩
  have a := adjoin_bound_of_polynomial_relation k K fg ι ac ne τ y tb
  have := (a.2 _ 0 δ (a.1 _ (symmetric_shear_conjugation c))).1 _ bounded_polynomial_projection
  rwa [zero_add, ← E, ← s] at this

end UniformPoints_1.ValuedFieldPolynomial
