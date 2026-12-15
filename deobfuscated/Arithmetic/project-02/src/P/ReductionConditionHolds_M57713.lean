import P.GeometricBoundsOfEffectiveCosetBounds_M41424
import P.EtaleEvalMemMinimalPrime_M84789
import P.ExistsPowEqPoint_M90755
import P.IntegralSubsetMonomialEstimate_M11756
import P.ArithmeticGeometryCriterion_M20487

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1

open geometric_bounds_of_effective_coset_bounds AbelianSetting_1.arithmetic_geometry_condition_11 arithmetic_geometry_condition_11 in
theorem reduction_condition_holds : geometric_bounds_of_effective_coset_bounds := by
  intro number_field_condition_holds_1 uniform_basis_bound presentation geometric_polynomial_criterion number_field_valuation_condition_2 dedekind_field_condition_holds_10 finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_loc_11894⟩ := dedekind_field_condition_holds_10 K G
  have height_ratio_le : ∀ m : ℕ, m ≠ 0 → ∀ p : H.FieldValuedPoint Algebraic_1, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := exists_pow_eq_point number_field_condition_holds_1 uniform_basis_bound presentation geometric_polynomial_criterion number_field_valuation_condition_2 K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := integral_subset_monomial_estimate number_field_valuation_condition_2 hρ H span closed height_ratio_le
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_le_7544, hσ⟩ := h_loc_11894 X hX
  obtain ⟨g, θ, hlo_122, h_loc_23921, h_ne_zero_788⟩ := AbelianSetting_1.jacobian_finiteness_reduction.exists_bounded_polynomial_parameter ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) Algebraic_1
  refine ⟨g, (hfin.image (torus_approximation_of_linear_maps e)).toFinset, fun F _ h_loc_8778 P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, h_le_7456, hQ', hPQ, hon, exists_weighted_homogeneous_monic_relation, h_loc_19600⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    hlo_122 h_loc_23921 L o ζ hgen σ h_le_7544 h_ne_zero_788 F Algebraic_1 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨torus_approximation_of_linear_maps e H', (Set.Finite.mem_toFinset _).2 ⟨H', h_le_7456, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [mem_boundary_preimage_iff, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((mem_boundary_preimage_iff e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation
  · rw [← coordinate_height_eq_affine_ratio_height hΛ]
    exact h_loc_19600

end AbelianSetting_1.SemiAbelianExtension
