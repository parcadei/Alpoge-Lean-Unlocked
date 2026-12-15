import P.GeometricBoundsOfEffectiveCosetBounds_M41424
import P.LocalFactorCongruence_M15162
import P.CyclotomicCoordinateCriterion_M56503
import P.EtaleEvalMemMinimalPrime_M84789
import P.ExistsNumberFieldLift_M71655

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1

open arithmetic_geometry_condition_11 intermediate_number_field_bound_1 jacobian_finiteness_reduction in
theorem reduce_jacobian_finiteness : jacobian_finiteness_reduction := by
  classical
  intro uniform_basis_bound cut presentation geometric_polynomial_criterion h_arg_1176 α h K _ A r c X hX
  obtain ⟨n', σ, h_le_7544, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
  obtain ⟨g, θ, hlo_122, h_loc_23921, h_le_6612⟩ := exists_bounded_polynomial_parameter ω G σ
  have hirr := coordinate_criterion_of_compatibility geometric_polynomial_criterion hρ hΛ hf
  obtain ⟨CyclotomicBaseField, _, _, o, ξ, h_loc_23709, h_arg_1709, hadj, hξ⟩ := exists_generic_evaluation (E := Algebraic_1) hρ hirr
  have hgen := cyclotomic_coordinate_criterion (ω := ω) hρ hΛ h_loc_23709 h_arg_1709 hadj fun q m hq =>
    homogeneous_point_criterion hρ hirr h_loc_23709 hξ hq
  refine ⟨g, fun d => (h_arg_1176 K r (Fin n) ρ ω G (α (g + d)) Algebraic_1).toFinset.image (torus_approximation_of_linear_maps f),
    fun F _ h_loc_8778 P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_loc_19757 : (m • f (.ofMul P)).BaseChangeCompatibility fun l => algebraMap F Algebraic_1 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, h_loc_11784, exists_weighted_homogeneous_monic_relation, h_loc_19600⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    hlo_122 h_loc_23921 CyclotomicBaseField o ξ hgen σ h_le_7544 h_le_6612 F Algebraic_1 (f (.ofMul P)) m z ((affine_ratio_cover_compatibility hf hσ P).2 hP) hm h_loc_19757
  obtain ⟨F'', _, y'', h_arg_1021, h_loc_10606, hrank, h_le_2133⟩ := exists_number_field_lift F' y
  have h_mem_1557 : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨torus_approximation_of_linear_maps f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    h_arg_1021, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [h_mem_1557]
    simpa only [h_loc_10606] using hQ
  · rw [mem_boundary_preimage_iff, ofMul_mul, map_add, ofMul_inv, map_neg, h_mem_1557, neg_add_eq_sub]
    exact hPQ
  · rw [← affine_ratio_cover_compatibility hf hσ, ofMul_mul, map_add, h_mem_1557]
    exact h_loc_11784 _ ((mem_boundary_preimage_iff f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation
  · rw [h_le_2133]
    exact h_loc_19600

end AbelianSetting_1
