import P.DefinableCoordinateBounds_M63038
import P.ExistsFiniteTranscendenceBasis_M54753
import P.HeightBoundOfValuationBounds_M76646
import P.ExistsIterateStablePrimeSubset_M34353
import P.ExistsIntermediateFieldWithIndepGenera_M94872
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntermediateFieldCoordinates_2.S
open GT
open MvPolynomial (aeval)
theorem uniform_points_of_valuation_extension (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (eta : UniformBounds_1.differential_measure_bound_by_function) : UniformPoints_1.S.intermediate_polynomial_hypothesis_3 := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp sum_vanishes_iff_on_uniqueness_sets W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, mollify_support_and_fderiv, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds_1.extension_valuation_condition k W) ∧ ∃ d ≠ (0 : L), ∀ g, Regular_1 D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, exists_valuation_comparison_family, exists_subst_hom_preserving_constant, base_change_morphism, h⟩ := UniformBounds_1.IntegralFieldExtensions_3.pull exists_homogeneous_of_bounded_polynomial (fun O o => UniformBounds_1.IntermediateFieldBases_1.comap_dvr_or_range_integral O o _) ξ sum_vanishes_iff_on_uniqueness_sets tb mollify_support_and_fderiv
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := UniformBounds_1.ValuationMatrixData.polynomial_relation_of_generators exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd exists_valuation_comparison_family eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ exists_subst_hom_preserving_constant sum_vanishes_iff_on_uniqueness_sets fun θ hθ => by
      obtain ⟨a, a1, e, nonarchimedean_sum_le_one_mul⟩ := polynomial_expression_bound_map_of_monomials exists_valuation_comparison_family.tb exists_subst_hom_preserving_constant hθ δ
      have := polynomial_condition_of_number_field k L N δ X ξ cut gp sum_vanishes_iff_on_uniqueness_sets (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) exists_valuation_comparison_family.tb.1 nonarchimedean_sum_le_one_mul
      exact ⟨R, fun z => nonarchimedean_sum_le_one_mul (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ base_change_morphism), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := UniformBounds_1.IntegralFieldExtensions_3.uniform_points_of_polynomial_relations ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (exists_exponential_counting_parameters rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, symmetric_shear_conjugation, a, w, tez_100, twm_100, analytic_tensor_entry⟩ := exists_intermediate_field_with_indep_generators fg tb (va n k W z D fg UniformBounds_1.IntegralFieldExtensions_3.exists_iterate_stable_prime_subset tb mollify_support_and_fderiv gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, tez_100, twm_100, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, evr_100, blm_100⟩ := h g a
  choose P p1 p2 using fun o => frobenius_semilinear_generation (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (analytic_tensor_entry o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 symmetric_shear_conjugation)
  refine ⟨P, b, p1, evr_100, blm_100.trans_ne n0, fun o => ?_⟩
  rw [blm_100, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end UniformPoints_1.IntermediateFieldCoordinates_2.S
