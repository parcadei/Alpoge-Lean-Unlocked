import P.IterateGrowthBounds_M33989
import P.ValuationAevalLePow_M28892

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationExtension_7.W
open MvPolynomial IntermediateField Set Module UniformBounds_1
open DynamicalSetting_1 (base_field)
theorem valuation_bound_of_torsion_orbit (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (algebraic_bound_of_dehomogenization : UniformPoints_1.padic_matrix_condition_of_theta_addition) (valuation_condition_of_bounded_hypersurface : UniformPoints_1.W.valuation_extension_condition_13) : UniformPoints_1.W.local_valuation_bound_1 := by
  obtain ⟨c, cc, h⟩ := valuation_condition_of_bounded_hypersurface
  refine ⟨c, fun s => UniformPoints_1.W.has_normalized_inverse_data.mono (cc s), fun s k _ _ projective_realization_bound K _ _ ge n hn z D l u n0 f top ⟨P, P0, BoundedMatrixComparison, compatible_residue_maps⟩ ⟨analytic_at_of_local_condition, u0, is_unit_det_of_mem_group, compact_chart_density_gluing⟩ _ => ?_⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k
  have : Countable base_field := FieldOfDefinition.countable_algebraic_extension ℚ base_field
  have : Countable k := by
    obtain ⟨T, hT⟩ := id projective_realization_bound
    have := FieldOfDefinition.implicit_function_of_invertible_derivative (F := base_field) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := base_field) (E := k)).surjective.countable
  obtain ⟨e⟩ := FieldOfDefinition.exists_map_of_aeval_eq_zero_iff k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K f.fg ℂ
  have top' := adjoin_range_comp_eq_top j fr.1 top
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (RestrictedValuations.transcendence_under_algebraic_extension fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => map_tripotent_decomposition (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (RestrictedValuations.power_series_map_of_derivations j f.tb f.dual f'.dual) z a
  refine h s L (exists_ring_model_of_product_independence.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans BoundedMatrixComparison, ?_⟩ ⟨analytic_at_of_local_condition, (map_ne_zero j).2 u0, fun O d => ?_, fun b exi_122 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [compatible_residue_maps, map_zero])
  · exact (up (-1) l u (fun O d => (is_unit_det_of_mem_group O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [uniform_bound_of_auxiliary_estimates k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrank_adjoin_le_of_correspondence j _ (uniform_algebra_bounds_of_dehomogenization k K f.fg (Fin n) _ D f _).1).trans (compact_chart_density_gluing b exi_122)
  · obtain ⟨g, symmetric_shear_conjugation, hg⟩ := algebraic_bound_of_dehomogenization k K f.fg (Fin n) _ D f projective_realization_bound l analytic_at_of_local_condition ((Submodule.ne_bot_iff _).2 ⟨u, mem_valuation_submodule_iff.2 fun O d => (is_unit_det_of_mem_group O d).mono (inv_le_one_of_one_le₀ (one_le_height _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 symmetric_shear_conjugation, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (log_height_monomials_le_1 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints_1.ValuationExtension_7.W
