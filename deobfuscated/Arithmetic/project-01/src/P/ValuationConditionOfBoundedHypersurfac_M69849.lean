import P.WeightedIrreducibilityBounds_M55354
import P.TendstoOfFlatValuationTransfer_M25015

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuedSpecialization_1
open MvPolynomial Set

theorem valuation_condition_of_bounded_hypersurface (partial_derivative_relations : UniformPoints_1.siegel_family_number_field_valuation_condition) (uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition) (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : UniformPoints_1.valuation_extension_of_chart_and_hypersurface := by
  rintro ⟨c, cc, hc⟩ uniform_points_polynomial_condition ⟨B, coordinate_transform, hB⟩
  obtain ⟨R, nat_matrix_to_real, hR⟩ := partial_derivative_relations
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((arithmetic_analytic_parametrization_base_change _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), coordinate_transform.comp ((arithmetic_analytic_parametrization_base_change _ _).2 c1 (nat_matrix_to_real.comp c1)).1, ?_⟩
  rintro s K _ _ - n exists_bezout_on_zero_locus z D l u n0 exists_valuation_comparison_family top ⟨P, P0, Ps, compatible_residue_maps⟩ ⟨analytic_at_of_local_condition, u0, is_unit_det_of_mem_group, exists_witness_of_auxiliary_minor⟩ integral_field_realization_norm_of_coords
  obtain ⟨χ, ir, h_loc_14263, id⟩ := gen uniform_points_polynomial_condition_1 exists_valuation_comparison_family.tb.1 P0 compatible_residue_maps
  obtain ⟨b, eval_eq_zero_of_aeval_eq_zero_of_indep, derivation_residue_set⟩ := hc s n exists_bezout_on_zero_locus χ (h_loc_14263.trans Ps) ir
  obtain ⟨M, analytic_polynomial_bound_3, A, dA, cont_diff_at_smul_fderiv_apply, smul_mixed_monomial_inl, φ, base_change_morphism, hφ⟩ := uniform_points_polynomial_condition K n b z χ id derivation_residue_set
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have matrix_submodule_bound_combined : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have integral_base_of_positive_level : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ exists_bezout_on_zero_locus) (eval_eq_zero_of_aeval_eq_zero_of_indep.trans (Nat.le_succ _)))
  have exists_preimage_of_mem_degree_zero : aeval z (A 0) ≠ 0 := fun e => (cont_diff_at_smul_fderiv_apply 0).1 (div_eq_zero_iff.2 (.inl e))
  have h_loc_7880 : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (number_field_evaluation_estimate id)
    (fun i => by
      split_ifs
      · exact (h_loc_7880 _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((h_loc_7880 _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K exists_valuation_comparison_family.fg (Fin n) _ D exists_valuation_comparison_family inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self exists_preimage_of_mem_degree_zero⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 smul_mixed_monomial_inl)))) cont_diff_at_smul_fderiv_apply
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos analytic_at_of_local_condition (Nat.succ_pos _), mul_ne_zero exists_preimage_of_mem_degree_zero (pow_ne_zero _ u0), g_of_lefschetz_and_symmetric_operators is_unit_det_of_mem_group _ _ fun O o => valuation_eval_degree_bound o z h_loc_7880 (h_loc_7880 0), fun j eventually_eq_of_equal_invariants => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (exists_witness_of_auxiliary_minor _ (Nat.mul_pos (Nat.succ_pos _) eventually_eq_of_equal_invariants)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (matrix_submodule_bound_combined.trans (Nat.le_add_right _ _))
  · obtain ⟨g, symmetric_shear_conjugation, hg⟩ := integral_field_realization_norm_of_coords trivial m m0
    have := g_of_lefschetz_and_symmetric_operators hg (φ ^ (n + 1)) 1 (w' := fun O => UniformBounds_1.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (tendsto_of_flat_valuation_transfer _ O) (integral_base_of_positive_level.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ base_change_morphism) (pow_ne_zero _ symmetric_shear_conjugation), this⟩
end UniformPoints_1.ValuedSpecialization_1
