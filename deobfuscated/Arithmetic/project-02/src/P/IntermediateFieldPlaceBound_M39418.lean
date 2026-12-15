import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem intermediate_field_place_bound_1 : valuation_extension_condition_118 := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz h_loc_9220 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  obtain ⟨⟨analytic_at_of_local_condition, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨symmetric_shear_conjugation, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z symmetric_shear_conjugation g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 nonsingular_zero_1 dot_product_singleton_words
  have d3 := dot _ _ _ 0 analytic_at_of_local_condition l1 nonsingular_zero_1 ad_cube_apply_eq_ad_apply
  rw [exi_136.valuation_extension_condition_77.exists_bounded_local_ideal_expansion] at d2 d3
  have valued_matrix_criterion_1 : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → bilinear_form_condition L Ω B (exists_multiple_of_eigenvalue_mem s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [exists_multiple_of_eigenvalue_mem, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.valued_matrix_criterion_1 _
  have h_loc_4063 : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → bilinear_form_condition L Ω B (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s)) := fun ι _ s hs =>
    valued_matrix_criterion_1 _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : bilinear_form_condition L Ω B (exi_113 K t) := valued_matrix_criterion_1 _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have FieldPredicateClosure : B (continuous_dbar_norm_sq_sum K d) (le_iterate_succ_of_le_cube t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (h_loc_4063 _ _ s0 _ h_loc_9220)
  have lF : B (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun q : E.l => q.1)) (le_iterate_succ_of_le_cube t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (h_loc_4063 _ _ analytic_at_of_local_condition _ h_loc_9220)
  have arithmetic_parameter_bound_3 : B (exi_113 K t) (le_iterate_succ_of_le_cube t K E d) = 0 := by
    have f1 := (hI.has_100 F _ rfl _ _ s0).fibre
    have f2 := (hI.has_100 F _ rfl _ _ symmetric_shear_conjugation).fibre
    rw [s1, CartierDivisor.integral_relation_over_fraction_field, k.has_100.algebraic_extension_condition_2] at f1
    rw [g1, CartierDivisor.integral_relation_over_fraction_field, k.has_100.algebraic_extension_condition_2] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [le_iterate_succ_of_le_cube, map_sub, map_add, mul_sub, mul_add, curve_point_vanishing_of_fiber_hypotheses, continuous_dbar_norm_sq_sum, f1, f2]
    push_cast
    ring
  have bounded_affine_hypersurface_realization : B (extension_set_of_finset t K E) (le_iterate_succ_of_le_cube t K E d) = 0 := by
    rw [extension_set_of_finset, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, arithmetic_parameter_bound_3]
    simp
  have hχ : (0 : ℝ) < 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := by
    have : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (curve_point_vanishing_of_fiber_hypotheses ▸ hχ), ?_, arithmetic_parameter_bound_3, ?_, bounded_affine_hypersurface_realization, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (h_loc_4063 _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, FieldPredicateClosure, arithmetic_parameter_bound_3]
    simp
  · have : B (le_iterate_succ_of_le_cube t K E d) (le_iterate_succ_of_le_cube t K E d) = -B (le_iterate_succ_of_le_cube t K E d) (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [le_iterate_succ_of_le_cube]
      rw [map_sub, map_add, hI.symm _ (continuous_dbar_norm_sq_sum K d), hI.symm _ (extension_set_of_finset t K E), FieldPredicateClosure, bounded_affine_hypersurface_realization]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
