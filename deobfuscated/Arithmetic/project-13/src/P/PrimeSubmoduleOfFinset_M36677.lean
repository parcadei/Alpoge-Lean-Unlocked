import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion MvPolynomial

theorem prime_submodule_of_finset (h : gen_residue_character_eq_eval_prod) : exists_residue_character_linear_transfer := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, h_loc_6324, trace_bound_of_entry_bounds⟩ := regular_polynomial_representation (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_loc_21738, com_102⟩ := ht.exists_periodic_model
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have house_zero_2 : ∀ I l i, dep l ≤ i → p ^ i ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [h_loc_21738, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_loc_6324]
    exact derivative_eq_zero_of_weight_ge (hN.trans (prime_le_weight_of_refinement ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, height_bound_prod⟩ := hT.exists_witt_coefficients_of_support_bound hc K (Finset.univ.sup dep) fun I l => house_zero_2 I l _ (hM l)
  have h_loc_5653 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact house_zero_2 I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : GradedWittAction p K ν T := height_bound_prod ▸ graded_witt_action_sum hp h_loc_5653 _
  have hε : ∀ I, ((projective_family_criterion p K N).comp f.toLinearMap) (T.coeff I) = eval_two_relation_of_algebraic_coefficients p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_loc_21738, expansion_eq_div_coeff, ← constant_coeff_atlas_polynomial (p := p), ← h_loc_6324]
    rfl
  refine ⟨_, restrict_support_witt_character hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (residue_character dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero h_loc_5653 hM y, ← height_bound_prod, ← com_102]
  have hinv : ∀ y y' : WittCoordinateLift p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [trace_bound_of_entry_bounds, trace_bound_of_entry_bounds, ← period_uniformization_add, hy, period_action_zero, AlgHom.id_apply]
  rw [← polynomial_image_comparison (trace_bound_of_entry_bounds y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, functional_mul_eq_dual_map]

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
