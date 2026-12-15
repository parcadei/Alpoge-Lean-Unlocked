import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

private theorem canonical_order_eq_order_sub_one (cl : Bou_101) (hD : valuation_polynomial_condition_3) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (Y : Frame k F) (R : Place_1 k F) {t : F} (ht : Y.D t = 1) (h : R.valuation_pow_degree_le_of_total_degree_le t ≠ 0) : Y.K R = R.valuation_pow_degree_le_of_total_degree_le t - 1 := by
  have hz := R.rec_101 cl.algebraic_extension_condition_3
  obtain ⟨h0, hK⟩ := Y.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 R hz
  have := (((hD k F Y R _ hz).1 0 _ (restrict_scalars_lifts_zero ((Y.D R.exists_bounded_homogeneous_reduction)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6]) t h).2
  rw [hK, ← R.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h0, ← this]
  simp [ht]

private theorem exists_algebraically_closed_lift (cl : Bou_101) {k F E : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field E]
    [Algebra k E] [IsCurveFunctionField k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : Place_1 k E) :
    ∃ y : Place_1 k F, (∀ f, w.finrank_le_sum_local_contributions 0 (i f) ↔ y.finrank_le_sum_local_contributions 0 f) ∧ ∀ f, y.finrank_le_sum_local_contributions 1 f → w.finrank_le_sum_local_contributions 1 (i f) := by
  have eva_108 : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.finrank_le_sum_local_contributions 0 (i f) := fun f =>
      (cl.field_algebra_condition_4 k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.vanishing_order_sub_value cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.filtration_iff_le_valuation h0] at h1
    rw [map_inv₀, w.filtration_iff_le_valuation (inv_ne_zero h0), w.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h0] at h2
    omega
  let y : Place_1 k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.coefficient_map_eq c), eva_108⟩
  have up : ∀ f, w.finrank_le_sum_local_contributions 0 (i f) ↔ y.finrank_le_sum_local_contributions 0 f := fun f => by
    rw [← cl.field_algebra_condition_4, ← cl.field_algebra_condition_4]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.filtration_iff_le_valuation (inv_ne_zero h1), y.filtration_iff_le_valuation (inv_ne_zero h0), w.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h1,
    y.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h0] at this
  rw [y.filtration_iff_le_valuation h0] at hf
  exact Or.inr (by omega)

theorem finsupp_valuation_polynomial_bound : polynomial_lifting_condition_1 := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ eva_108
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 eva_108
  have eq_zero_of_rat_mul_integral : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.continuous_polynomial_eq k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.algebraic_field_condition_1 k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.algebraic_relation k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.algebraic_relation k E _ eq_zero_of_rat_mul_integral).union (cl.algebraic_relation k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨tez_100, twm_100⟩, analytic_tensor_entry, invariant_period_coefficient⟩ := hw
  obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta⟩ := exists_algebraically_closed_lift cl hx i w
  obtain ⟨y', exists_valuation_parameter, h_arg_7165⟩ := exists_algebraically_closed_lift cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have h_loc_7969 : y' ≠ y := by
    rintro rfl
    have h := y'.vanishing_order_sub_value cl ((frame_residual f).1 (Or.inr analytic_tensor_entry.ge))
    have := w.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 (mixed_anticommutator_eq_scaled_delta _ h) (h_arg_7165 _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.filtration_iff_le_valuation (sub_ne_zero.2 hf)] at this
    omega
  have hl' : CompatibleReductionLift d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.filtration_iff_le_valuation (sub_ne_zero.2 (hx' _))).1 (w.vanishing_order_sub_value cl (Or.inr twm_100.ge))
  have h2 := canonical_order_eq_order_sub_one cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.finrank_le_sum_local_contributions 0 (a X.x) := ((hD k F X y' _ (y'.rec_101 cl.algebraic_extension_condition_3)).1 d a hl).2.1 (hreg y' h_loc_7969) _
    ((exists_valuation_parameter _).1 (Or.inr twm_100.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 ((exists_valuation_parameter _).2 h3) (w.constant_regular_at_place cl.field_algebra_condition _)) (i y.exists_bounded_homogeneous_reduction)
    ((frame_residual _).2 (Or.inr (by rw [y.rec_101 cl.algebraic_extension_condition_3]; norm_num)))
  rw [hi, frame_residual] at h4
  rcases h4 with h | h
  · rw [h, y.valuation_eq_exp_neg_order] at hp
    omega
  · omega

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
