module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1

public theorem dedekind_condition_of_finite_bounds : WittHomogeneityHypotheses → number_field_ideal_principle → valuation_range_and_basis_condition → dedekind_number_field_condition_12 → exists_smooth_place_in_valuation_ring := by
  intro k pow_dvd_of_mem_sup_span basis sep
  unfold exists_smooth_place_in_valuation_ring valuation_family_criterion complex_coordinate_valuation_test
  intro _ K _ J _ s w T E M hT hE h_le_7173 hM F _ _ g x ζ hx hζ h_loc_22117
  obtain ⟨w₀, hw₀⟩ := (k.dual_extends_number_field_embedding K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((pow_dvd_of_mem_sup_span s J).2 w T hT).2.1 _
  obtain ⟨T', h_arg_1542, h_arg_3320, h_arg_4528⟩ := sep K J s w T E M hT hE h_le_7173 hM F g x ζ hx hζ h_loc_22117
  obtain ⟨com_102, -⟩ := basis K J s w T E M hT hE h_le_7173 hM F g x ζ hx hζ h_loc_22117
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have h_loc_17349 : valuation_extension_data_1 w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, h_arg_3320 P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', h_loc_12522, h_loc_84⟩ := k.smooth_local_coordinates_exist K F g w₀ (w.comap ζ).valuationSubring T' h_arg_1542.1
    h_arg_1542.2 h_loc_17349 (fun y => (com_102 y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, bounded_field_representation_one⟩ := (h_arg_4528 y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 bounded_field_representation_one⟩
  refine ⟨O', h_loc_84.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := h_loc_12522 ▸ hy
  exact hy'

end w_arith.AbelianHeights_1.RelativeForm_1
