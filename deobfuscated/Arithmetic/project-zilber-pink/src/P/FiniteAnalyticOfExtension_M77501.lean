import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.AnalyticLinearMapMatrix_M68861

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Set

theorem finite_analytic_of_extension (h4 : upper_half_plane_action_laws) (h_loc_9582 : analytic_continuation_condition_40) (h_loc_102 : annihilator_analytic_extension_condition) : annihilator_continuity_condition := by
  intro g r κ _ D β 𝒳 hD h_loc_1476 hβ hc hX h_loc_6512 h_loc_18476
  obtain ⟨w, hw, hg⟩ := h_loc_18476
  have hm : ∀ u ∈ D, β u ∈ theta_coordinate_value_pow_four_transform g r := fun u hu => h_loc_6512 ⟨u, hu, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently : ∀ X ∈ 𝒳, ∀ y ∈ theta_coordinate_value_pow_four_transform g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (h_loc_102 g r 𝔩 T hN).2.2.1 y hy hyc
  have h_mem_633 : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have h_le_8613 : ContinuousOn β D := fun x hx => (h_mem_633 x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, h_loc_10553, h_le_6203⟩ := CountableFibers.countable_cover_local_image hD h_le_8613 hm hc nonvanishing_on_closed_ball_of_frequently hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine CountableFibers.open_subset_image_criterion hD h_loc_1476.isPreconnected hVo hVn h_loc_10553 h_le_6203 ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T := by
    refine nonvanishing_on_closed_ball_of_frequently _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (h_mem_633 w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, h_arg_1288, -⟩ := h_loc_102 g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := h_arg_1288 (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := h_loc_9582 g r 𝔩 (β w') hN'
  have h_loc_2541 : analytic_sequence_of_auxiliary_hypotheses 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [h_loc_2541] at hacc ⊢
  have dif_105 : (exists_homogeneous_of_bounded_polynomial (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact CountableFibers.analytic_matrix_transform hD hβ (exists_homogeneous_of_bounded_polynomial (β w')) dif_105 hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := hC.rat c hc
      exact ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩) hw' hC.op.2.2.2.1 hacc

end is_admissible_matrix
