module

public import P.UniformCoordinateCondition_M46431

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

theorem matrix_filter_coordinate_condition : polynomial_continuity_bound := by
  intro h_arg_9446 g M h_arg_7201 hb hc τ z₀ hτ hz ε hε
  obtain ⟨K, hK, hKs, O, hO, h_loc_11628⟩ := hb τ z₀ hτ hz
  have hcc := hc τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, Siegel_1 q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel_1 τ'' ∧
        paired_theta_evaluation M τ'' z' s' r' = paired_theta_evaluation M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have h_loc_22970 : IsOpen W := isOpen_setOfPred_eventually_nhds
  have h_loc_2541 : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff h_loc_22970).image_of_continuousOn ((h_arg_9446 g M).mono fun p hp => hKs p hp.1)
  have hp0 : theta_coordinate_pair_1 M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨h_loc_21698, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p h_loc_21698) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (h_loc_2541.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨h_loc_13692, hxW⟩
  obtain ⟨p, h_loc_21698, hfp⟩ := h_loc_11628 τ' z s r hτ' h_loc_13692
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨h_loc_21698, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p h_loc_21698)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end w_arith.AbelianHeights_1
