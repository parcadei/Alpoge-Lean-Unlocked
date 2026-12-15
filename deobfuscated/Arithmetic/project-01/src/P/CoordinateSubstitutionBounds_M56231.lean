import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

theorem coordinate_substitution_bounds : substitution_and_option_coordinate_bounds := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs trace_bound_of_entry_bounds hra hl hi product_index_transfer hcol h_loc_4271
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (trace_bound_of_entry_bounds j f q)
  · rcases o with _ | j
    · exact hF _ _ (product_index_transfer f)
    · exact hF _ _ (h_loc_4271 j f)

end w_arith.FixedDegree_1
