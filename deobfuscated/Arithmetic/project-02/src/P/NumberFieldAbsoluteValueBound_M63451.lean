import P.ModelLiftingPrinciples_M66940

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData

theorem number_field_absolute_value_bound_38 : genus_rank_bound_of_pointed_mordell := by
  intro g r ε B h_measurable_42 F E _ _ _ _ _ hr A S h_loc_11649 h_loc_10644 m hm
  obtain ⟨χ', -, hle⟩ := h_measurable_42 F E hr A Fin.elim0 S h_loc_11649 (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, hlo_136, hsmooth⟩ := h_loc_10644 w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, hlo_136, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, hlo_136⟩, h0, h_loc_18941⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using hlo_136⟩, h0, h_loc_18941⟩
  · obtain ⟨⟨hneg, hlo_136⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using hlo_136⟩, h0, hint⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
