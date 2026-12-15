import Mathlib
import P.AnalyticLocalSection_M21610
set_option autoImplicit false

namespace SiegelGeometry

theorem differential_regularity_condition_holds_1 : exists_algebraically_independent_components := by
  intro h_exists_155 h_loc_9872 h_arg_5662 g
  obtain ⟨c, hc, homogeneous_component_mem_move⟩ := h_loc_9872 g
  obtain ⟨c', η, hc', h_lt_795, hη, h_mem_2089⟩ := h_arg_5662 g c hc
  obtain ⟨M₀, h_loc_3537, h_loc_9611⟩ := h_exists_155 g c' hc'
  refine ⟨M₀, h_loc_3537, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := h_loc_9611 M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', h_lt_795, hη, homogeneous_component_mem_move, h_mem_2089, hbase⟩

end SiegelGeometry
