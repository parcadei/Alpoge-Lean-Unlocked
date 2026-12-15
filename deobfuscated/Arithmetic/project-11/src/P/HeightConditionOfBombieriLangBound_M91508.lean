import P.EtaleSolution_M71087
import P.ExistsChartForParameterFiber_M91011

namespace ExplicitBounds_1

open AbcStatement_1

theorem height_condition_of_bombieri_lang_bound_1 (h : parameter_fiber_height_bound_condition) : parameter_fiber_height_condition :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end ExplicitBounds_1
