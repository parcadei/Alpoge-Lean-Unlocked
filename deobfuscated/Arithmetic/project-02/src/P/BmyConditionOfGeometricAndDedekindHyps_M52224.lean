import P.MultiplicativeMajorantFamily_M44278
import P.ExistsChartForParameterFiber_M58751
import P.FormallySmoothStalkOfBaseChange_M06529
import P.ProperOfGeometricFiberStalks_M59912

namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1

open bmy_condition_of_geometric_and_dedekind_hyps in
theorem bmy_condition_of_geometric_and_dedekind_hyps (k : NormalLevelSubgroup) (hN : geometric_inequality_condition) (h_arg_5585 : dedekind_norm_condition_4) : majorant_bogomolov_miyaoka_yau_condition := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, proper_of_geometric_fiber_stalks f h4, exists_curve_derivation_bound k h1 h4⟩⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
