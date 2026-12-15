import P.BaseBoundPrimePowerWindow_M98783
import P.LeIterateSequenceBound_M77636

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1

theorem effective_faltings_coset_bound_four_jumps :
    Corollaries_1.LogCotangent_1.effective_faltings_coset_bound_1 (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1)) :=
  Corollaries_1.LogCotangent_1.log_cotangent_criterion _ _ w_arith.NatBounds.GeneratedCotangent_1.theta_locus_jump_bound
    w_arith.NatBounds.GeneratedCotangent_1.stable_lift_family Field.absolute_height_condition_holds_3 w_arith.VojtaEffective_1.uniform_vojta_faltings_bounds

end w_arith.NatBounds.LogCotangent_1
