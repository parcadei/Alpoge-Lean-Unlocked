import Statements.EffectiveFaltingsDefinitions
import P.EffectiveFaltingsBoundOfIteratedJump_M74759
import P.ExistsComplementaryRankMinor_M86270

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveFaltingsProof

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1 in
theorem faltings_coset_bound_eq (a : ℕ → ℕ) : faltings_coset_bound a = fun g d => a (g + d) := rfl

theorem sta_101 : EffectiveFaltings.AbelianSetting.OffCosetsWith (w_arith.V.EffectiveForm_1.jump_1^[5] w_arith.VojtaEffective_1.vojtaConst_1)
      (fun g d => w_arith.V.EffectiveForm_1.jump_1^[5] w_arith.VojtaEffective_1.vojtaConst_1 (g + d)) ↔
    (type_of% @_root_.AbelianSetting_1.effective_faltings_bound_of_iterated_jump) := by
  rw [faltings_coset_bound_eq]
  exact EffectiveFaltings_2.exists_edge_representatives _ _

theorem effective_faltings_of_iterated_jump : EffectiveFaltings.StatementWith (w_arith.V.EffectiveForm_1.jump_1^[5] w_arith.VojtaEffective_1.vojtaConst_1) :=
  ⟨(w_arith.NatBounds.LogCotangent_1.computable_iterated_faltings_bound 5).1, sta_101.mpr _root_.AbelianSetting_1.effective_faltings_bound_of_iterated_jump,
    fun b => w_arith.EffectiveRankBounds.exists_complementary_rank_minor 5 b⟩

theorem statement_proved_2 : EffectiveFaltings.Statement :=
  ⟨⟨_, effective_faltings_of_iterated_jump⟩, EffectiveFaltings_2.exists_bihomogeneous_coordinates.mpr _root_.AbelianSetting_1.effective_faltings_condition_holds⟩

end EffectiveFaltingsProof

end
