import Statements.EffectiveRidout
import P.Statement_M59793

theorem EffectiveRidoutProof.definitions_eq_2 :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.w_arith.Roth_1.coefficientNorm_1 ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.w_arith.Roth_1.logSum_1 ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.w_arith.Roth_1.RidoutBound_1 ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.w_arith.Roth_1.RidoutWith_1 ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.w_arith.Roth_1.ridoutExplicit_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveRidoutProof.sta_101 :
    EffectiveRidout.Statement = (type_of% @w_arith.Roth_1.Statement_1) :=
  rfl

theorem EffectiveRidoutProof.statement_proved_2 : EffectiveRidout.Statement :=
  @w_arith.Roth_1.Statement_1
