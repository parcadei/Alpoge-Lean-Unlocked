import Statements.EffectiveSubspace
import P.Statement_M50883

theorem EffectiveSubspaceProof.definitions_eq_2 :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @_root_.w_arith.Roth_1.Subspace_1.infiniteNorm_1 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @_root_.w_arith.Roth_1.Subspace_1.finite_place_vector_value ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @_root_.w_arith.Roth_1.Subspace_1.relativeLogHeight_1 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @_root_.w_arith.Roth_1.Subspace_1.affineHeight_1 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @_root_.w_arith.Roth_1.Subspace_1.formHeight_1 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @_root_.w_arith.Roth_1.Subspace_1.listHeight_1 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @_root_.w_arith.Roth_1.Subspace_1.lhs ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @_root_.w_arith.Roth_1.Subspace_1.Fra_100 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @_root_.w_arith.Roth_1.Subspace_1.singleBound_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveSubspaceProof.sta_101 :
    EffectiveSubspace.Statement = (type_of% @ExplicitBounds_1.EffectiveSubspace_1.Statement_2) :=
  rfl

theorem EffectiveSubspaceProof.statement_proved_2 : EffectiveSubspace.Statement :=
  @ExplicitBounds_1.EffectiveSubspace_1.Statement_2
