import P.ModelLiftingPrinciples_M74246
import P.FiniteListCondition_M08194
import P.UniformBoxBounds_M41443
import P.ProjectiveImageCriterion_M17294
import P.ResidueDerivationIndependentSum_M37072

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem cubic_splitting_size_bounds {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m : ℕ} (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have ad_cube_apply_eq_ad_apply : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end w_arith.E.RationalUltrascale
