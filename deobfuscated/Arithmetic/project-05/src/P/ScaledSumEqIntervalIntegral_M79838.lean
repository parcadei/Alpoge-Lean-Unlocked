module

public import P.LeSmulOfThetaTransformation_M15467
public import P.ExistsDualCoordinateExpansion_M93305

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
theorem scaled_sum_eq_interval_integral [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (X : EquivariantVectorCovectorFamily a) : Nonempty (FundamentalIntervalMeasure X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := exists_local_factors_with_interval_measure ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := LocalMatrixApproximation.exists_dense_equivariant_extension ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.nonempty_fundamental_interval_measure T.src.one
  exact B'.ten_variable_degree_induction hM E.i X

end Ari_102.PrimeLocalAnalysis
