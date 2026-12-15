import P.ConjugateTorusForms_M84160
import P.CompletionLimitOfLieRelations_M83425
import P.ExistsAnalyticInverseAdd_M25686

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def witt_relation_value_1 (ξ : local_measure_index W n) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)) (y : ι → witt_vector_ring p)
    (T : Finset (PolynomialElimination_2.RelationTerm dep)) : W.M.F :=
  ξ E (Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α => Pi.single α 1)) (G.wt dep (exists_bounded_eliminant_of_invariant_family T) 0)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
