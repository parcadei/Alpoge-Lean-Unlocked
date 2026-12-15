module

public import P.AdjointRelationOfTraceSqEq_M13756
public import Mathlib.RingTheory.WittVector.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102

abbrev witt_vector_ring (p : ℕ) [Fact p.Prime] : Type := WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)

end ExtendedRiemannHypothesis_1.PrimeReduction_3
