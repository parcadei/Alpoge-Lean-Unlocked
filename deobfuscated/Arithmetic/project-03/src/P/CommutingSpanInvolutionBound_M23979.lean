import P.WittCoordinateLift_M77920
import P.ExistsUniformTraceBound_M06476
import P.PrimeQuotientSubstitutionRelations_M39144

open int_106 PairedCoreHypotheses Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev commuting_span_involution_bound (A : Eff_100.Abe_100 K) : Abe_100 K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : Eff_100.Abe_100 K} {l r : ℕ} [Fact l.Prime]
end finite_place_sum.ControlledFiberMap

end
