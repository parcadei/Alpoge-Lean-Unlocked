import P.Core_M97261
import P.ParameterIdentities_M80337
import P.ExistsUniformTraceBound_M06476
import P.ExistsSubquotientOrderHom_M74613
import P.WittCoordinateLift_M82723

namespace ChainMatrixConditions.W.eval_optional_coordinate

open int_106 PairedCoreHypotheses Filter
variable {K : Equ_100} {M X : Type} [AddCommGroup M] {F : Set Alg_100} {U V : Subgroup (compatible_group_actions K)} {S : Finset Alg_100}
  {g g' h h' : compatible_group_actions K}

theorem finite_galois_orbit (z : Alg_100) : (Set.range fun g : compatible_group_actions K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite Alg_100).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : Alg_100 →+* Alg_100).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end ChainMatrixConditions.W.eval_optional_coordinate
