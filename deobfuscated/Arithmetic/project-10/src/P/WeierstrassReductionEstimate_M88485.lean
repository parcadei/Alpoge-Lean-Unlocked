module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

open Classical in
theorem weierstrass_reduction_estimate : weierstrass_prime_estimate_3 := by
  intro log_height_add_le_of_finrank_le p _ W _
  have neg_mem (P) (hP : P ∈ nonsingularPoints_1 W) : -P ∈ nonsingularPoints_1 W := by
    by_contra h
    exact log_height_add_le_of_finrank_le p W (-P) P h hP (by simpa using zero_mem_nonsingular_points W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := nonsingularPoints_1 W
      zero_mem' := zero_mem_nonsingular_points W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact log_height_add_le_of_finrank_le p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end Corollaries_1
