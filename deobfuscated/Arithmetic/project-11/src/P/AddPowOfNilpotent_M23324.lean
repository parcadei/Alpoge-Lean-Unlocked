import P.AdjointComponentWeight_M42929
import P.PrimeRingCriterion_M76977

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1

theorem add_pow_of_nilpotent {A : Type*} [CommRing A] (T V : A) {r m : ℕ}
    (hV : V ^ (m + 1) = 0) (h_loc_16964 : m ≤ r) :
    (T + V) ^ r = T ^ (r - m) * ∑ i ∈ Finset.range (m + 1),
        (r.choose i : A) * T ^ (m - i) * V ^ i := by
  rw [add_comm T V, add_pow]
  have hr : r + 1 = (m + 1) + (r - m) := by omega
  rw [hr, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (r - m), V ^ (m + 1 + x) * T ^ (r - (m + 1 + x)) *
      ((r.choose (m + 1 + x) : ℕ) : A) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [pow_add, hV]
    ring
  rw [h2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hT : T ^ (r - i) = T ^ (r - m) * T ^ (m - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hT]
  ring

theorem pairing_degree_condition_holds : pairing_degree_condition := by
  intro p _ S _ _ r m h_loc_16964 u j hj
  have wed_100 : (u - WittVector.teichmuller p (u.coeff 0)).coeff 0 = 0 := sub_teichmuller_coeff_zero u
  have hvm : WittVector.truncate (m + 1) ((u - WittVector.teichmuller p
      (u.coeff 0)) ^ (m + 1)) = 0 :=
    (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate (m + 1) _).mpr
      (fun i hi => pow_coeff_eq_zero_of_lt_1 wed_100 hi))
  rw [map_pow] at hvm
  have key : WittVector.truncate (m + 1) (u ^ r) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          (u.coeff 0) ^ (r - m) * witt_vector_transform_1 p r m u) := by
    rw [show u ^ r = (WittVector.teichmuller p (u.coeff 0) +
        (u - WittVector.teichmuller p (u.coeff 0))) ^ r by
      ring]
    rw [map_pow, map_add, add_pow_of_nilpotent _ _ hvm h_loc_16964, witt_vector_transform_1]
    simp only [map_mul, map_pow, map_sum, map_natCast]
  have h2 := congrArg (fun z : TruncatedWittVector p (m + 1) S =>
      z.coeff ⟨j, Nat.lt_succ_of_le hj⟩) key
  simpa only [WittVector.coeff_truncate] using h2

end ExplicitBounds_1.EffectiveSubspace_1
