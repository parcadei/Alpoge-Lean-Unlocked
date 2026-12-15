module
public import P.FinitePrimeConditionOfWeierstrass_M83014

public section

namespace Corollaries_1

private lemma weierstrass_invariant_scale_1 (A B u : ℤ) :
    weierstrass_invariant (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrass_invariant A B := by
  unfold weierstrass_invariant
  ring

theorem weierstrass_polynomial_theorem : weierstrass_polynomial_of_coordinate_conditions := by
  intro h_loc_8485 h_loc_9872 h_loc_17475
  obtain ⟨N, hN⟩ := h_loc_17475
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, h_arg_9201, rfl, rfl⟩ := h_loc_9872 A B hD
  have hD' : weierstrass_invariant A' B' ≠ 0 := by
    intro h
    apply hD
    rw [weierstrass_invariant_scale_1, h, mul_zero]
  obtain ⟨e⟩ := h_loc_8485 A' B' u hu hD'
  have h_loc_5865 := e.symm.addOrderOf_eq P
  rw [← h_loc_5865]
  exact hN A' B' hD' h_arg_9201 _ (addOrderOf_pos_iff.mp (h_loc_5865 ▸ hP.addOrderOf_pos))

end Corollaries_1
