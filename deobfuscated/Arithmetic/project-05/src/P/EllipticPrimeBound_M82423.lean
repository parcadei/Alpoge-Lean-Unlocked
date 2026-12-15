module

public import P.PrimeTorsionCondition_M61903

@[expose] public section

namespace Corollaries_1

private lemma weierstrass_invariant_scale (A B u : ℤ) :
    weierstrass_invariant (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrass_invariant A B := by
  unfold weierstrass_invariant
  ring

theorem elliptic_prime_bound : weierstrass_level_of_prime_threshold := by
  intro N h_loc_8485 h_loc_9872 h_loc_17475 A B hD P hP
  obtain ⟨A', B', u, hu, h_arg_9201, rfl, rfl⟩ := h_loc_9872 A B hD
  have hD' : weierstrass_invariant A' B' ≠ 0 := by
    intro h
    apply hD
    rw [weierstrass_invariant_scale, h, mul_zero]
  obtain ⟨e⟩ := h_loc_8485 A' B' u hu hD'
  have h_loc_5865 : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have filtered_interpolant : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, h_loc_5865]
    exact addOrderOf_pos_iff.mpr hP
  rw [← h_loc_5865]
  exact h_loc_17475 A' B' hD' h_arg_9201 (e.symm P) filtered_interpolant

end Corollaries_1
