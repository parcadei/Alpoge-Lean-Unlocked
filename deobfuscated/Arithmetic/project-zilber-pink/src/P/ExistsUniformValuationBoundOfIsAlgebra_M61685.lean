import P.BlockDiagonalAdjoint_M76958
import P.ExistsUniformValuationBoundOfIsAlgebra_M38006

set_option autoImplicit false
namespace PolynomialMethods.U
open finite_scale_index

theorem exists_uniform_valuation_bound_of_is_algebraic : auxiliary_coefficient_polynomial := fun D j => by
  obtain ⟨E, e, h⟩ := ProjectivePolynomial.exists_uniform_valuation_bound_of_is_algebraic D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem theta_image_and_ideal_locus (ch : N.analytic_matrix_condition_17) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) : combined_theta_image_and_orbit_condition :=
  fun _ _ _ _ C h => ProjectivePolynomial.theta_image_and_ideal_locus ch cn lv dvd_rfl base homogeneous_pullback_vanishing dq three_pos C h

end PolynomialMethods.U
