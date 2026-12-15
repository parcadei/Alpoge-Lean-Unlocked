import P.HypersurfaceBoundOfJacobian_M94321
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : BoundedProductRing e) {d j : ℕ} {y : r.O}
theorem finsupp_algebra_criterion_of_automorphic_norm (wt : automorphic_norm_condition_1) : filtered_membership_of_coefficient_not_dvd := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ weighted_polynomial_submodule_of_lattice_pairs r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact generator_mem_piece r 0 s⟩
  exact hypersurface_bound_of_jacobian r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := coefficient_ratio_formula (mem_weight_of_fixed_of_mem_weight wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := bounded_doubled_coordinates r u (mul_mem (tau_pow_mem r (i + a + b) (a + b)) (generator_mem_piece r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.exists_uniform_valuation_bound_of_is_algebraic.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (tau_pow_mem r _ a) w⁻¹.1.2) (generator_mem_piece r _ _)⟩⟩
end finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
