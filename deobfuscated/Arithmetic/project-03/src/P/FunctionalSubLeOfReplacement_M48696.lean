module
public import P.LocalProfilesLeOne_M39036
public import P.DerivationLiftIdentity_M99957
public import P.DerivationCharPowEqZero_M10417

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] [IsAlgClosed k] [Mie_100 k K]

private theorem le_of_mul_le_mul_nonzero {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem le_exp_neg_mul_of_exp_mul_le {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace LocalReductionData
variable {M : LocalReductionData p k K A} {E : α → A} {P : PadicComplexValuation k K} (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates) {φ ψ : M.Lift}
include hx

theorem plane_parametrization_condition.plane_parametrization_of_coordinates (hφ : M.plane_parametrization_condition E P φ)
    (h : P.1 (ψ.compare_local_measure_profiles M.coord - φ.compare_local_measure_profiles M.coord) ≤ WithZero.exp (-(p * relative_derivation_at k M.exists_valuation_adapted_coordinates P))) :
    M.plane_parametrization_condition E P ψ := by
  intro b hb a
  have hd := rat_func_derivation_self_1 hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.reduction_ring_inverse, map_mul, map_inv₀]
    have analytic_polynomial_condition_of_special_linear : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear
  have hD := valuation_deriv_le_of_integral hx P hr
  have hsub := M.lift_comparison_sub_formula hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (relative_derivation_at k M.exists_valuation_adapted_coordinates P) ^ p * WithZero.exp (-(p * relative_derivation_at k M.exists_valuation_adapted_coordinates P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem plane_parametrization_condition.functional_sub_le_of_replacement (hc : M.relative_derivation_value_attainment E P) (hφ : M.plane_parametrization_condition E P φ) (hψ : M.plane_parametrization_condition E P ψ) :
    P.1 (ψ.compare_local_measure_profiles M.coord - φ.compare_local_measure_profiles M.coord) ≤ WithZero.exp (-(p * relative_derivation_at k M.exists_valuation_adapted_coordinates P)) := by
  obtain ⟨z, hz, h_lt_573⟩ := hc
  have hd := rat_func_derivation_self_1 hx
  have h1 := ((local_profiles_le_one.1 hz) φ hφ).2
  have h2 := ((local_profiles_le_one.1 hz) ψ hψ).2
  have hle : P.1 (ψ.compare_local_measure_profiles z - φ.compare_local_measure_profiles z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.lift_comparison_sub_formula hd φ ψ z, map_mul, map_pow, h_lt_573, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (le_exp_neg_mul_of_exp_mul_le hle).trans_eq (mul_one _)

theorem plane_parametrization_condition.plane_parametrization_of_profile_zero (hφ : M.plane_parametrization_condition E P φ) {u : A} (hu : rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u) ≠ 0)
    (h : P.1 (φ.compare_local_measure_profiles u) ≤ P.1 (rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u)) ^ p * WithZero.exp (-(p * relative_derivation_at k M.exists_valuation_adapted_coordinates P)))
    (hψ : ψ.compare_local_measure_profiles u = 0) : M.plane_parametrization_condition E P ψ := by
  refine plane_parametrization_condition.plane_parametrization_of_coordinates hx hφ ?_
  have hd := rat_func_derivation_self_1 hx
  have hsub := M.lift_comparison_sub_formula hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact le_of_mul_le_mul_nonzero hD h

theorem plane_parametrization_condition.plane_parametrization_of_vanishing_1 (hφ : M.plane_parametrization_condition E P φ) {u : A} (hu : u ∈ M.valuation_subalgebra E P)
    (h : P.1 (rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u)) = WithZero.exp (relative_derivation_at k M.exists_valuation_adapted_coordinates P)) (hψ : ψ.compare_local_measure_profiles u = 0) :
    M.plane_parametrization_condition E P ψ := by
  refine plane_parametrization_condition.plane_parametrization_of_profile_zero hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((local_profiles_le_one.1 hu) φ hφ).2

theorem plane_parametrization_condition.frobenius_scaled_sum_le (hc : M.relative_derivation_value_attainment E P) (hφ : M.plane_parametrization_condition E P φ) :
    P.1 (M.exists_valuation_adapted_coordinates ^ (p - 1) + rat_func_derivation k M.exists_valuation_adapted_coordinates (φ.compare_local_measure_profiles M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * relative_derivation_at k M.exists_valuation_adapted_coordinates P) := by
  obtain ⟨z, hz, h_lt_573⟩ := hc
  have hd := rat_func_derivation_self_1 hx
  obtain ⟨h_loc_8439, coordinate_height_bound_one⟩ := (local_profiles_le_one.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red z) + rat_func_derivation k M.exists_valuation_adapted_coordinates (φ.compare_local_measure_profiles z)) ≤
      WithZero.exp (relative_derivation_at k M.exists_valuation_adapted_coordinates P) := by
    refine Valuation.map_add_le _ ?_ (valuation_deriv_le_of_integral hx P coordinate_height_bound_one)
    rw [map_mul, map_pow, h_lt_573]
    exact mul_le_of_le_one_left' (pow_le_one' h_loc_8439 _)
  rw [M.derivation_lift_identity _ hd φ z, map_mul, map_pow, h_lt_573, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (le_exp_neg_mul_of_exp_mul_le hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end LocalReductionData
end w_arith.scalar_extension_condition_1
