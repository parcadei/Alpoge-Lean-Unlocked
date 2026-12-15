import P.Core_M92971
import P.PowMulMemOfSpanMulLe_M14676
set_option autoImplicit false
open IntermediateField E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace FieldCoordinates_2

namespace AckermannBounds_2
theorem iterate_le_succ_level (m n x : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (n + x) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', show n + 1 + x = n + x + 1 by omega, ack_succ_succ]
    exact ack_mono_right _ ih
theorem exists_rescaled_parameter_bounds (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]; omega
theorem exists_ring_maps_with_nilpotent_images (k x : ℕ) : ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images k x ≤ (ack 3)^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', ArithmeticPolynomials_5.refinement_succ_eq_mul]; exact (exists_rescaled_parameter_bounds _).trans (ack_mono_right _ ih)
theorem polynomial_expression_bound_map_of_monomials (x : ℕ) : 70000 * x + 70000 ≤ (ack 3)^[20] x := by
  have h : ∀ k, 2 ^ k * (x + 1) ≤ (ack 3)^[k] x + 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ack_mono_left ((ack 3)^[k] x) (show 2 ≤ 3 by omega)
      simp only [ack_two] at a
      rw [Function.iterate_succ_apply', pow_succ, mul_right_comm]; omega
  have := h 20
  omega
theorem prime_specialization_of_uniformizer (j x : ℕ) : A j x ≤ ack (j + 4) (70000 * x + 70000) := by
  induction j generalizing x with
  | zero => rw [mem_zero_part_iff_eventually_killed, ArithmeticPolynomials_5.T]; exact (exists_ring_maps_with_nilpotent_images _ _).trans ((iterate_le_succ_level 3 _ _).trans (ack_mono_right _ (by omega)))
  | succ j ih =>
    have s : ∀ y, A j y ≤ (ack (j + 4))^[21] y := fun y => by
      rw [Function.iterate_succ_apply']
      exact (ih y).trans (ack_mono_right _ ((polynomial_expression_bound_map_of_monomials y).trans
        (Monotone.iterate_le_of_le (ack_mono_right 3) (fun z => ack_mono_left z (by omega)) 20 y)))
    have t := Monotone.iterate_le_of_le (valuation_bound_mono_3 j) s (x + 99) x
    rw [← Function.iterate_mul] at t
    rw [iterate_bound_succ_1]
    exact t.trans ((iterate_le_succ_level _ _ _).trans (ack_mono_right _ (by omega)))
theorem exists_auxiliary_scale (y : ℕ) : 70000 * (y + 1) + 70000 ≤ ack 5 y ∨ y = 0 := by
  rcases y with _ | y
  · exact .inr rfl
  refine .inl ((polynomial_expression_bound_map_of_monomials _).trans ((iterate_le_succ_level 3 _ _).trans ?_))
  rw [ack_succ_succ 4 y]
  refine ack_mono_right _ ?_
  have h : ∀ z, 22 + z ≤ ack 5 z := fun z => by
    induction z with
    | zero =>
      have a : ack 5 0 = ack 3 (ack 3 1) := by rw [ack_succ_zero, ack_succ_succ, ack_succ_zero]
      rw [a, ack_three 1, ack_three]; norm_num
    | succ z ih => have := ack_strictMono_right 5 (show z < z + 1 by omega); omega
  have : 22 + y ≤ ack (4 + 1) y := h y
  omega
end AckermannBounds_2
theorem intermediate_field_polynomial_estimate_4 : intermediate_field_condition_50 := by
  refine ⟨fun _ _ _ _ => generated_subring_le, fun j x => small_index_estimate j, fun j _ _ _ => iterate_le_succ_level j, fun j x h => (AckermannBounds_2.prime_specialization_of_uniformizer j x).trans ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [ack_succ_succ (j + 4) y]
  exact ack_mono_right _ (((AckermannBounds_2.exists_auxiliary_scale y).resolve_right (by omega)).trans (ack_mono_left y (by omega)))
end FieldCoordinates_2
