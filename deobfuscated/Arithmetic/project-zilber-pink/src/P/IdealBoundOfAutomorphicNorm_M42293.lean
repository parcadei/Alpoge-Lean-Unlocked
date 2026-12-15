import P.CoordinateConditionComp_M90245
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
theorem ideal_bound_of_automorphic_norm (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (wt : automorphic_norm_condition_1) : matrix_ideal_condition := fun _ => ⟨2, two_pos, fun p e _ p2 r => ⟨mono r, generator_mem_piece r, fun _ => exists_preimage_of_mem_degree_zero r zero_free_polydisc_iff_ring_bifiltration, fun d j l => by
  have := prime_quotient_substitution_relations r
  haveI := Fact.mk e.v.hp.1
  obtain ⟨k, rfl⟩ : ∃ k, d = j + k := ⟨d - j, by omega⟩
  let u : r.A (j + k) := ⟨_, eval_det_mul_det_mem r _⟩
  let τ : r.A (j + k) := ⟨r.τ.1, pow_one r.τ.1 ▸ tau_pow_mem r _ 1⟩
  have a : u * τ ^ (j + k) = p := Subtype.ext (up r _)
  have p0 : (p : r.A (j + k)) ≠ 0 := fun z => r.matrix_bound_of_embedding_weights.1.1.ne_zero (congrArg Subtype.val z)
  have : ∀ n : ℕ, ∃ q, (n + 1).factorial • q = (u * τ ^ k) ^ n ∧ u ^ (n - n / 2) ∣ q := fun n => by
    obtain ⟨v, m, c, w⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n + 1).factorial_ne_zero p e.v.hp.1.ne_one
    have b := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := n + 1) n.succ_ne_zero
    have b' := Nat.mul_le_mul (show 2 ≤ p - 1 by omega) ((padicValNat_dvd_iff_le (n + 1).factorial_ne_zero).1 ⟨m, w⟩)
    obtain ⟨s, rfl⟩ : ∃ s, n = v + (v + s) := ⟨n - 2 * v, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = j + k' := ⟨k - j, by omega⟩
    obtain ⟨z, hz⟩ := (nat_cast_unit_of_prime_not_dvd (isa_101 r _) e.v.hp.1 ⟨_, a.symm⟩ c).exists_right_inv
    refine ⟨u ^ (v + s) * (z * τ ^ (k' * v + (j + k') * s)), ?_, (pow_dvd_pow u (by omega)).mul_right _⟩
    rw [w, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, ← a]
    linear_combination (u * τ ^ (j + k')) ^ (v + (v + s)) * hz
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using this
  refine ⟨u, u * τ ^ k, rfl, eval_det_shift_mul_pow r j k, ⟨.of_ne_zero p0, .of_ne_zero fun z => p0 (by rw [← a, pow_add, mul_left_comm, z, mul_zero]),
    isa_101 r _, Ideal.mem_span_singleton.2 ⟨_, a.symm⟩, Ideal.mem_span_singleton.2 ⟨_, rfl⟩, q, bracket_quadratic_form_le, fun n => Ideal.mem_span_singleton.2
      ((dvd_pow_self u (by omega)).trans (definable_formula_exists_arrays _)), fun s => Filter.eventually_atTop.2 ⟨2 * s, fun n b => ?_⟩⟩, exists_integral_matrix_evaluation r zero_free_polydisc_iff_ring_bifiltration wt, coefficient_property_of_finite_expansion r zero_free_polydisc_iff_ring_bifiltration wt⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow u (by omega)).trans (definable_formula_exists_arrays n)⟩⟩
end finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
