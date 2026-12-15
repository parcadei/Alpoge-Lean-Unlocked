import P.GeneratedFunctionAlgebra_M18246
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsBoundAfterMatrixMap_M37746

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.IntegralPolynomialExtensions_1
open Matrix finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.growth_subalgebra finite_scale_index.L
open finite_scale_index.Lie (ProductFieldAutomorphism)

theorem exists_multiple_of_eigenvalue_mem (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : Std H) : ∃ f : transform_compatible n ℂ → Fin n → Fin n,
    ∀ g g', ProductFieldAutomorphism H.L g → ProductFieldAutomorphism H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := norm_lt_one_of_trace_bounds n l H σ
  obtain ⟨c1, -, h1⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c2, h2⟩ := exists_parametrization_ker_eq_prime (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : transform_compatible n ℂ, ∃ f : Fin n → Fin n, ProductFieldAutomorphism H.L g → ∃ (w : binary_lie_comparison_property.complex_vector_locus l) (s s' : transform_compatible n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      Com_101 H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (ProductFieldAutomorphism H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, tez_100, s, s', s1, s2⟩ := γ.exists_generic_factorization δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using tez_100.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.ext_on_weights fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := Com_101.lift_unique_of_jacobian δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, evr_100, blm_100, -⟩ := γ.exists_right_inverse_mem r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r evr_100)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, blm_100])] at this
theorem prime_bound_of_trace_bounds (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) : prime_counting_condition_4 := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := exists_multiple_of_eigenvalue_mem norm_lt_one_of_trace_bounds σ
  obtain ⟨_, -, nb, -⟩ := norm_lt_one_of_trace_bounds n l H σ
  refine ⟨(n ^ n).factorial, NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero b (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i, ProductFieldAutomorphism H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ assemble_one_eq_one) fun i a => (pow_succ g i).symm ▸ SurjectiveParabolicLieEndomorphism.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (exists_uniform_valuation_bound_of_is_algebraic _) (exists_uniform_valuation_bound_of_is_algebraic _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (exists_uniform_valuation_bound_of_is_algebraic i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end PolynomialMethods.ArithmeticPolynomial_4.IntegralPolynomialExtensions_1
