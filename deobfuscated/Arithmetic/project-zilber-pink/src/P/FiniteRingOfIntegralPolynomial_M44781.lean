import P.MatrixBoundsOfEntrywiseApprox_M07585
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.BoundedCoeffFamilyTransfer_M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses SmoothCoordinateFrame)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {M L L' : ℕ} {α : transform_compatible D.n ℚ} {κ : transform_compatible D.n (EventuallyRingHom p)}
  {y : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}
theorem finite_ring_of_integral_polynomial (f670928 : mv_polynomial_integrality_condition_1) : valued_polynomial_valuation_comparison := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( prime_reduction_of_matrix_case fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (eq_zero_of_forall_pow_dvd pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ coordinate_values Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := exists_preimage_of_decomposition h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, coordinate_action_cross_mul g o o' u (matrix_action_eq_arithmetic_action γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := parity_system_evaluation_compatibility f670928 h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, matrix_congruent_at_level (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => eq_zero_of_forall_pow_dvd pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ coordinate_values Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := exists_preimage_of_decomposition h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ coordinate_values y E E' o (matrix_action_eq_arithmetic_action γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (mul_right_cancel_of_evaluation o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (conjugate_period_lattice_trans (is_symm_congr t) (lift_congruent_one g' prod_vars_is_homogeneous)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim)
end finite_scale_index.period_coordinate_list
