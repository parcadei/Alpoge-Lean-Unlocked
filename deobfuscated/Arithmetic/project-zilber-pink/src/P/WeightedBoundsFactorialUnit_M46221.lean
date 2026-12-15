import P.NormKroneckerEqMul_M64944
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsFieldWithFactorialUnit_M88483
import P.IdealRepresentationCondition_M79009
import P.WeightedBoundsLocalValuation_M81019
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing
variable {Λ : IntegralLieBracketBasis l} {ν μ : Fin l → ℤ}
theorem Std.weighted_bounds_factorial_unit (σ : Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → SeparatedWeightHypotheses H R ∧ SeparatedWeightBounds H R ∧ ConvexEquivariantParametrization H R ∧ ModularBranchData H R :=
  PolynomialMethods.ArithmeticPolynomial_4.exi_101 1 σ.exists_factorial_unit_bound fun _ => PolynomialMethods.ArithmeticPolynomial_4.weighted_basis_extension_bound σ.exists_factorial_unit_bound (PolynomialMethods.growth_subalgebra.exists_separated_modular_data σ)
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : RegularPrimeEndomorphism p φ)
include w
end
theorem period_coordinate_finset_bound (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : period_coordinate_list.exists_unique_period_pair_representative := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.weighted_bounds_factorial_unit
  refine (LocalUnitEstimates.weighted_bounds_local_valuation exists_bounded_degree_coefficients s c).projective_point_condition_mono fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := regular_prime_endomorphism exists_bounded_degree_coefficients e
  have γ := (hc e.W (w.exists_adjoin_coeffs_of_valuation_cover (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 mem_subfield_of_algebraic_sequence => ?_, exists_theta_addition_numerator ⟨fun x x' => ∃ g : transform_compatible e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      period_coordinate_list.integral_exponent_matrix p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z map_zeta_ratio_inv_action y determinant_product_equations_of_fintype using fun a b => w.admissible_ray_of_local_bounds (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.valuation_ring_endomorphism a b - g a b)
    obtain ⟨g', -, -, lift_compatibility_of_intertwining⟩ := γ.exists_right_inverse_mem g1
    have norm_sq_mul_pow_le_sum_of_squares : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.exists_uniformization_lattice.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * period_coordinate_list.integral_exponent_matrix p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [period_coordinate_list.integral_exponent_matrix, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, wed_100⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (period_coordinate_list.integral_exponent_matrix p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.exists_residue_specialization.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (norm_sq_mul_pow_le_sum_of_squares k)).1, fun k => (abs_le.1 (norm_sq_mul_pow_le_sum_of_squares k)).2⟩, fun a b => ⟨z a b, map_zeta_ratio_inv_action a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [wed_100, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', lift_compatibility_of_intertwining, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (determinant_product_equations_of_fintype a b)))
  exact co e.W (.id _) e.valuation_ring_endomorphism N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (mem_subfield_of_algebraic_sequence a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)
end finite_scale_index.growth_subalgebra
