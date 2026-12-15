import P.HomogeneousGluingBaseChange_M33219
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IrreducibilityBoundsOfStandardGrowth_M12420
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealEstimates
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration polynomial_base
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : RingExtensionWithParameters p W m}
  {β : A →+* B}
def matrix_ideal_condition_4 : Prop := weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], comm_ring_condition p A → RankedValueSpace.BoundedLieFiltration.PairedRepresentationBounds H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ PeriodPairCorrespondence p H μ σ N,
  RingBifiltration H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem matrix_ideal_condition_holds : matrix_ideal_condition_4 := fun _ _ H s => (irreducibility_bounds_of_standard_growth s).projective_point_condition_mono fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : growth_subalgebra.PairedRepresentationBounds H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.log_height_ratio_le),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.log_height_ratio_le), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.mem_of_coordinate_extension i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from growth_subalgebra.coeff_derivative_recurrence i] at this
      rw [growth_subalgebra.coeff_derivative_recurrence]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (valuation_subring_coordinate_criterion fun i j => not_imp_comm.1 ((γ.generated_le_weight_submonoid h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, map_integral_exponent_matrix_1, integral_exponent_matrix, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (dyadic_weighted_fiber_estimate ((γ.product_automorphism_of_fixed_vectors h).1.map j.mapMatrix)).isRegular⟩
end finite_scale_index.period_coordinate_list.PrimeIdealEstimates
