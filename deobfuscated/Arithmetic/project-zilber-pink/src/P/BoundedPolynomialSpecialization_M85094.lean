import P.PowerSeriesEvaluationCondition_M24435
import P.DistLeOfRareResidueError_M20503
import P.IsIntegralOfPrimeLocalTests_M41795

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.NormalizedWeightCoordinates
open MvPolynomial
theorem integral_degree_bound_of_field (k : Type) [Field k] : field_integral_degree_bound_condition k 16 (ack 4)^[3] := fun _ _ _ _ _ _ M l h1 h2 h3 x z => Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((lattice_hermite_polynomial.hb_le_iterate_two_pow _ _ _ le_rfl l).trans (norm_word_sum_le h1))) ((lattice_hermite_polynomial.mem_span_bounded_linear_family h1 (lattice_hermite_polynomial.regular_function_field_of_card_le_1 h2 M) h3).1 x z)
theorem bounded_polynomial_specialization {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {R b : ℕ} [Field L] [Algebra (MvPolynomial σ k) L] (η : L)
    (q : Polynomial (MvPolynomial σ k)) (r1 : 16 ≤ R) (r2 : Fintype.card σ ≤ R) (i : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (m : q.Monic) (ir : Irreducible q) (add_le_mul_add_div : q.natDegree ≤ R) (mul_pow_add_sq_le : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0)
    (e : (ack 5)^[7] R ≤ b) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ b} := Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((representation_row_bound (m := 1) (c := 3) (fun _ => le_rfl) (by omega)).trans e))
  (polynomial_coefficient_degree_bound (integral_degree_bound_of_field k) η q r1 r2 i m ir add_le_mul_add_div mul_pow_add_sq_le z g hg)
theorem norm : uniform_polynomial_bound_2 := fun _ _ _ _ _ R η q b r2 i m ir add_le_mul_add_div mul_pow_add_sq_le z => bounded_polynomial_specialization η q (le_trans (by norm_num) b) r2 i m ir add_le_mul_add_div mul_pow_add_sq_le z
  (((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y (by omega : 5 ≤ 6)) 7 R).trans
    (Function.monotone_iterate_of_id_le (f := ack 6) (fun n => (lt_ack_right 6 n).le) (by omega : 7 ≤ 9) R))

end PolynomialMethods.K.NormalizedWeightCoordinates
