import P.ContDiffClmApplyOfContDiff_M85170
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.EventualPrimeDeterminantBound_M01716
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open finite_scale_index.SelfAdjointLieProjection (SplitAdicFrameConditions local_condition_of_mem_1 self_adjoint_lie_projection_map_1 differential_transition_mul frobenius_lifts_congruent witt_lift_of_coordinate_congruence bounded_matrix_comparison_of_odd_prime differential_transform_identity SplitInvariantFrame eq_zero_of_mem_all_ideal_powers)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : transform_compatible n A}
  {Z Z' : complex_coordinate_condition n A}
open MvPowerSeries
variable {ι : Type}
theorem finite_ring_criterion_2 : matrix_ideal_condition_12 := finite_scale_index.RankedValueSpace.universal_family_condition.up ( weighted_basis_bound_of_adic_lifting fun p n _ H μ Λ _ K _ R _ a ok A _ _ ι _ _ _ _ b N x y Γ Γ' P e f e1 e2 => by
  have : ∀ s, (∀ r, coeff s (y true r - y false r) = 0) ∧ ∀ i j, coeff s ((Γ true - Γ false) i j) = 0 := fun s => by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      obtain rfl | s0 := eq_or_ne s 0
      · exact ⟨fun r => (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (RingHom.congr_fun e1 r)), fun i j =>
          (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (congrFun (congrFun e2 i) j))⟩
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 s0
      obtain ⟨d, hd⟩ := map_partial_sum (A := A) i
      have := P.2
      obtain ⟨w, hw⟩ := finite_scale_index.SelfAdjointLieProjection.nat_cast_eq_prime_pow_mul_unit K.hp (mem_span_singleton_self (p : A)) hi
      have bounded_relation_complexity_of_projection : ∀ c, d (C c) = 0 := fun c => MvPowerSeries.ext fun t => by
        classical
        rw [hd, coeff_C]; split_ifs with q <;> simp [q]
      exact con_101 (K.g_of_lefschetz_and_symmetric_operators P) ok P constantCoeff (monomial_ideal s) (coeff s).toAddMonoidHom coefficient_mul_convolution d (hw ▸ (P.1.pow _).mul w.isRegular)
        (fun u => (hd u 0).trans (by simp)) (hd · s) (fun u q t l => by rw [hd, q t l, mul_zero]) (f _).1 (f _).1 ((f _).2 d bounded_relation_complexity_of_projection)
        ((f _).2 d bounded_relation_complexity_of_projection) (equivariant_translation (g' := Γ'.map constantCoeff) (P.1.pow N) (by
          rw [← Matrix.map_mul, e]; ext i j; simp [one_apply, apply_ite constantCoeff])) e1 (fun r t l => (ih t l).1 r)
        fun i j t l => (ih t l).2 i j
  exact ⟨RingHom.ext fun r => sub_eq_zero.1 (MvPowerSeries.ext fun s => (this s).1 r),
    sub_eq_zero.1 (Matrix.ext fun i j => MvPowerSeries.ext fun s => (this s).2 i j)⟩)
end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
