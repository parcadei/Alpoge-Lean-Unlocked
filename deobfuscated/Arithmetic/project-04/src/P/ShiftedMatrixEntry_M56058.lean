import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.BoundedCoefficientFamily_M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def legendre_curve (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def definable_relation_of_terms (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section h_arg_8017

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 mixed_anticommutator_eq_scaled_delta : L) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O)

def is_term_eval : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨mixed_anticommutator_eq_scaled_delta, hy⟩]

def matrix_tuple_value : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy))

instance matrix_tuple_value.is_prime_of_regular_denominator : (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).IsPrime := RingHom.ker_isPrime _

def weighted_polynomial_submodule_of_lattice_pairs : Type := Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)

instance weighted_polynomial_submodule_of_lattice_pairs.ring_element_pair_comm_ring : CommRing (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))

instance weighted_polynomial_submodule_of_lattice_pairs.weighted_submodule_polynomial_algebra : Algebra (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))

instance weighted_polynomial_submodule_of_lattice_pairs.weighted_submodule_scalar_algebra : Algebra O (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))

instance weighted_polynomial_submodule_of_lattice_pairs.is_localization_of_adjoin_lift : IsLocalization (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
  inferInstanceAs (IsLocalization (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl
    (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))

def scaling_eq_zero_of_mul_vec_eq_zero : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* O :=
  IsLocalization.lift (M := (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl) (g := is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def weighted_polynomial_element : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy := algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (MvPolynomial.X 0)

def shi_101 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy := algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (MvPolynomial.X 1)

def legendre_parameter : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy :=
  weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 2 * Ring.inverse (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))

def transform_weighted_polynomial (u : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy := (derivative (definable_relation_of_terms (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).eval u

noncomputable def weighted_polynomial_pairs : ℕ → weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy × weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy
  | 0 => (0, 0)
  | 1 => (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy, shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
  | 2 =>
    let ℓ := transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    ((legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) ℓ,
      (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addY (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) ℓ)
  | n + 3 =>
    let q := weighted_polynomial_pairs (n + 2)
    let ℓ := (q.2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (q.1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    ((legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX q.1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) ℓ,
      (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addY q.1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) q.2 ℓ)

def weighted_polynomial_element_1 (N : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy := (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (N - 1)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy

def five_weighted_elements (N : ℕ) : Fin 5 → weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy :=
  let l := legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy
  let x := fun i => (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1
  let a2 := -(1 + l)
  let variable_degree_and_coeff_le := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (definable_relation_of_terms l).eval (x i) + x i * transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (x i))
  let n : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy := N
  let p := (a2 * Ring.inverse 3 - variable_degree_and_coeff_le) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end h_arg_8017

def valuation_subring_power_condition {L : Type} [Field L] (O : ValuationSubring L) (analytic_at_of_local_condition : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation analytic_at_of_local_condition = 1 ∧
    O.valuation (1 - analytic_at_of_local_condition) = 1

def integral_derivation_condition_2 {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev to_laurent_series {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def weierstrass_integrality_condition_2 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta : L)
    (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N → valuation_subring_power_condition O analytic_at_of_local_condition N →
      ∃ (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) ∧
        IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) ∧
        ((scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) : O) : L) = analytic_at_of_local_condition ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))
              (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)))
            (hi : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1)
              (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def weierstrass_reduction_property : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta : L)
    (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N → valuation_subring_power_condition O analytic_at_of_local_condition N →
      ∀ (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O),
        ∃ d : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), integral_derivation_condition_2 (O := O) d ∧
          d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy ∧
          d (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) ∧
          d (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 = 2 * (i : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).2 ∧
            d (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).2 = (i : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) * transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1) ∧
          scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 ∧
          ((scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)) : O) : L) = -2 * (N : L) * mixed_anticommutator_eq_scaled_delta ∧
          IsUnit (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)))

open Classical in
def integral_derivation_at_torsion_point : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta : L)
    (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N → valuation_subring_power_condition O analytic_at_of_local_condition N →
      ∀ (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O),
        (∃ ana_102 : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), integral_derivation_condition_2 (O := O) ana_102 ∧
          ana_102 (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1 ∧ ana_102 (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0) ∧
        ∀ ana_102 : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), integral_derivation_condition_2 (O := O) ana_102 →
          ana_102 (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1 → ana_102 (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 →
            let Φ := residue_matrix_condition_6.G.derivation_taylor_series ana_102 ((algebraMap O L).comp (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy))
            Φ (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 ∧
            Φ (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = PowerSeries.C analytic_at_of_local_condition + PowerSeries.X ∧
            ∃ hT : (MarkedLabel (to_laurent_series (Φ (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)))).toAffine.Nonsingular
                (to_laurent_series (Φ (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))) (to_laurent_series (Φ (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, to_laurent_series (Φ (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i)) =
                has_deriv_at_matrix_subst (to_laurent_series (Φ (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def nondegenerate_matrix_conditions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta l' h_arg_12999 h_arg_7165 : F) (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta)
    (h' : (MarkedLabel l').toAffine.Nonsingular h_arg_12999 h_arg_7165),
    5 ≤ N → addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N → addOrderOf (Point.some h_arg_12999 h_arg_7165 h') = N →
    Core.finite_place_absolute_value w (2 * (N : F)) = 1 → Core.finite_place_absolute_value w 3 = 1 → Core.finite_place_absolute_value w (k.factorial : F) = 1 →
    Core.finite_place_absolute_value w analytic_at_of_local_condition = 1 → Core.finite_place_absolute_value w (1 - analytic_at_of_local_condition) = 1 → Core.finite_place_absolute_value w l' = 1 → Core.finite_place_absolute_value w (1 - l') = 1 →
    Core.finite_place_absolute_value w (h_arg_12999 - x1) < 1 → Core.finite_place_absolute_value w (h_arg_7165 - mixed_anticommutator_eq_scaled_delta) < 1 → l' ≠ analytic_at_of_local_condition →
      Core.local_taylor_congruence w (has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)))
        (has_deriv_at_matrix_subst l' (AddSubgroup.zmultiples (Point.some h_arg_12999 h_arg_7165 h'))) k

def period_coordinate_list : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta : F)
    (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta),
    analytic_at_of_local_condition ≠ 0 → analytic_at_of_local_condition ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N →
      Core.IntegralMatrixWitness (has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h))) M → N ≤ 16 * M ^ 9

end

end residue_matrix_condition_6.L
