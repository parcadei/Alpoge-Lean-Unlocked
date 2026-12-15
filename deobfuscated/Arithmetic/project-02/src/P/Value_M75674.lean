module
public import P.PolynomialConditionOfPrimeLift_M81872
public import P.PolynomialFamilyTransform_M80980

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def prime_polynomial_transform (G Q : (prime_poly_ring p R)[X][Y]) : R[X][Y] :=
  derivative (polynomial_condition_of_prime_lift G) ^ p * reduce_bivariate Q - derivative (polynomial_condition_of_prime_lift Q) ^ p * reduce_bivariate G

def rational_substitution_poly (G num den : (prime_poly_ring p R)[X][Y]) : R[X][Y] :=
  prime_polynomial_transform G num * polynomial_condition_of_prime_lift den ^ p - prime_polynomial_transform G den * polynomial_condition_of_prime_lift num ^ p

variable (p R) in
structure BivariateFractionData where
  G : (prime_poly_ring p R)[X][Y]
  num : (prime_poly_ring p R)[X][Y]
  den : (prime_poly_ring p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace BivariateFractionData

def map_cell_measure (D : BivariateFractionData p R) (f : R →+* S) : BivariateFractionData p S where
  G := map_bivariate_prime_poly f D.G
  num := map_bivariate_prime_poly f D.num
  den := map_bivariate_prime_poly f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def exists_cleared_numerator (D : BivariateFractionData p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * rational_substitution_poly D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def value_1 (D : BivariateFractionData p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.exists_cleared_numerator B r * derivative (polynomial_condition_of_prime_lift D.G)) %ₘ polynomial_condition_of_prime_lift D.G).coeff ((polynomial_condition_of_prime_lift D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end BivariateFractionData

theorem map_bivariate_combination (f : R →+* S) (G Q : (prime_poly_ring p R)[X][Y]) :
    prime_polynomial_transform (map_bivariate_prime_poly f G) (map_bivariate_prime_poly f Q) = (prime_polynomial_transform G Q).map (mapRingHom f) := by
  simp only [prime_polynomial_transform, lift_bivariate_map, map_bivariate_transform, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem map_rational_substitution_poly (f : R →+* S) (G num den : (prime_poly_ring p R)[X][Y]) :
    rational_substitution_poly (map_bivariate_prime_poly f G) (map_bivariate_prime_poly f num) (map_bivariate_prime_poly f den) = (rational_substitution_poly G num den).map (mapRingHom f) := by
  simp only [rational_substitution_poly, map_bivariate_combination, lift_bivariate_map, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem BivariateFractionData.map_bivariate_value [Nontrivial S] (D : BivariateFractionData p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.value_1 B r) = (D.map_cell_measure f).value_1 (B.map (mapRingHom f)) r := by
  have hnum : (D.map_cell_measure f).exists_cleared_numerator (B.map (mapRingHom f)) r = (D.exists_cleared_numerator B r).map (mapRingHom f) := by
    simp only [BivariateFractionData.exists_cleared_numerator, BivariateFractionData.map_cell_measure, map_rational_substitution_poly, Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have h_mem_2016 : polynomial_condition_of_prime_lift (D.map_cell_measure f).G = (polynomial_condition_of_prime_lift D.G).map (mapRingHom f) := lift_bivariate_map f D.G
  have h_measurable_43 : (polynomial_condition_of_prime_lift D.G).Monic := monic_prime_lift hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [BivariateFractionData.value_1, hnum, h_mem_2016, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ h_measurable_43, coeff_map, h_measurable_43.natDegree_map]
  simp only [BivariateFractionData.map_cell_measure, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end w_arith.scalar_extension_condition_1
