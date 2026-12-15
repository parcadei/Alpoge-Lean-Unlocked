import P.WittPolynomialWitness_M39600

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial Ari_102.Pri_101.PolynomialElimination_2

def triple_index_map : Fin 3 → Fin 5 := ![0, 1, 2]

def five_variable_relation_term (l : Fin 5) (j : Fin 2) : RelationTerm five_variable_exponents := ⟨(l, (j : ℕ)), j.isLt⟩

def five_variable_algebra_hom (K : Type) [CommRing K] : polynomial_algebra K →ₐ[K] Pol_101 K five_variable_exponents :=
  MvPolynomial.rename fun v => five_variable_relation_term (triple_index_map v.1) v.2

def witt_coordinate_array_2 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (triple_index_map v.1)).coeff v.2

def witt_coordinate_pair (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (Pol_101 K five_variable_exponents) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (exists_universal_support_polynomial p five_variable_exponents K)
    (auxiliary_polynomial_pair G m0 q)

def witt_polynomial_component_1 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : polynomial_algebra K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K)
    (flatten_trivariate G)).coeff i

end ExplicitBounds_1.Curves_1
