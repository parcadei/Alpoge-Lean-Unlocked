module
public import P.MonicMapSubX_M48354

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

structure FiberLineRelation (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  element_1 : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure AdjoinedPolynomialFamily (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace FiberLineRelation

variable (L : FiberLineRelation κ R)

def map_abelian_variety_points (f : R →+* S) : FiberLineRelation κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  element_1 := f L.element_1
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def one_or_variable_of_coordinate : R[X] := C L.element_1 * (L.π - C L.b)

def exists_geometric_bound_of_generators {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.one_or_variable_of_coordinate

def value_1 {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.exists_geometric_bound_of_generators x) L.D ^ L.wt c

structure PolynomialUnitConditions (n m : ℕ) : Prop where
  generator_polynomial_condition : coeff_eq_one_and_nat_degree_le n L.G
  projection_polynomial_condition : coeff_eq_one_and_nat_degree_le m L.π
  unit : L.ρ * L.element_1 = 1

end FiberLineRelation

namespace AdjoinedPolynomialFamily

variable (t : AdjoinedPolynomialFamily κ N R)

def map_abelian_variety_points (f : R →+* S) : AdjoinedPolynomialFamily κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def exists_sum_mul_of_mem_gen : Set R := (⋃ c, specialization_set (t.χ c)) ∪ ⋃ γ, complex_coeff_set (t.τ γ)

structure MonicRelationCertificate [Fintype κ] (L : FiberLineRelation κ R) (n m : ℕ) : Prop where
  monic : ∀ c, coeff_eq_one_and_nat_degree_le (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.one_or_variable_of_coordinate) * L.num c ^ j *
    C (L.D.comp L.one_or_variable_of_coordinate) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (bivariate_auxiliary_univariate_polynomial n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure PolynomialTraceRealization [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : AdjoinedPolynomialFamily κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end AdjoinedPolynomialFamily

end w_arith.scalar_extension_condition_1
