import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def degree_bound_transform (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def projective_auxiliary_polynomial (M : ProjectiveImageCriterion K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * degree_bound_transform A - degree_bound_transform M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def transform_bivariate_polynomial_1 (M : ProjectiveImageCriterion K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (projective_auxiliary_polynomial M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def projective_polynomial_transform (M : ProjectiveImageCriterion K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  transform_bivariate_polynomial_1 M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end ExplicitBounds_1.NumberFieldPlaces_1
