import P.PolynomialBoundTransform_M43338
import P.ShiftedCommutatorSandwichEqZero_M67629

noncomputable section
namespace w_arith.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def bivariate_polynomial_bounds (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def house_transform_le_1 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def bivariate_polynomial_transform (G u : R[X][X]) : R[X][X] := derivative G * house_transform_le_1 u - house_transform_le_1 G * derivative u

def to_iterated_polynomial (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def decode_bidegree (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def bivariate_monomial (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def projective_coefficient (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def bivariate_polynomial_transform_6 (G u : R[X][X]) : R[X][X] := derivative G * bivariate_polynomial_transform G u - u * bivariate_polynomial_transform G (derivative G)

def polynomial_coefficient_bound_5 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def degree_growth_bound_7 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def bivariate_coefficient_matrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (polynomial_coefficient_bound_5 a N)) R := fun o c =>
  projective_coefficient (Fin.addCases (motive := fun _ => R[X][X]) (fun eventually_one_le_weighted_norm_sq => bivariate_polynomial_transform_6 G (bivariate_monomial (decode_bidegree (N - 1) (a * N) eventually_one_le_weighted_norm_sq)))
    (fun bounded_weighted_family_estimate => -(G * bivariate_monomial (decode_bidegree (2 * N) (2 * a * N) bounded_weighted_family_estimate))) c) (decode_bidegree (3 * N) (3 * a * N) o)

def bivariate_coefficient_matrix_1 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (degree_growth_bound_7 a N)) R := fun o c =>
  projective_coefficient (Fin.addCases (motive := fun _ => R[X][X]) (fun complex_of_rooted_direction_system => bivariate_monomial (decode_bidegree (N - 1) (a * N) complex_of_rooted_direction_system) * G)
    (fun exists_residue_unit_generator => bivariate_monomial (decode_bidegree (N - 1) (a * N) exists_residue_unit_generator) * derivative G) c) (decode_bidegree (2 * N) (2 * a * N) o)
end Ring

def polynomial_triple_relation {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * polynomial_zero_locus_definable G u - u * polynomial_zero_locus_definable G (derivative G) = G * w

def bivariate_matrix_rank_drop_of_common_zero : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    bivariate_polynomial_bounds N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], bivariate_polynomial_bounds (N - 1) (a * N) u → bivariate_polynomial_bounds (2 * N) (2 * a * N) w → polynomial_triple_relation (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      polynomial_coefficient_bound_5 a N ≤ ((bivariate_coefficient_matrix a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], bivariate_polynomial_bounds (N - 1) (a * N) u → bivariate_polynomial_bounds (2 * N) (2 * a * N) w →
      polynomial_triple_relation (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((bivariate_coefficient_matrix a N G).map φ).rank + 2 ≤ polynomial_coefficient_bound_5 a N) ∧
    ((∀ x y : K[X][X], bivariate_polynomial_bounds (N - 1) (a * N) x → bivariate_polynomial_bounds (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      degree_growth_bound_7 a N ≤ ((bivariate_coefficient_matrix_1 a N G).map φ).rank) ∧
    (∀ x y : K[X][X], bivariate_polynomial_bounds (N - 1) (a * N) x → bivariate_polynomial_bounds (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((bivariate_coefficient_matrix_1 a N G).map φ).rank < degree_growth_bound_7 a N)

def number_field_polynomial_hypothesis_16 : Prop :=
  number_field_polynomial_condition_32 → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → polynomial_triple_relation G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def arithmetic_polynomial_hypothesis_10 : Prop :=
  prime_polynomial_condition_43 → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → DifferentialHeightData a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], bivariate_polynomial_bounds (N - 1) (a * N) u ∧ bivariate_polynomial_bounds (2 * N) (2 * a * N) w ∧ polynomial_triple_relation G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], bivariate_polynomial_bounds (N - 1) (a * N) x ∧ bivariate_polynomial_bounds (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def degree_cutoff_2 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def bivariate_matrix_entry_log_bound : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition → (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((bivariate_coefficient_matrix a N (to_iterated_polynomial rational_matrix_algebra_extension_condition) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (degree_cutoff_2 a N)) ∧
    (∀ i j, Real.log (max 1 (house ((bivariate_coefficient_matrix_1 a N (to_iterated_polynomial rational_matrix_algebra_extension_condition) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (degree_cutoff_2 a N))

end w_arith.D
