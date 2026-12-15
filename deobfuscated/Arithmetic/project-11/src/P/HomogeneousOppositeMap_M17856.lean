import P.PolynomialExpressionBoundMapOfMonomial_M31974
import P.Value_M76491

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open MvPolynomial NumberField

def finite_place_vector_condition {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def matrix_coordinate_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, finite_place_vector_condition q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def HomogeneousOppositeMap {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def bounded_correspondence_of_opposite_map (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, IntegralPolynomialModel.projective_point_field_condition X g (ρ i) ∧ aeval x (ρ i) =
        0) →
    aeval x (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian ρ) ≠ 0 → (∀ l, x l ≠ 0) → HomogeneousOppositeMap ρ x V →
        T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → matrix_coordinate_bound x V (J / k) → IntegralPolynomialModel.tuple_height_bound_1 κ m
        J fun i => x (.inl i)

def polynomial_degree_bound_3 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def arithmetic_polynomial_condition_107 : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  bounded_correspondence_of_opposite_map K k (2 ^ 2 ^ L) (2 ^ 2 ^ polynomial_degree_bound_3 K k L) m ((m + 2) ^ 2 ^ 2 ^ polynomial_degree_bound_3 K k L)

def rational_direction_condition {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def degree_cutoff (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def bounded_directional_polynomial_tests : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_cutoff d ∧
  (∀ i, IntegralPolynomialModel.projective_point_field_condition 2 (degree_cutoff d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s
      : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    rational_direction_condition ξ (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) v →
    matrix_coordinate_bound
        (fun i : {i // aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (ξ i) ≠ 0} =>
            aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d) - degree_cutoff d)

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
