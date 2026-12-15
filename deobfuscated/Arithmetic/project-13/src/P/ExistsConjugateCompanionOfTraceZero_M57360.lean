import P.PolynomialExpressionBoundMapOfMonomial_M25788
import P.ExistsValuationAdaptedCoordinates_M61759
import Mathlib.RingTheory.Polynomial.RationalRoot
import P.Tower_M26075

section

open scoped BigOperators
noncomputable section
namespace w_arith.One
open MvPolynomial NumberField w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def finite_place_vector_condition {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def matrix_coordinate_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, finite_place_vector_condition q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def polynomial_degree_bound_3 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def rational_direction_condition {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def degree_cutoff (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def bounded_directional_polynomial_tests : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_cutoff d ∧
  (∀ i, projective_point_field_condition 2 (degree_cutoff d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    rational_direction_condition ξ (projective_coefficient_polynomial d x₀) v →
    matrix_coordinate_bound (fun i : {i // aeval (projective_coefficient_polynomial d x₀) (ξ i) ≠ 0} => aeval (projective_coefficient_polynomial d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (projective_coefficient_polynomial d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d) - degree_cutoff d)

end w_arith.One

end

end

section

open scoped BigOperators
noncomputable section

namespace w_arith.One
open MvPolynomial NumberField w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def arithmetic_elimination_condition : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def adjusted_degree_complexity_bound (d n L : ℕ) : ℕ := polynomial_degree_bound_3 (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def SiegelGeneratorStep : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : RationalShadowApproximation X (2 ^ 2 ^ L) s r (projective_coefficient_polynomial d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement_1.ht x₀ / (n + 2) ≤
      AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L : ℕ) * Real.log X ≤ AbcStatement_1.ht x₀ →
  Bou_100 (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) m (AbcStatement_1.ht x₀) S.exists_embedding_tensor_retraction

end w_arith.One

end

end

section

noncomputable section
namespace w_arith.One
open Polynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def exists_conjugate_companion_of_trace_zero (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def indexed_polynomial_transform_1 (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def polynomial_transform (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (exists_conjugate_companion_of_trace_zero n (indexed_polynomial_transform_1 n g)) (hasseDeriv k g)).charpoly

def recursive_coefficients : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ recursive_coefficients n (indexed_polynomial_transform_1 n g) ++
      (List.range (n + 1)).flatMap fun k => recursive_coefficients n (polynomial_transform n k g)

def polynomial_of_tuple {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def tuple_to_list {d : ℕ} (t : Fin d → R) : List R :=
  recursive_coefficients d (polynomial_of_tuple t) ++ recursive_coefficients d ((-1) ^ d * (polynomial_of_tuple t).comp (1 - X))
end Symbols

def companion_polynomial_absolute_value_bound : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), tuple_to_list (φ ∘ t) = (tuple_to_list t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, projective_point_field_condition 2 (degree_cutoff d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def coefficient_absolute_value_bound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def witt_coordinate {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def absolute_value_polynomial_condition_1 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (exists_conjugate_companion_of_trace_zero n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def absolute_value_polynomial_bound_3 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ recursive_coefficients n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def absolute_polynomial_bound_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ recursive_coefficients n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (witt_coordinate s) ≤ 1) →
    w (witt_coordinate x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ recursive_coefficients n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (witt_coordinate s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (witt_coordinate x - ρ * e) < 1

def absolute_evaluation_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ recursive_coefficients n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (witt_coordinate s) ≤ 1) → w (witt_coordinate x) ≤ 1

def polynomial_abs_value_bound_1 : Prop := arithmetic_elimination_condition → absolute_value_polynomial_condition_1 → absolute_value_polynomial_bound_3
def absolute_value_condition_74 : Prop := absolute_value_polynomial_condition_1 → absolute_value_polynomial_bound_3 → coefficient_absolute_value_bound → absolute_polynomial_bound_2 ∧
    absolute_evaluation_condition

end w_arith.One

end

end
