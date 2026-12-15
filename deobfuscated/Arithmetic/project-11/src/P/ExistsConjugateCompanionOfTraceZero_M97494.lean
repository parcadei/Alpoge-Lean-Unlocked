import P.SharpAbcAllDegrees_M33178

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Polynomial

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
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), tuple_to_list (φ ∘ t) = (tuple_to_list t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, IntegralPolynomialModel.projective_point_field_condition 2 (degree_cutoff d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def coefficient_absolute_value_bound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def witt_coordinate {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def absolute_value_polynomial_condition_1 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (exists_conjugate_companion_of_trace_zero n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def absolute_value_polynomial_bound_3 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ recursive_coefficients n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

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

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
