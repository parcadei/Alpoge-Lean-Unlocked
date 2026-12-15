import Mathlib
import P.WittCoordinateLift_M28223
import P.SmallParameterValuation_M38332

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1

noncomputable section

def polynomial_ideal_complexity {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def complex_dimension_condition {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, EllipticFunctionArithmetic.IsCM_1 c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, EllipticFunctionArithmetic.complex_polynomial_relation N (x a) (x i)

def local_derivation_defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | complex_dimension_condition (EllipticFunctionArithmetic.complex_zero_locus_of_ideal q) r} : ℕ) : ℤ) - (polynomial_ideal_complexity q : ℤ)

def complex_differential_factor (z : ℂ) : ℂ := if h : 0 < z.im then EllipticFunctionArithmetic.modular_function ⟨z, h⟩ else 0

def complex_coordinate_transform_1 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => complex_differential_factor (z i)

def complex_polynomial_locus {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ IndependentResidueFamily, MvPolynomial.eval y F = 0}

def mobius_family_condition {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  complex_coordinate_transform_1 z ∈ complex_polynomial_locus IndependentResidueFamily ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ FilteredCoefficientConditions → a i = i ∧ g i 1 0 ≠ 0)

def PowerSeriesIntegralModel {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, complex_coordinate_transform_1 (z w) ∈ complex_polynomial_locus IndependentResidueFamily ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ FilteredCoefficientConditions → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def analytic_function_condition_1 : Prop :=
  ∀ (n : ℕ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ FilteredCoefficientConditions → i ∈ FilteredCoefficientConditions) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (Adj_101 : Finset (Fin n → ℂ)),
      (∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ mobius_family_condition IndependentResidueFamily a FilteredCoefficientConditions g z) →
      c * T ^ ε < (Adj_101.card : ℝ) → ∃ p ∈ Adj_101, PowerSeriesIntegralModel IndependentResidueFamily a FilteredCoefficientConditions p

def coordinate_field_polynomial_system_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ local_derivation_defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → local_derivation_defect q < e →
            ∃ q' ∈ Qs, q' ≤ q

def coordinate_field_polynomial_solution_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          local_derivation_defect q < local_derivation_defect q'}.Finite

def analytic_polynomial_data_condition_1 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ local_derivation_defect q ≤ 0) ∧
          ∀ x ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal p, (∀ i : Fin n, EllipticFunctionArithmetic.IsCM_1 (x i)) → ∃ q ∈ Qs, x ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal q

def exi_111 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def coordinate_combination {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def analytic_polynomial_condition_local : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ exi_111 C (Set.range t) + exi_111 C (Set.range (coordinate_combination Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ exi_111 C {t i, t k} ≤ 1 ∧ exi_111 C {coordinate_combination Q R i, coordinate_combination Q R k} ≤ 1

end

end AnalyticFieldExtensions_1
