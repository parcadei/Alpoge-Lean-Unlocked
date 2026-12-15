import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsMonicDivisionDegreeBound_M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.A

open residue_matrix_condition_6.WeierstrassPolynomials_1
open scoped Polynomial

noncomputable section

structure CubicSplittingHeightData {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.trace_mul_nilpotent_eq_zero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ lie_residual_commutes l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤ ℓ
  large_degree : 46000 ≤ ℓ

def lie_representation_of_adjoint_generation (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def weierstrass_coordinates (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def commute_or_bounded_common_multiple (ℓ : ℕ) : ℝ := Real.exp (-lie_representation_of_adjoint_generation ℓ)

def exi_112 (ℓ : ℕ) : ℝ := Real.exp (-(3 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ))

def FreeGradedGenerators (ℓ : ℕ) : ℝ := Real.exp (lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 2)

def number_field_differential_condition_15 : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def arithmetic_derivative_bound : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def differential_independence_condition_2 : Prop :=
  ∀ L : PeriodPair, Med_100 L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def differential_linear_condition : Prop :=
  ∀ L : PeriodPair, Med_100 L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def differential_field_condition_2 : Prop :=
  ∀ L : PeriodPair, Med_100 L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def differential_bound_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def local_integrality_condition_4 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def period_ratio_bounds_of_cubic_splitting : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def valuation_bound_condition_2 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def complex_parameter_tuple : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def is_admissible_complex_vector (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(weierstrass_coordinates ℓ + 2) / |(complex_parameter_tuple Λ i).im|⌋₊

def complex_component (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(is_admissible_complex_vector Λ ℓ i : ℤ)) (is_admissible_complex_vector Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * complex_parameter_tuple Λ i))

open Classical in
def induced_specialization (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.weierstrass_constants i * ζ ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice then deriv (complex_component Λ ℓ i) ζ ^ 2 / Λ.weierstrass_constants i ^ 2
  else complex_component Λ ℓ i ζ ^ 2 * Λ.period_coordinate_eq_ratio i (Λ.weierstrass_constants i * ζ)

def weight_pairing_of_twisted_conjugacy (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (weight_pairing_of_twisted_conjugacy Λ ℓ : ℂ) * Λ.twm_100 k

def dou_100 (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.weierstrass_constants i

def eval_four_variable_polynomial (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, complex_component Λ ℓ i (dou_100 Λ ℓ i t s) ^ (2 * (BoundedTranscendenceData ℓ - m i)) * induced_specialization Λ ℓ i (dou_100 Λ ℓ i t s) ^ (m i)

def recursive_weight_bound (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero ((⇑(Λ.exists_monic_division_degree_bound (Λ.tez_100 + (a : ℂ) • Λ.twm_100)))^[k]
    (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def period_imaginary_part_and_coordinate_bounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(complex_parameter_tuple Λ i).im| ∧ (2 * is_admissible_complex_vector Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * weierstrass_coordinates ℓ

def algebraic_differential_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    complex_component Λ ℓ i (ζ + 1) ^ 2 = complex_component Λ ℓ i ζ ^ 2 ∧ induced_specialization Λ ℓ i (ζ + 1) = induced_specialization Λ ℓ i ζ

def differential_degree_condition_1 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (induced_specialization Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ weierstrass_coordinates ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ weierstrass_coordinates ℓ + 1 →
        ‖complex_component Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * weierstrass_coordinates ℓ ^ 2) ∧
          ‖induced_specialization Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * weierstrass_coordinates ℓ ^ 2)

def number_field_differential_condition_8 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * weierstrass_coordinates ℓ)) ≤ ‖complex_component Λ ℓ i ζ‖

def four_variable_weierstrass_eval_identity : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) →
    (∀ i, Λ.weierstrass_constants i * dou_100 Λ ℓ i t s ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) →
      eval_four_variable_polynomial Λ ℓ F t s = (∏ i, complex_component Λ ℓ i (dou_100 Λ ℓ i t s) ^ (2 * BoundedTranscendenceData ℓ)) *
        MvPolynomial.aeval (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i * dou_100 Λ ℓ i t s)
          (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F))

def periodic_strip_evaluation_bounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ LocalModelCompatibility ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => eval_four_variable_polynomial Λ ℓ F t s) {t : ℂ | |t.im| ≤ weierstrass_coordinates ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ weierstrass_coordinates ℓ →
          DifferentiableOn ℂ (fun s => eval_four_variable_polynomial Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, eval_four_variable_polynomial Λ ℓ F (t + 1) s = eval_four_variable_polynomial Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ weierstrass_coordinates ℓ → ‖s‖ ≤ 1 → ‖eval_four_variable_polynomial Λ ℓ F t s‖ ≤ FreeGradedGenerators ℓ

def exists_odd_in_representation_interval : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ

def number_field_differential_condition_9 : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ →
    (4 * FreeGradedGenerators ℓ / exi_112 ℓ) ^ (4 * LocalModelCompatibility ℓ * n1) < (2 : ℝ) ^ (LocalModelCompatibility ℓ * BoundedTranscendenceData ℓ ^ 4)

def derivative_independence : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ LocalModelCompatibility ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * LocalModelCompatibility ℓ →
            ‖eval_four_variable_polynomial Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((commute_or_bounded_common_multiple ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * LocalModelCompatibility ℓ : ℕ) : ℂ)))‖ ≤ exi_112 ℓ

def four_variable_eval_exp_decay : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / weierstrass_coordinates ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ LocalModelCompatibility ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * LocalModelCompatibility ℓ →
            ‖eval_four_variable_polynomial Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((commute_or_bounded_common_multiple ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * LocalModelCompatibility ℓ : ℕ) : ℂ)))‖ ≤ exi_112 ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ commute_or_bounded_common_multiple ℓ → ‖s‖ ≤ commute_or_bounded_common_multiple ℓ →
              ‖eval_four_variable_polynomial Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ))

def number_field_derivation_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ commute_or_bounded_common_multiple ℓ → ‖s‖ ≤ commute_or_bounded_common_multiple ℓ →
        ‖eval_four_variable_polynomial Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ))) →
        ∀ a : ℕ, a ≤ LocalModelCompatibility ℓ → ∀ k : ℕ, k < LocalModelCompatibility ℓ → ‖recursive_weight_bound Λ F a k‖ ≤ Real.exp (-(lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 4))

def differential_comparison_condition_1 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), CubicSplittingHeightData Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ LocalModelCompatibility ℓ) →
        ∀ a : ℕ, a ≤ LocalModelCompatibility ℓ → ∀ k : ℕ, k < LocalModelCompatibility ℓ →
          ‖recursive_weight_bound Λ F a k‖ ≤ Real.exp (-(lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 4)) → recursive_weight_bound Λ F a k = 0

def arithmetic_derivative_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (T : ℕ) (P : GeneratedDegreeBound),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero ((⇑(Λ.exists_monic_division_degree_bound (Λ.tez_100 + (a : ℂ) • Λ.twm_100)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Λ.transform_generated_degree κ P) = 0

theorem weierstrass_criterion_of_local_data (h_le_2643 : exists_odd_in_representation_interval) (h4 : derivative_independence) (h_le_377 : four_variable_eval_exp_decay) (h_le_5644 : number_field_derivation_condition) (h_loc_9234 : differential_comparison_condition_1) (h_loc_9639 : arithmetic_derivative_condition) : weierstrass_field_condition := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd large_degree
  have H : CubicSplittingHeightData Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, large_degree⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := h_le_2643 ℓ large_degree
  obtain ⟨F, hF0, exists_weighted_homogeneous_monic_relation, h_loc_16179, h_lt_654⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, exists_weighted_homogeneous_monic_relation, ?_⟩
  have h_loc_18716 := h_le_377 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F exists_weighted_homogeneous_monic_relation h_loc_16179 h_lt_654
  have hγ := h_le_5644 l Λ ℓ K1 ι l1 r H F exists_weighted_homogeneous_monic_relation h_loc_18716
  exact h_loc_9639 l Λ (LocalModelCompatibility ℓ) _ fun a ha k hk => h_loc_9234 l Λ ℓ K1 ι l1 r H F exists_weighted_homogeneous_monic_relation h_loc_16179 a ha k hk (hγ a ha k hk)

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.A
