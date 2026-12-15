import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.HomogeneousEliminationData_M51396
import P.ExistsIntegralLiftOfInteger_M40516
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.GL

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F

structure ModularDivisibilityData where
  n : ℕ
  IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  FilteredCoefficientConditions : Finset (Fin n)
  idempotent_1 : ∀ i, a (a i) = a i
  mem_of_coeff_mem : ∀ i, a i ∈ FilteredCoefficientConditions → i ∈ FilteredCoefficientConditions

abbrev complex_function_condition_2 (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev analytic_coordinate_space (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev projective_image_data (n : ℕ) : Type := ℕ → X n 0 → analytic_coordinate_space n

def toC {n : ℕ} (g : analytic_coordinate_space n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : analytic_coordinate_space n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def matrix_family_function {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : complex_function_condition_2 n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def matrix_complex_factor {n : ℕ} (g : analytic_coordinate_space n) : complex_function_condition_2 n → ℂ := matrix_family_function (toC g)

def modular_growth_condition (D : ModularDivisibilityData) (T : ℝ) (N : Fin D.n → ℕ) (g : analytic_coordinate_space D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    mobius_family_condition D.IndependentResidueFamily D.a D.FilteredCoefficientConditions (toR g) z

def cross_ratios_in_subfield (T : ℕ → ℝ) : Prop := Tendsto T IrreducibleChartCriterion atTop ∧ ∀ m, 1 ≤ T m

def specialization_growth_condition_1 (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n) : Prop :=
  power_series_evaluation_condition S (fun m x => modular_growth_condition D (T m) (N m) (g m x) x.1 ∧ ¬ PowerSeriesIntegralModel D.IndependentResidueFamily D.a D.FilteredCoefficientConditions x.1)

def projective_specialization_condition_1 {n : ℕ} (S : UltrafilterSpecialization n 0) (g : projective_image_data n) : Prop :=
  ∀ᶠ m in IrreducibleChartCriterion, ∃ g₀ : analytic_coordinate_space n, ∀ x ∈ S m, g m x = g₀

def projective_specialization_condition_2 {n : ℕ} (δ : ℕ) (S : UltrafilterSpecialization n 0) (g : projective_image_data n) (J : Finset (complex_function_condition_2 n)) : Prop :=
  ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (complex_function_condition_2 n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrix_complex_factor (g m x)) G = 0

def finite_specialization_condition_1 {n : ℕ} (S : UltrafilterSpecialization n 0) (g : projective_image_data n) (J : Finset (complex_function_condition_2 n)) : Prop := ∃ δ : ℕ, projective_specialization_condition_2 δ S g J

def projective_specialization_condition_3 {n : ℕ} (S : UltrafilterSpecialization n 0) (g : projective_image_data n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (complex_function_condition_2 n), J.card = k + 1 → projective_specialization_condition_2 δ S g J

def coordinate_derivative_1 {n : ℕ} (j : complex_function_condition_2 n) (G : MvPolynomial (complex_function_condition_2 n) ℂ) : MvPolynomial (complex_function_condition_2 n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def analytic_function_of_special_linear_exclusion : Prop :=
  (∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n),
    cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → False) → AnalyticFieldExtensions_1.analytic_function_condition_1

def adjoint_relation_of_local_coordinates (D : ModularDivisibilityData) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.FilteredCoefficientConditions)

def weierstrass_arithmetic_condition_31 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def intermediate_field_bound_predicate : Prop :=
  analytic_polynomial_regularity_1 → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n),
    cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S →
    ∃ (S' : UltrafilterSpecialization D.n 0) (Ti : Finset (Fin D.n)), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ Ti ⊆ adjoint_relation_of_local_coordinates D ∧
      power_series_evaluation_condition S' (fun m x => ∀ i ∈ adjoint_relation_of_local_coordinates D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def weierstrass_arithmetic_hypothesis : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Ti : Finset (Fin D.n)), cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → Ti ⊆ adjoint_relation_of_local_coordinates D →
    power_series_evaluation_condition S (fun m x => ∀ i ∈ adjoint_relation_of_local_coordinates D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    power_series_evaluation_condition S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def modular_divisibility_bound : Prop :=
  analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → weierstrass_arithmetic_condition_31 → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0)
    (g : projective_image_data D.n) (I : Finset (Fin D.n)), cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S →
    power_series_evaluation_condition S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : UltrafilterSpecialization D.n 0) (directional_valuation_bounds exists_continuous_polynomial_divided_difference : ℕ → Fin D.n → ℤ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧
      power_series_evaluation_condition S' (fun m x => ∀ i ∈ I, g m x i 0 0 = directional_valuation_bounds m i ∧ g m x i 1 1 = exists_continuous_polynomial_divided_difference m i)

def Wro_100 (D : ModularDivisibilityData) (T : ℕ → ℝ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n) (I : Finset (Fin D.n))
    (directional_valuation_bounds exists_continuous_polynomial_divided_difference : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.FilteredCoefficientConditions ∧
    power_series_evaluation_condition S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = directional_valuation_bounds m i ∧ g m x i 1 1 = exists_continuous_polynomial_divided_difference m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def rational_specialization_set {n : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := rational_specialization_set T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := hν η hη
    refine ⟨C1 + card_common_zeros_le_of_not_dvd, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, nor_101⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (nor_101 x hx)
    have e2 : (C1 + card_common_zeros_le_of_not_dvd) * T m ^ η = C1 * T m ^ η + card_common_zeros_le_of_not_dvd * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def analytic_scale_condition {n : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization n 0) : Prop :=
  ∀ S' : UltrafilterSpecialization n 0, presentation_transform_compatible S' S → ContainsSpecialLinear_1 T S' → Loc T S' = Loc T S

def exists_compatible_analytic_scale : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : UltrafilterSpecialization n 0), ContainsSpecialLinear_1 T S → ∃ S' : UltrafilterSpecialization n 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ analytic_scale_condition T S'

theorem analytic_condition_of_special_linear {n : ℕ} {T : ℕ → ℝ} {S S' : UltrafilterSpecialization n 0} (h : analytic_scale_condition T S) (hs : presentation_transform_compatible S' S)
    (hb : ContainsSpecialLinear_1 T S') : analytic_scale_condition T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def analytic_modular_condition : Prop :=
  analytic_polynomial_regularity_1 → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n),
    cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → analytic_scale_condition T S →
    ∃ S' : UltrafilterSpecialization D.n 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → power_series_evaluation_condition S' (fun m x => RationalMatrixFamilyBounds T m < (x.1 j).im)

def modular_fractional_linear_constraints (D : ModularDivisibilityData) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  complex_coordinate_transform_1 z ∈ complex_polynomial_locus D.IndependentResidueFamily ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.FilteredCoefficientConditions → G i 1 0 ≠ 0)

structure EmbeddingParameters (D : ModularDivisibilityData) where
  GeometricallyPrimeLinearPresentation : ℕ
  ℓ : ℕ
  order_1 : ℕ
  nonarchimedean_sum_le_one_mul : ℕ
  emb : ℕ → X D.n 0 → X GeometricallyPrimeLinearPresentation ℓ
  quartic_coordinate : ℕ → X GeometricallyPrimeLinearPresentation ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X GeometricallyPrimeLinearPresentation ℓ → Fin D.n → ℂ
  f : Fin nonarchimedean_sum_le_one_mul → ℕ → X GeometricallyPrimeLinearPresentation ℓ → ℂ
  h : ℕ → X GeometricallyPrimeLinearPresentation ℓ →ₗ[ℂ] (Fin order_1 → ℂ)
  eg : complex_function_condition_2 D.n → Fin GeometricallyPrimeLinearPresentation
  symmetric_shear_conjugation : ℕ → complex_function_condition_2 D.n → ℤ
  ThetaOrbitSeparation : Fin ℓ → Fin D.n → ℚ

open Classical in
def EmbeddingParameters.induced_specialization {D : ModularDivisibilityData} (DifferentialGeneratingSystem : EmbeddingParameters D) (S : UltrafilterSpecialization D.n 0) : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ :=
  fun m => (S m).image (DifferentialGeneratingSystem.emb m)

open Classical in
def EmbeddingParameters.pull {D : ModularDivisibilityData} (DifferentialGeneratingSystem : EmbeddingParameters D) (S : UltrafilterSpecialization D.n 0) (S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ) : UltrafilterSpecialization D.n 0 :=
  fun m => (S m).filter (fun x => DifferentialGeneratingSystem.emb m x ∈ S' m)

structure EmbeddingParameters.Spec {D : ModularDivisibilityData} (DifferentialGeneratingSystem : EmbeddingParameters D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0)
    (g : projective_image_data D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (DifferentialGeneratingSystem.emb m) (S m : Set (X D.n 0))
  base : Base T (DifferentialGeneratingSystem.induced_specialization S)
  analytic_generator_condition_1 : ∀ i, specialization_growth_condition_2 T (DifferentialGeneratingSystem.induced_specialization S) (DifferentialGeneratingSystem.f i)
  zero_locus_evaluation : ∀ i, power_series_evaluation_condition (DifferentialGeneratingSystem.induced_specialization S) (fun m x => DifferentialGeneratingSystem.f i m x = 0)
  exists_generator_eval_eq : ∀ e, ∃ i, ∀ m x, DifferentialGeneratingSystem.f i m x = MvPolynomial.eval (matrix_family_function (DifferentialGeneratingSystem.quartic_coordinate m x)) (Pm e m)
  embedding_eval_eq : ∀ m, ∀ x ∈ S m, DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) = toC (g m x)
  zeta_emb_eq_fst : ∀ m, ∀ x ∈ S m, DifferentialGeneratingSystem.zeta m (DifferentialGeneratingSystem.emb m x) = x.1
  generator_injective : Function.Injective DifferentialGeneratingSystem.eg
  coordinate_eq_affine : ∀ m x (e : complex_function_condition_2 D.n),
    matrix_family_function (DifferentialGeneratingSystem.quartic_coordinate m x) e = (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (DifferentialGeneratingSystem.eg e)
  eventually_exists_chart : ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ (h_loc_1633 : Fin D.n → ℂ) (to_laurent_series : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, DifferentialGeneratingSystem.zeta m x = h_loc_1633 + to_laurent_series x) ∧ ∀ x, ‖to_laurent_series x‖ ≤ T m ^ C * ‖x‖
  coeff_derivative_recurrence : ∀ m x, x.2 = fun i => ∑ j, ((DifferentialGeneratingSystem.ThetaOrbitSeparation i j : ℚ) : ℂ) * DifferentialGeneratingSystem.zeta m x j
  chain_eq_of_comparable_steps : DifferentialGeneratingSystem.ℓ + Module.finrank ℚ Λ = D.n
  rational_sum_not_mem_lattice : ∀ κ : Fin DifferentialGeneratingSystem.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • DifferentialGeneratingSystem.ThetaOrbitSeparation i) ∉ Λ
  length_lower_bound : DifferentialGeneratingSystem.order_1 ≤ DifferentialGeneratingSystem.ℓ
  eventually_constant_on : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ x' ∈ DifferentialGeneratingSystem.induced_specialization S m, DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x'
  h_bound : DifferentialGeneratingSystem.order_1 = DifferentialGeneratingSystem.ℓ → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∀ x x' : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖DifferentialGeneratingSystem.h m x - DifferentialGeneratingSystem.h m x'‖)
  encode : ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ᶠ x in 𝓝 x₀, (∀ i, DifferentialGeneratingSystem.f i m x = 0) →
    DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x₀ → modular_fractional_linear_constraints D (DifferentialGeneratingSystem.quartic_coordinate m x) (DifferentialGeneratingSystem.zeta m x)
  eq_of_coefficient_map_eq : ∀ᶠ m in IrreducibleChartCriterion, ∀ x₀ ∈ DifferentialGeneratingSystem.induced_specialization S m, ∀ᶠ x in 𝓝 x₀, (∀ i, DifferentialGeneratingSystem.f i m x = 0) →
    DifferentialGeneratingSystem.h m x = DifferentialGeneratingSystem.h m x₀ → DifferentialGeneratingSystem.quartic_coordinate m x = DifferentialGeneratingSystem.quartic_coordinate m x₀ → DifferentialGeneratingSystem.zeta m x = DifferentialGeneratingSystem.zeta m x₀ → x = x₀

def assemble_complex_blocks : Prop :=
  analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (I : Finset (Fin D.n)) (directional_valuation_bounds exists_continuous_polynomial_divided_difference : ℕ → Fin D.n → ℤ),
    cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → Wro_100 D T S g I directional_valuation_bounds exists_continuous_polynomial_divided_difference →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      power_series_evaluation_condition S (fun m x => RationalMatrixFamilyBounds T m < (x.1 j).im)) →
    ∀ (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, power_series_evaluation_condition S (fun m x => MvPolynomial.eval (matrix_complex_factor (g m x)) (Pm e m) = 0)) →
    ∃ (S' : UltrafilterSpecialization D.n 0) (DifferentialGeneratingSystem : EmbeddingParameters D), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ DifferentialGeneratingSystem.Spec T N S' g (Loc T S) Pm

def simultaneous_small_oscillation_subfamily : Prop :=
  analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → ∀ (α : Type) (T : ℕ → ℝ), cross_ratios_in_subfield T → ∀ (S : analytic_index_family α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    ContainsSpecialLinear_1 T S → ∃ (S' : analytic_index_family α) (x0 : ℕ → α) (η' : ℝ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ 0 < η' ∧
      (∀ᶠ m in IrreducibleChartCriterion, x0 m ∈ S' m) ∧ ∀ i, power_series_evaluation_condition S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def specialization_growth_of_cross_ratios : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), cross_ratios_in_subfield T → ∀ S : UltrafilterSpecialization N ℓ, Base T S →
    ∀ (h_loc_1633 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in IrreducibleChartCriterion, ‖eval_product_coeff_relation (h_loc_1633 m)‖ ≤ 1 / 2) ∨
        power_series_evaluation_condition S (fun m x => RationalMatrixFamilyBounds T m < (h_loc_1633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      specialization_growth_condition_2 T S (fun m x => φ (eval_product_coeff_relation (h_loc_1633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def rational_row_selection_norm_bound : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), cross_ratios_in_subfield T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in IrreducibleChartCriterion, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (order_1 : ℕ) (sublattice_degree_inequalities : Fin order_1 → Fin n) (ρ : ℕ → Fin n → Fin order_1 → ℚ), order_1 ≤ ℓ ∧
      (∀ᶠ m in IrreducibleChartCriterion, ∀ i, ε m i = ∑ k, ρ m i k • ε m (sublattice_degree_inequalities k)) ∧
      (order_1 = ℓ → ∃ C' : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (sublattice_degree_inequalities k) l : ℚ) : ℂ) * E l‖)

def continuous_linear_approximation : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun h_loc_4744 : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + h_loc_4744.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * h_loc_4744.2 i

def analytic_continuity_condition_26 : Prop :=
  simultaneous_small_oscillation_subfamily → specialization_growth_of_cross_ratios → rational_row_selection_norm_bound → continuous_linear_approximation → AnalyticFieldExtensions_1.F.analytic_polynomial_bound_2 → AnalyticFieldExtensions_1.F.analytic_polynomial_bound_1 → AnalyticFieldExtensions_1.F.analytic_polynomial_condition_6 → AnalyticFieldExtensions_1.F.specialization_growth_one_and_coordinates → AnalyticFieldExtensions_1.F.analytic_elimination_condition → assemble_complex_blocks

def pullback_special_linear_condition : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D),
    cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T N S g Λ Pm →
    (ContainsSpecialLinear_1 T S → ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.induced_specialization S)) ∧
    (∀ (k : ℕ) (h_loc_19206 : Fin k → complex_function_condition_2 D.n), power_series_evaluation_condition (DifferentialGeneratingSystem.induced_specialization S) (coordinate_threshold_condition T (DifferentialGeneratingSystem.eg ∘ h_loc_19206))) ∧
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      presentation_transform_compatible (DifferentialGeneratingSystem.pull S S') S ∧ ContainsSpecialLinear_1 T (DifferentialGeneratingSystem.pull S S')

def analytic_polynomial_vanishing : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D),
    cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T N S g Λ Pm → ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → specialization_growth_condition T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (DifferentialGeneratingSystem.pull S S')

def affine_relation_analytic_regularity_condition : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D),
    cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T N S g Λ Pm → DifferentialGeneratingSystem.order_1 = DifferentialGeneratingSystem.ℓ → 0 < DifferentialGeneratingSystem.ℓ →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) →
    (∀ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ t0 : Fin DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (DifferentialGeneratingSystem.pull S S')

def analytic_exponent_condition : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D),
    cross_ratios_in_subfield T → DifferentialGeneratingSystem.Spec T N S g Λ Pm → ∀ (k : ℕ) (h_loc_19206 : Fin k → complex_function_condition_2 D.n), Function.Injective h_loc_19206 →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) →
    (∃ Dg : ℕ, ∀ᶠ m in IrreducibleChartCriterion, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (DifferentialGeneratingSystem.eg (h_loc_19206 i))) G = 0) →
    finite_specialization_condition_1 (DifferentialGeneratingSystem.pull S S') g (Finset.univ.image h_loc_19206)

def level_subgroup : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D),
    DifferentialGeneratingSystem.Spec T N S g Λ Pm →
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, AnalyticAt ℂ y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), DifferentialGeneratingSystem.zeta m (y s) = x.1) →
      (∀ e e' : complex_function_condition_2 D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![matrix_family_function (DifferentialGeneratingSystem.quartic_coordinate m (y s)) e, matrix_family_function (DifferentialGeneratingSystem.quartic_coordinate m (y s)) e'] H = 0) →
      PowerSeriesIntegralModel D.IndependentResidueFamily D.a D.FilteredCoefficientConditions x.1

def analytic_continuity_condition_71 : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D),
    DifferentialGeneratingSystem.Spec T N S g Λ Pm →
    ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ y : ℂ → X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, ContinuousAt y 0 → y 0 = DifferentialGeneratingSystem.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, DifferentialGeneratingSystem.f i m (y s) = 0) ∧ DifferentialGeneratingSystem.h m (y s) = DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) ∧
        DifferentialGeneratingSystem.quartic_coordinate m (y s) = DifferentialGeneratingSystem.quartic_coordinate m (DifferentialGeneratingSystem.emb m x) ∧ DifferentialGeneratingSystem.zeta m (y s) = DifferentialGeneratingSystem.zeta m (DifferentialGeneratingSystem.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = DifferentialGeneratingSystem.emb m x

theorem continuous_polynomial_criterion_4 : analytic_continuity_condition_71 := by
  intro D T N S g Λ Pm DifferentialGeneratingSystem hF
  filter_upwards [hF.eq_of_coefficient_map_eq] with m hm
  intro x hx y hy hy0 exi_115
  have hx' : DifferentialGeneratingSystem.emb m x ∈ DifferentialGeneratingSystem.induced_specialization S m := by
    unfold EmbeddingParameters.induced_specialization
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (DifferentialGeneratingSystem.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), exi_115] with s hs1 det_eq_weight_two_minor
  exact hs1 det_eq_weight_two_minor.1 det_eq_weight_two_minor.2.1 det_eq_weight_two_minor.2.2.1 det_eq_weight_two_minor.2.2.2

def prime_ideal_count_le_degree_pow : Prop :=
  ∀ (n : ℕ) (complex_block_matrix : Finset (complex_function_condition_2 n)) (δ : ℕ), 1 ≤ δ → ∀ G : complex_function_condition_2 n → MvPolynomial (complex_function_condition_2 n) ℂ,
    (∀ j, j ∉ complex_block_matrix → G j ≠ 0 ∧ (G j).vars ⊆ insert j complex_block_matrix ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (complex_function_condition_2 n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ complex_block_matrix → G j ∈ P) ∧
        ∀ F : MvPolynomial (complex_function_condition_2 n) ℂ, F.vars ⊆ complex_block_matrix → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem polynomial_property_of_analytic_condition (hC : AnalyticFieldExtensions_1.B.section_derivative_analytic_chart_condition) : prime_ideal_count_le_degree_pow := by
  intro n complex_block_matrix δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ complex_block_matrix → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑complex_block_matrix : Set (complex_function_condition_2 n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (complex_function_condition_2 n) complex_block_matrix δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (complex_function_condition_2 n) ℂ))) ⊆ AnalyticFieldExtensions_1.B.stable_polynomial_ideals complex_block_matrix G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [AnalyticFieldExtensions_1.B.stable_polynomial_ideals, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (complex_function_condition_2 n) = 4 * n := by
    simp only [complex_function_condition_2, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (complex_function_condition_2 n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (AnalyticFieldExtensions_1.B.stable_polynomial_ideals complex_block_matrix G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (complex_function_condition_2 n) - complex_block_matrix.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def finite_specialization_condition {n : ℕ} (S : UltrafilterSpecialization n 0) (g : projective_image_data n) (Pm : complex_function_condition_2 n → ℕ → MvPolynomial (complex_function_condition_2 n) ℂ)
    (complex_block_matrix : Finset (complex_function_condition_2 n)) : Prop :=
  ∀ j, j ∉ complex_block_matrix → ∀ᶠ m in IrreducibleChartCriterion, (Pm j m).vars ⊆ insert j complex_block_matrix ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrix_complex_factor (g m x)) (coordinate_derivative_1 j (Pm j m)) ≠ 0

def exists_regular_analytic_arc_in_fiber {N ℓ a h_loc_15835 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def coordinate_vanishing_condition {N ℓ a h_loc_15835 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_loc_15835 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def analytic_polynomial_estimate_12 : Prop :=
  level_subgroup → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D)
    (k : ℕ) (h_loc_19206 : Fin k → complex_function_condition_2 D.n),
    cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → DifferentialGeneratingSystem.Spec T N S g Λ Pm → finite_specialization_condition S g Pm (Finset.univ.image h_loc_19206) →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      power_series_evaluation_condition S' (exists_regular_analytic_arc_in_fiber DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206)) → False

def analytic_polynomial_uniformity : Prop :=
  prime_ideal_count_le_degree_pow → level_subgroup → analytic_polynomial_regularity_1 → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0)
    (g : projective_image_data D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (DifferentialGeneratingSystem : EmbeddingParameters D) (k : ℕ) (h_loc_19206 : Fin k → complex_function_condition_2 D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective h_loc_19206 → cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → DifferentialGeneratingSystem.Spec T N S g Λ Pm →
    finite_specialization_condition S g Pm (Finset.univ.image h_loc_19206) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ, presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S) → ContainsSpecialLinear_1 T S' →
      power_series_evaluation_condition S' (coordinate_vanishing_condition DifferentialGeneratingSystem.f DifferentialGeneratingSystem.h (DifferentialGeneratingSystem.eg ∘ h_loc_19206)) →
      ∃ (S'' : UltrafilterSpecialization D.n 0) (g' : projective_image_data D.n), presentation_transform_compatible S'' (DifferentialGeneratingSystem.pull S S') ∧ ContainsSpecialLinear_1 T S'' ∧
        specialization_growth_condition_1 D T N S'' g' ∧ projective_specialization_condition_1 S'' g'

def polynomial_vanishing_specialization_condition : Prop :=
  analytic_polynomial_regularity_1 → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n)
    (k : ℕ) (complex_block_matrix : Finset (complex_function_condition_2 D.n)), cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_3 S g k →
    complex_block_matrix.card = k →
    ∃ S' : UltrafilterSpecialization D.n 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ (finite_specialization_condition_1 S' g complex_block_matrix ∨
      ∃ (Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, power_series_evaluation_condition S' (fun m x => MvPolynomial.eval (matrix_complex_factor (g m x)) (Pm e m) = 0)) ∧
        finite_specialization_condition S' g Pm complex_block_matrix)

def projective_image_growth_condition : Prop :=
  ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n) (k : ℕ)
    (complex_block_matrix : Finset (complex_function_condition_2 D.n)), cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_3 S g k → complex_block_matrix.card = k →
    ∃ S' : UltrafilterSpecialization D.n 0, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ 1 ≤ k ∧
      (finite_specialization_condition_1 S' g complex_block_matrix ∨ ∃ g' : projective_image_data D.n, specialization_growth_condition_1 D T N S' g' ∧ projective_specialization_condition_1 S' g')

def projective_growth_of_affine_relations : Prop :=
  AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis → prime_ideal_count_le_degree_pow → analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → weierstrass_arithmetic_condition_31 → intermediate_field_bound_predicate → weierstrass_arithmetic_hypothesis → modular_divisibility_bound → exists_compatible_analytic_scale → analytic_modular_condition → assemble_complex_blocks → pullback_special_linear_condition →
    analytic_polynomial_vanishing → level_subgroup → analytic_polynomial_estimate_12 → analytic_polynomial_uniformity → polynomial_vanishing_specialization_condition → analytic_exponent_condition → affine_relation_analytic_regularity_condition → projective_image_growth_condition

theorem projective_image_card_condition {n : ℕ} (S : UltrafilterSpecialization n 0) (g : projective_image_data n) : projective_specialization_condition_3 S g (4 * n) := by
  refine ⟨1, le_rfl, fun J blo_104 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (complex_function_condition_2 n) = n * (2 * 2) := by simp [complex_function_condition_2, Fintype.card_prod, Fintype.card_fin]
  omega

def analytic_extension_condition_56 : Prop := ∀ (n : ℕ) (S : UltrafilterSpecialization n 0) (g : projective_image_data n), projective_specialization_condition_1 S g → projective_specialization_condition_3 S g 0

theorem analytic_continuity_criterion_1 : analytic_extension_condition_56 := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J blo_104 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using blo_104)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (matrix_complex_factor g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => matrix_complex_factor g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (matrix_complex_factor g₀ e) : MvPolynomial (complex_function_condition_2 n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (complex_function_condition_2 n) ℂ).totalDegree
            (MvPolynomial.C (matrix_complex_factor g₀ e) : MvPolynomial (complex_function_condition_2 n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def exponential_coordinate_list : Prop :=
  projective_image_growth_condition → ∀ (D : ModularDivisibilityData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n),
    cross_ratios_in_subfield T → specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → False

def analytic_image_condition_3 : Prop :=
  AnalyticFieldExtensions_1.F.integral_lift_analytic_polynomial_hypothesis → prime_ideal_count_le_degree_pow → analytic_polynomial_regularity_1 → analytic_polynomial_estimate_2 → analytic_function_of_special_linear_exclusion → weierstrass_arithmetic_condition_31 → intermediate_field_bound_predicate → weierstrass_arithmetic_hypothesis → modular_divisibility_bound → exists_compatible_analytic_scale → analytic_modular_condition → assemble_complex_blocks →
    pullback_special_linear_condition → analytic_polynomial_vanishing → level_subgroup → analytic_polynomial_estimate_12 → analytic_polynomial_uniformity → polynomial_vanishing_specialization_condition → analytic_exponent_condition → affine_relation_analytic_regularity_condition → projective_growth_of_affine_relations → exponential_coordinate_list → AnalyticFieldExtensions_1.analytic_function_condition_1

theorem analytic_image_property : AnalyticFieldExtensions_1.GL.analytic_image_condition_3 := by
  intro exists_ring_maps_with_nilpotent_images polynomial_bound_of_joint_filtration pf pc st h_arg_8983 h_arg_11989 h_arg_10726 h_arg_12843 n1 polynomial_bound_by_sixth_power lift_compatibility_of_intertwining h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708 li exists_affine_fourth_power_repr
  exact st (exists_affine_fourth_power_repr (li exists_ring_maps_with_nilpotent_images polynomial_bound_of_joint_filtration pf pc h_arg_8983 h_arg_11989 h_arg_10726 h_arg_12843 n1 polynomial_bound_by_sixth_power lift_compatibility_of_intertwining h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708))

end

end AnalyticFieldExtensions_1.GL
