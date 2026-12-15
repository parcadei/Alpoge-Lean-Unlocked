import Mathlib
import P.WittCoordinateLift_M28223
import P.SmallParameterValuation_M38332
import P.ExistsNonzeroMinorAndLargerVanish_M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differentiable_map_condition_3

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def coordinate_height (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def number_field_tuple_height_1 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (coordinate_height K x) / (Module.finrank ℚ K : ℝ)

def relative_arithmetic_height (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (number_field_tuple_height_1 K x + residue_matrix_condition_6.weierstrass_field_constant K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + residue_matrix_condition_6.weierstrass_field_constant K₀)

def affine_height_ratio_bound : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ residue_matrix_condition_6.affineHeight_1 (x i / x j) ≤ relative_arithmetic_height A B K₀ K x

def dedekind_height_condition_19 : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      residue_matrix_condition_6.affineHeight_1 (x i / x j) ≤ A * (number_field_tuple_height_1 K x + residue_matrix_condition_6.weierstrass_field_constant K + (Module.finrank ℚ K : ℝ) ^ B)

def number_field_height_bound : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), residue_matrix_condition_6.affineHeight_1 (x i / x j) ≤ relative_arithmetic_height A B K₀ K x

def number_field_lifting_condition_1 : Prop := number_field_height_bound → affine_height_ratio_bound

def integral_series_condition : Prop := dedekind_height_condition_19 → affine_height_ratio_bound

def compare_compatible_matrix_images {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def Gal_100 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def bounded_evaluation_span {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal q ∧ ∀ i, x i ≠ 0}

def locus_dimension {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, compare_compatible_matrix_images a x = 1})

def local_derivation_defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (locus_dimension (bounded_evaluation_span q) : ℤ) - (AnalyticFieldExtensions_1.polynomial_ideal_complexity q : ℤ)

def dedekind_coefficient_condition_2 : Prop :=
  affine_height_ratio_bound → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Gal_100 p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), Gal_100 q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ bounded_evaluation_span q, compare_compatible_matrix_images a x = 1) →
        AnalyticFieldExtensions_1.polynomial_ideal_complexity p < AnalyticFieldExtensions_1.polynomial_ideal_complexity q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ bounded_evaluation_span q, compare_compatible_matrix_images a x = 1

def coordinate_field_polynomial_system_condition : Prop :=
  affine_height_ratio_bound → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Gal_100 p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, Gal_100 q ∧ p ≤ q ∧ local_derivation_defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), Gal_100 q → p ≤ q → local_derivation_defect q < e → ∃ q' ∈ Qs, q' ≤ q

def coordinate_field_polynomial_solution_condition : Prop :=
  affine_height_ratio_bound → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Gal_100 p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | Gal_100 q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), Gal_100 q' → p ≤ q' → q' < q →
        local_derivation_defect q < local_derivation_defect q'}.Finite

theorem tor_bot (n : ℕ) : Gal_100 (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem matrix_character_add {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    compare_compatible_matrix_images (a + b) x = compare_compatible_matrix_images a x * compare_compatible_matrix_images b x := by
  unfold compare_compatible_matrix_images
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem monomial_relation_eq_zero {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : compare_compatible_matrix_images 0 x = 1 := by
  simp [compare_compatible_matrix_images]

end

end differentiable_map_condition_3
