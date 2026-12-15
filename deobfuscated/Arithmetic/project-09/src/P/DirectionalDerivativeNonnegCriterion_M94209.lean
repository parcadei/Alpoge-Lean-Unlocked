module
public import P.MvPolynomialAbsoluteSize_M67565
public import P.EffectiveCosetBound_M43313

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module Height AmpleCotangent_1.PolynomialHeights

def linear_forms_span_variables_of_independent : Prop :=
  ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K),
    (∀ p, (coordinate_minor_polynomial_1 z y p).IsHomogeneous 1) ∧
      (LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) →
        ∀ j, (X j : MvPolynomial (Fin q) K) ∈ Submodule.span K (Set.range (coordinate_minor_polynomial_1 z y)))

def homogeneous_span_condition_1 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (α : Type) [Finite α] (ω : α → MvPolynomial (Fin q) K),
    (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
    ∃ N₀ : ℕ, ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N₀ → g ∈ Ideal.span (Set.range ω)

def number_field_absolute_value_condition_20 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) K), (∀ b, (e b).IsHomogeneous N) →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) →
    ∃ complexity_select_option : polynomial_bound_data_1 q N → β, (monomial_coeff_matrix (e ∘ complexity_select_option)).det ≠ 0

def homogeneous_substitution_det : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ), finrank K (homogeneousSubmodule (Fin q) K N) = Fintype.card (polynomial_bound_data_1 q N) ∧
    ∀ (G : Matrix (Fin q) (Fin q) K) (e : polynomial_bound_data_1 q N → MvPolynomial (Fin q) K), (∀ k, (e k).IsHomogeneous N) →
      (monomial_coeff_matrix fun k => subst G (e k)).det = LinearMap.det (homogeneous_matrix_action G N) * (monomial_coeff_matrix e).det

def absolute_value_bound_condition_12 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ) (e : polynomial_bound_data_1 q N → MvPolynomial (Fin q) K),
    v (monomial_coeff_matrix e).det ≤ ∏ k, mvp_100 v (e k) ∧
      (IsNonarchimedean v → v (monomial_coeff_matrix e).det ≤ ∏ k, coefficient_norm v (e k))

def absolute_value_bound_10 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (σ α : Type) (s : Finset α) (f : α → MvPolynomial σ K),
    mvp_100 v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvp_100 v (f i) ∧
      (IsNonarchimedean v → coefficient_norm v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficient_norm v (f i))

def quadratic_abs_bound_1 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) (q : ℕ) (z : κ → K) (y : Fin q → κ → K) (b : κ),
    (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ v (z b)) → ∀ p,
      mvp_100 v (coordinate_minor_polynomial_1 z y p) ≤ 2 * q * v (z b) ^ 2 ∧
        (IsNonarchimedean v → coefficient_norm v (coordinate_minor_polynomial_1 z y p) ≤ v (z b) ^ 2)

def exists_normalized_basis_minor_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K)
    (μ : κ → K) (b : κ), LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) → (∀ l, μ l ≠ 0) → μ b = z b →
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ v (μ l)) ∧
      1 ≤ v G.det * ⨆ I : Fin (q + 1) → κ, v (AmpleCotangent_1.augmented_minor z y I) / ∏ t, v (μ (I t))

def number_field_polynomial_bound_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (L : ℝ) (α β γ δ₁ δ₂ δ₃ : ℕ) (ι κ₁ κ₂ κ₃ : Type) [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] (u w : F) (Z : ι → F) (P₁ : κ₁ → F) (P₂ : κ₂ → F) (P₃ : κ₃ → F), 1 ≤ L → u ≠ 0 →
    w ≠ 0 → Z ≠ 0 →
    (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      L * v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    β * logHeight Z ≤ δ₁ * logHeight P₁ + δ₂ * logHeight P₂ + δ₃ * logHeight P₃ + finrank ℚ F * Real.log L

def directional_derivative_nonneg_criterion : Prop :=
  ∀ (q k m N₀ : ℕ) (h S K₁ K₂ : ℝ), 0 < m →
    (∀ a : ℕ, 0 < a → ((q + 1 : ℝ) + q * ((a * k : ℝ) - 2 * N₀) / (N₀ + a * m)) * h ≤
      S + q * a / (N₀ + a * m) * K₁ + q * N₀ / (N₀ + a * m) * K₂) →
    (q + 1 + q * k / m : ℝ) * h ≤ S + q / m * K₁

def number_field_absolute_value_comparison_3 : Prop :=
  ∀ n q m : ℕ, 0 < m → q ≤ n → m ≤ n → (q / m : ℝ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) ≤ 8 * (n + 1) ^ 3

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
