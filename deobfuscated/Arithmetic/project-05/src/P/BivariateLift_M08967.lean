module
public import P.PolynomialComplexity_M34241

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField IsDedekindDomain

section Field
variable {F : Type} [Field F] [NumberField F]

def polynomial_local_size (g : (𝓞 F)[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

def bivariate_lift (g : (𝓞 F)[X]) : MvPolynomial (Fin 2) (𝓞 F) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

end Field

def number_field_estimate_at (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ g : (𝓞 F)[X], g.natDegree = n → (g.map (algebraMap (𝓞 F) F)).Separable → ∀ B : ℝ,
      (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (g.coeff i) ≤ B) → ∀ x : F, aeval x g ≠ 0 →
        ((n : ℝ) - 1 - δ) * AbcStatement_1.ht x ≤ polynomial_local_size g x + ((n : ℝ) - 1 - δ) * A * (w_arith.translated_modular_norm.number_field_log_bound F + B)

def uniform_number_field_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), (bivariate_lift g).IsHomogeneous (g.natDegree + 1)

def bivariate_lift_squarefree_of_separable : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), 1 ≤ g.natDegree → (g.map (algebraMap (𝓞 F) F)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) (bivariate_lift g))

def homogenization_coeff_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (B : ℝ), (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (g.coeff i) ≤ B) →
    ∀ c, w_arith.translated_modular_norm.lie_hom_of_commutator ((bivariate_lift g).coeff c) ≤ B

def effective_number_field_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 →
    ((w_arith.ridout_form_condition.eval_bivariate (bivariate_lift g) a b : 𝓞 F) : F) = (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g

def eval_height_radical_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 → aeval ((a : F) / b) g ≠ 0 →
    w_arith.ridout_form_condition.binary_eval_weight (g.natDegree + 1) (bivariate_lift g) a b ≤ polynomial_local_size g ((a : F) / b)

def integral_fraction_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (g : (𝓞 F)[X]) (x : F), 0 ≤ polynomial_local_size g x) ∧ 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F ∧
      ∀ x : F, ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b

def binary_form_radical_lower_bound : Prop :=
  ∀ (n : ℕ) (δ A : ℝ), 2 ≤ n → δ ≤ 1 → 0 ≤ A → polynomial_approximation_bound_1 n δ A →
    ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
      (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries_1.differential_exactness g a b ≠ 0 →
        Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
          (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness g a b).natAbs : ℝ)

end w_arith.FinitePolynomialEstimates
