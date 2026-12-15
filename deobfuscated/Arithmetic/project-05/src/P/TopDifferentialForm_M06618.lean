module
public import P.PolynomialComplexity_M34241

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

def top_differential_form (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def number_field_degree_condition_3 : Prop := ∀ g : ℤ[X], (top_differential_form g).IsHomogeneous (g.natDegree + 1)

def polynomial_zero_condition_2 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (top_differential_form g))

def number_field_polynomial_solution_condition : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, w_arith.translated_modular_norm.lie_hom_of_commutator ((top_differential_form g).coeff c) ≤ B

def number_field_height_condition_13 : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    w_arith.ridout_form_condition.eval_bivariate (top_differential_form g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * Corollaries_1.differential_exactness g a b : ℤ) : 𝓞 ℚ)

def number_field_polynomial_degree_condition_1 : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    w_arith.ridout_form_condition.eval_bivariate G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      w_arith.ridout_form_condition.binary_eval_weight q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (AbcStatement_1.naturalRadical_1 c.natAbs)

def number_field_polynomial_specialization_condition : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    AbcStatement_1.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def number_field_polynomial_condition_2 : Prop := w_arith.translated_modular_norm.number_field_log_bound ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end w_arith.FinitePolynomialEstimates
