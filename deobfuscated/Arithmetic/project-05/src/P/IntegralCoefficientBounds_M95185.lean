module
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

noncomputable section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1 IntermediateField

open scoped Classical in
def archimedean_weight (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def uniform_nonsquare_value_of_separable : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def ideal_density_condition : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def dedekind_field_condition_18 : Prop := differential_exactness_dedekind_prime_condition → uniform_nonsquare_value_of_separable

def dedekind_extension_condition_86 : Prop := differential_exactness_dedekind_prime_condition → ideal_density_condition

def dedekind_integrality_condition : Prop := uniform_nonsquare_value_of_separable → ideal_density_condition

def IntegralCoefficientBounds : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def dedekind_valuation_hypothesis_3 : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def number_field_valuation_condition_134 : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → arithmetic_parameter_condition_3 c m

def dedekind_ideal_condition_42 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def number_field_local_hypothesis : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def dedekind_prime_condition_34 : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * archimedean_weight z).sum

def dedekind_height_condition_37 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → arithmetic_parameter_condition_3 D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def dedekind_local_estimate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ arithmetic_parameter_condition_3 D (g.eval (i : ℤ))) →
      projective_height_1 (rational_auxiliary_polynomial_1 J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def dedekind_norm_hypothesis : Prop :=
  prime_ideal_bound_condition → int_cast_height_weight_le_log_abs → dedekind_height_condition_37 → dedekind_local_estimate

def dedekind_global_estimate : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ arithmetic_parameter_condition_3 D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def dedekind_ideal_condition_48 : Prop :=
  differential_exactness_dedekind_prime_condition → auxiliary_poly_separable_and_degree → dedekind_local_estimate → ht_sub_le_add_log_two → nat_cast_height_le_log_succ →
    dedekind_global_estimate

def prime_value_inequality : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ arithmetic_parameter_condition_3 c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def prime_value_inequality_of_growth : Prop :=
  dedekind_global_estimate → dedekind_prime_condition_34 → number_field_local_hypothesis → log_discr_bound_of_integral_generator → dedekind_local_bound_condition →
    prime_value_inequality

def dedekind_field_bound_condition_1 : Prop :=
  prime_value_inequality → IntegralCoefficientBounds → dedekind_valuation_hypothesis_3 → number_field_valuation_condition_134 →
    dedekind_ideal_condition_42 → uniform_nonsquare_value_of_separable

end Corollaries_1.intermediate_field_valuation_extension_condition
