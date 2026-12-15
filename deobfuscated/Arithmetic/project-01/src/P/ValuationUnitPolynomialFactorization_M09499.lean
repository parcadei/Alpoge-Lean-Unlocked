module
public import P.GoodReduction_M89174

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.ideal_class_bound_1
open NumberField IsDedekindDomain

def aeval_valuation_eq_max_coeff_valuation : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (n : ℕ) (u : Fin n → K)
    (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K), valuation_extension_data_1 w u O →
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    (∀ q : L, q ≠ 0 → w.valuation L q < 1 →
      ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K q)⁻¹ ∈ O) →
    ∀ P : MvPolynomial (Fin n) L, P ≠ 0 → ∃ d, P.coeff d ≠ 0 ∧
      (∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d)) ∧
      O.valuation (MvPolynomial.aeval u P) = O.valuation (algebraMap L K (P.coeff d))

def valuation_unit_polynomial_factorization : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring K) (π : F) (θ : K)
    (g : Polynomial F), π ≠ 0 →
    (∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K π)) →
    g.Monic → (∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1) → Polynomial.aeval θ g = 0 →
    O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 →
    ∀ h : Polynomial F, (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      O.valuation (Polynomial.aeval θ h) < 1 →
      ∃ t r : Polynomial F, (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (r.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧
        Polynomial.aeval θ t * Polynomial.aeval θ h = algebraMap F K π * Polynomial.aeval θ r

def exists_polynomial_small_value_unit_derivative : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring K) (θ : K)
    (g : Polynomial F), g.Monic → (∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1) →
    Polynomial.aeval θ g = 0 → O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 →
    (∀ x ∈ O, ∃ h t : Polynomial F, (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h) →
    ∀ x ∈ O, ∃ q : Polynomial F, (∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval x q) < 1 ∧
      O.valuation (Polynomial.aeval x (Polynomial.derivative q)) = 1

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.ideal_class_bound_1
