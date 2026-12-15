import P.EtaleSolution_M71087

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField IsDedekindDomain Module

def log_discriminant (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def recursive_complexity_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + log_discriminant F)

def arithmetic_approximation_bound (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    AbcStatement_1.ht x ≤ (1 + ε) * AbcStatement_1.logarithmicRadical_1 x + recursive_complexity_bound B F

def vojta_uniform_bound (B : ℕ → ℕ) : Prop := ∀ n : ℕ, arithmetic_approximation_bound (1 / (n + 1)) (B n)

def vojta_bound_condition (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement_1.EtaleSolution d (1 / (n + 1)) (A n)

def AllDegrees_1 : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, AbcStatement_1.EtaleSolution d ε A

def vojta_conjecture_4 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ vojta_bound_condition A

def local_polynomial_height_1 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def polynomial_height_estimate (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + recursive_complexity_bound B F ≤ AbcStatement_1.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement_1.ht ((a : F) / b) ≤ local_polynomial_height_1 q G a b

def vojta_bound_condition_3 (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → polynomial_height_estimate q (1 / (n + 1)) (B q n)

def uniform_vojta_estimate : Prop := ∀ n B : ℕ, polynomial_height_estimate 3 (1 / ((n + 1 : ℕ) + 1)) B → arithmetic_approximation_bound (1 / (n + 1)) B

def complexity_le_factorial_discriminant_bound : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  recursive_complexity_bound B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def dedekind_factorial_bound_context_condition : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ log_discriminant F ∧
  (∀ B B' : ℕ, B ≤ B' → recursive_complexity_bound B F ≤ recursive_complexity_bound B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ recursive_complexity_bound B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + log_discriminant F) ≤ recursive_complexity_bound B F) ∧
  ∀ B c : ℕ, c * recursive_complexity_bound B F ≤ recursive_complexity_bound (c * B) F

theorem dedekind_factorial_bound (h : complexity_le_factorial_discriminant_bound) {B : ℕ → ℕ} (hB : vojta_uniform_bound B) :
    vojta_bound_condition fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end w_arith.AllDegreesForm_1
