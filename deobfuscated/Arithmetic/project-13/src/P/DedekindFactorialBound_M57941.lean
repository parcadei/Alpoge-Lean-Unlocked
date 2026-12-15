import P.EtaleSolution_M71087

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField IsDedekindDomain Module

def log_discriminant (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def recursive_complexity_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + log_discriminant F)

def vojta_bound_condition (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement_1.EtaleSolution d (1 / (n + 1)) (A n)

def local_polynomial_height_1 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end w_arith.AllDegreesForm_1
