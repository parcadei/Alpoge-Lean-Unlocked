module
public import P.SharpInequalityAt_M24050

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def finite_place_order (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def log_residue_norm (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def local_height_term_1 (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (finite_place_order v x : ℝ) - b * max 0 (finite_place_order v (x - 1) : ℝ) - c * max 0 (-(finite_place_order v x) : ℝ))

def local_weierstrass_weight (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), local_height_term_1 a b c v x * log_residue_norm v) / finrank ℚ F

def IntegralAt_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def iterated_derivative_bound (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt_1 v (C • W) ∧ v.valuation F (C • W).Δ = 1

def weierstrass_place_condition_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt_1 v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def condExp_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if iterated_derivative_bound v W then 0 else if weierstrass_place_condition_1 v W then 1 else 2

def projective_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if iterated_derivative_bound v W then 0 else 1) * log_residue_norm v) / finrank ℚ F

def weierstrass_local_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp_1 v W : ℝ) * log_residue_norm v) / finrank ℚ F

def local_weierstrass_exponent (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, IntegralAt_1 v (C • W) ∧
    finite_place_order v (C • W).Δ = n}

def weierstrass_global_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_weierstrass_exponent v W : ℝ) * log_residue_norm v) / finrank ℚ F

end w_arith.IntegralWeierstrassModels_2
