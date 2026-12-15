import P.PolynomialSizeBounds_M73592
import P.SumPullbackEqOfBilinearFormEq_M29184

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height IsDedekindDomain Filter V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1

variable {M r s : ℕ}

def derivation_height (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : ENNReal :=
  limsup (fun m : ℕ => X.n.factorial * (Module.rank ℚ (Submodule.span ℚ {f | X.Wei_100 B m 0 f})).toENat /
    (m : ENNReal) ^ X.n) atTop

def has_negligible_height {N : ℕ} (S : Set (Space_1 N)) (c : ℝ) : Prop := ∀ f : ℂ → Space_1 N, DifferentiableOn ℂ f (Metric.ball 0 1) →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S) → measurable_fiber_integral_sum (f 0) (deriv f 0) ≤ c

def value_1 {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def IsForm_1 (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ Bounded_1 g P

def con_100 {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, value_1 θ y (E i) = 0) ∧ ∃ j, value_1 θ y (B j) ≠ 0}

def boundary_1 {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (value_1 θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

variable (G : ℕ → ℕ)

def height_exceptional_set_property : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data_1 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : EquivariantResidueModel M, 0 < X.n → Specialises_1 X.x y → (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      1 ≤ g * derivation_height X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count_1 B e y + Real.log |(discr F : ℝ)|)

def bombieri_lang_height_condition_16 : Prop := ∀ (g M r s : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ), M + r ≤ g → (∀ i, IsForm_1 g (a i) (E i)) →
  (∀ j, IsForm_1 g (e j) (B j)) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
    Exceptional_1 g ![(θ : F)] → has_negligible_height (con_100 (σ θ) E B) g → ∀ y ∈ con_100 (θ : F) E B,
      logHeight y ≤ G (g + finrank ℚ F) * (1 + boundary_1 (θ : F) B e y + Real.log |(discr F : ℝ)|)

def ExplicitInequalities_1 : Prop := Computable (jump_1^[2] const) ∧ height_exceptional_set_property (jump_1^[2] const) ∧ bombieri_lang_height_condition_16 (jump_1^[2] const)

end w_arith.Brody_1
