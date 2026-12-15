module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups ModularForm Manifold Classical

def embedded_tuple_valuation_approximation {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e₁ e₂, torsion_basis_condition_1 W₁ p e₁ ∧ torsion_basis_condition_1 W₂ p e₂ ∧
    ∀ σ a b, galois_action_on_points W₁ σ (e₁ a) = e₁ b → galois_action_on_points W₂ σ (e₂ a) = e₂ b

def weierstrass_curve_relation_1 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (φ : weierstrass_representation_space W₁ →+ weierstrass_representation_space W₂) (f g : Polynomial F), Finite φ.ker ∧
    (∀ σ P, φ (galois_action_on_points W₁ σ P) = galois_action_on_points W₂ σ (φ P)) ∧ ∀ P, φ P ≠ 0 →
      Polynomial.aeval (P.xRep 0) g ≠ 0 ∧
        (φ P).xRep 0 * Polynomial.aeval (P.xRep 0) g = Polynomial.aeval (P.xRep 0) f

def weierstrass_curve_relation {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair) (α : F), is_period_pair (W₁.map σ) L₁ ∧
    is_period_pair (W₂.map σ) L₂ ∧ α ≠ 0 ∧ ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice

def weierstrass_relation_implication : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    weierstrass_curve_relation W₁ W₂ → weierstrass_curve_relation_1 W₁ W₂

def weierstrass_curve_equivalence {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair), is_period_pair (W₁.map σ) L₁ → is_period_pair (W₂.map σ) L₂ →
    ∀ α : ℂ, (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0

def weierstrass_height_bound_3 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → weierstrass_curve_equivalence W₁ W₂ → embedded_tuple_valuation_approximation W₁ W₂ p →
      (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv_1 W₁) + ht (jInv_1 W₂)) ^ γ

def complex_curve_condition {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* ℂ) : Prop :=
  ∀ L : PeriodPair, is_period_pair (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def number_field_height_bound_with_two_constants (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * logarithmicRadical_1 x + c

noncomputable def weierstrass_bound_1 (d : ℕ) (D κ c : ℝ) : ℝ :=
  (10 ^ 50 * d ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2) ^ (640 * d)

def mod_prime_surjectivity_of_large_prime_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → number_field_height_bound_with_two_constants F κ c →
    ∀ (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 → complex_curve_condition W σ → p.Prime →
      weierstrass_bound_1 (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → mod_prime_surjectivity W p

def uniform_weierstrass_height_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → number_field_height_bound_with_two_constants F κ c →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      weierstrass_bound_1 (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → embedded_tuple_valuation_approximation W₁ W₂ p → weierstrass_curve_relation_1 W₁ W₂

noncomputable def weierstrass_height_bound (d : ℕ) (D h : ℝ) : ℝ :=
  (10 ^ 12 * d ^ 7 * 2 ^ d * 144 ^ (2 * d) * D ^ 8 * (h + 1) ^ 2) ^ (4 * d)

def local_weierstrass_condition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 →
    complex_curve_condition W σ → p.Prime → ¬ mod_prime_surjectivity W p → (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
      weierstrass_height_bound (finrank ℚ F) |(NumberField.discr F : ℝ)| (ht (jInv_1 W)) * (ht (jInv_1 W) + log p ^ 3)

def weierstrass_prime_fourth_root_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) (h : ℝ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → weierstrass_curve_equivalence W₁ W₂ → p.Prime → embedded_tuple_valuation_approximation W₁ W₂ p → h = ht (jInv_1 W₁) + ht (jInv_1 W₂) →
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
        weierstrass_height_bound (finrank ℚ F) |(NumberField.discr F : ℝ)| h * (h + log p ^ 3)

noncomputable def modular_discriminant (τ : ℍ) : ℂ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

def PrescribedLocalFactors (X : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℍ) : Prop :=
  0 < X.det ∧ (X 0 0 : ℂ) * τ₁ + X 0 1 = (X 1 0 * τ₁ + X 1 1) * τ₂

def modular_vanishing_condition (f : ℍ → ℍ → ℂ) (τ₁ τ₂ : ℍ) (μ : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ → dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ →
    ‖f z₁ z₂‖ ≤ C * ρ ^ μ

variable {p : ℕ} [Fact p.Prime]

def ideal_relation_condition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∨ ∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ

def is_matrix_lift (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

def has_fourier_expansion_2 (p A : ℕ) (f : ℍ → ℂ) (φ : ℕ → ℂ) : Prop :=
  MDiff f ∧ ∀ τ : ℍ, HasSum (fun n => φ n * Function.Periodic.qParam p τ ^ n)
    (Function.Periodic.qParam p τ ^ A * f τ)

structure CompatibleReductionLift (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → prime_complex_subring p) (n : ℕ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p)
    (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ i, has_fourier_expansion_2 p A (b i) fun k => β i k
  modular_reindex : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : prime_complex_subring p ≃+* prime_complex_subring p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  filtration_transport_of_isometry : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  filtered_independent_frame : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, is_matrix_lift ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : prime_complex_subring p) (G : MvPowerSeries (Fin 2) (prime_complex_subring p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N)
  order : ∀ ψ (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)), ψ.det = t →
    (∀ X ∈ s, is_matrix_lift ψ X ∧ PrescribedLocalFactors X τ₁ τ₂ ∧ -X ∉ s) → ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ →
      dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ → ‖R ψ z₁ z₂‖ ≤ C * ρ ^ (N * s.card)
  ne_zero : ∀ ψ τ₁ τ₂, ψ.det = t → (∀ X, PrescribedLocalFactors X τ₁ τ₂ → ideal_relation_condition ψ X →
    ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) → R ψ τ₁ τ₂ ≠ 0
  size : ∀ ψ τ₁ τ₂, ψ.det = t → log ‖R ψ τ₁ τ₂‖ ≤
    10 ^ 30 * N * (log⁺ ‖modular_discriminant τ₁‖ + log⁺ ‖modular_discriminant τ₂‖ + log p ^ 3)

def dedekind_prime_ideal_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 37 ≤ p → t ≠ 0 → ∃ N A r b β n m R, CompatibleReductionLift t N A r b β n m R

end Corollaries_1
