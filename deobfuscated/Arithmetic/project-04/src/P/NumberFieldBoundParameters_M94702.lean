module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Local

variable {L : Type} [Field L] [NumberField L]

noncomputable def local_invariant_bound_1 (p A : ℕ) (w : HeightOneSpectrum (𝓞 L)) (j₁ j₂ : L) : ℝ :=
  (A / p : ℝ) * (min 0 (finite_place_order w j₁ : ℝ) + min 0 (finite_place_order w j₂ : ℝ))

def local_weierstrass_bound_1 (p A N : ℕ) (ρ j₁ j₂ : L) (w : HeightOneSpectrum (𝓞 L)) (g : ℝ) : Prop :=
  local_invariant_bound_1 p A w j₁ j₂ + N * g ≤ finite_place_order w ρ

noncomputable def weierstrass_height_bound_1 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : finite_place_order v (6 * p : F) = 0 ∧
      ((0 < -finite_place_order v j ∧ -finite_place_order v j < M) ∨ (0 < finite_place_order v j ∧ ¬ (3 : ℤ) ∣ finite_place_order v j) ∨
        (0 < finite_place_order v (j - 1728) ∧ ¬ (2 : ℤ) ∣ finite_place_order v (j - 1728)))),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Local

def elliptic_reduction_condition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ρ j₁ j₂ : L) (p N A : ℕ)
    (g : HeightOneSpectrum (𝓞 L) → ℝ),
    p.Prime → 0 < N → A ≤ 10 ^ 8 * p * N → ρ ≠ 0 → (∀ w, 0 ≤ g w) →
    (∀ w, local_weierstrass_bound_1 p A N ρ j₁ j₂ w (g w)) →
    (∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) →
      (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)

open Classical in
def NumberFieldBoundParameters : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K) (σ₀ : K →+* ℂ) (p : ℕ)
    [Fact p.Prime], W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → 1000 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ) (ζ : L) (W : Fin 2 → WeierstrassCurve K)
      (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point) (τ : Fin 2 → ℍ),
      W 0 = W₁ ∧ W 1 = W₂ ∧ IsPrimitiveRoot ζ p ∧ ι.comp (algebraMap K L) = σ₀ ∧
      (W₁ = W₂ → τ 0 = τ 1 ∧ ∀ v, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      (∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) ∧
      (∀ i, ∃ Λ : PeriodPair, is_period_pair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
        (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 →
          ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
            ι (algebraMap K L (W i).b₂) / 12) ∧
      (∀ (σ : L ≃ₐ[K] L) i (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (∀ v, WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
          e i (M.mulVec v)) →
          σ ζ = ζ ^ M.det.val) ∧
      ∀ (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → prime_complex_subring p)
        (n : ℕ)
        (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p)
        (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ), CompatibleReductionLift t N A r b β n m R →
        ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det = t → ∃ ρ : L, ι ρ = R ψ (τ 0) (τ 1) ∧
          (∀ w, local_invariant_bound_1 p A w (algebraMap K L (jInv_1 W₁)) (algebraMap K L (jInv_1 W₂)) ≤
            finite_place_order w ρ) ∧
          ∀ σ : L →+* ℂ, ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ), ψ'.det = t ∧
            modular_discriminant τ₁ = σ (algebraMap K L (jInv_1 W₁)) ∧ modular_discriminant τ₂ = σ (algebraMap K L (jInv_1 W₂)) ∧
            σ ρ = R ψ' τ₁ τ₂

def weierstrass_dedekind_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p M : ℕ), W.Δ ≠ 0 →
    complex_curve_condition W σ →
    p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → ¬ mod_prime_surjectivity W p →
      (p : ℝ) ^ (1 / 4 : ℝ) * weierstrass_height_bound_1 M p (jInv_1 W) ≤
        10 ^ 36 * (ht (jInv_1 W) + log p ^ 3)

def exceptional_prime_j_estimate_reduction : Prop := dedekind_prime_ideal_condition_2 → weierstrass_dedekind_condition

def weierstrass_local_and_reduction_of_prime : Prop := dedekind_prime_ideal_condition_2 → local_weierstrass_condition_4 ∧ weierstrass_prime_fourth_root_bound

def elliptic_period_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → number_field_height_bound_with_two_constants F κ c →
    ∀ (j : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * weierstrass_height_bound_1 ⌈8 / (1 - 5 * κ / 6)⌉₊ p j ≤
        10 ^ 36 * (ht j + log p ^ 3) →
        ht j + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6)

def modular_curve_reduction_condition : Prop :=
  elliptic_period_condition → weierstrass_dedekind_condition → local_weierstrass_condition_4 → mod_prime_surjectivity_of_large_prime_1

def local_invariant_condition_1 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (j : F) : Prop :=
  finite_place_order v j < 0 ∨ (0 < finite_place_order v j ∧ ¬ (3 : ℤ) ∣ finite_place_order v j) ∨
    (0 < finite_place_order v (j - 1728) ∧ ¬ (2 : ℤ) ∣ finite_place_order v (j - 1728))

noncomputable def j_pair_height_bound {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : finite_place_order v (6 * p : F) = 0 ∧ -(M : ℤ) < finite_place_order v j₁ ∧
      -(M : ℤ) < finite_place_order v j₂ ∧ (local_invariant_condition_1 v j₁ ∨ local_invariant_condition_1 v j₂)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def weierstrass_integrality_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p M : ℕ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → weierstrass_curve_equivalence W₁ W₂ → p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → embedded_tuple_valuation_approximation W₁ W₂ p →
      (p : ℝ) ^ (1 / 4 : ℝ) * j_pair_height_bound M p (jInv_1 W₁) (jInv_1 W₂) ≤
        10 ^ 36 * (ht (jInv_1 W₁) + ht (jInv_1 W₂) + log p ^ 3)

def weierstrass_integrality_of_dedekind_prime : Prop := dedekind_prime_ideal_condition_2 → weierstrass_integrality_condition_1

def joint_j_height_log_prime_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → number_field_height_bound_with_two_constants F κ c →
    ∀ (j₁ j₂ : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * j_pair_height_bound ⌈8 / (1 - 5 * κ / 6)⌉₊ p j₁ j₂ ≤
        10 ^ 36 * (ht j₁ + ht j₂ + log p ^ 3) →
        ht j₁ + ht j₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)

end Corollaries_1
