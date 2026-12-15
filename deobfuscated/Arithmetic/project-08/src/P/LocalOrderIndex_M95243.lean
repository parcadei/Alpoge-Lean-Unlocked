module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module
open scoped Classical

def integer_curve_bound (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def local_order_index {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ finite_place_order v x then integer_curve_bound k (finite_place_order v x) (finite_place_order v (x - 1728)) else 0

def weighted_log_norm_sum_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (finite_place_order w j) - 144 * finite_place_order w (p : L) + g w ≤ finite_place_order w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def polynomial_coefficient_condition_14 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ finite_place_order w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ finite_place_order w Δ) → 0 ≤ finite_place_order w (y ^ 24 / Δ ^ (2 * k)) →
      (integer_curve_bound k (finite_place_order w (c₄ ^ 3 / Δ)) (finite_place_order w (c₄ ^ 3 / Δ - 1728)) : ℤ) ≤ finite_place_order w (y ^ 24 / Δ ^ (2 * k))

def ramification_index_eq_one_away_from_prime : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def valuation_order_base_change_condition : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      finite_place_order w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * finite_place_order v x

def weierstrass_global_condition_7 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (local_order_index m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (local_order_index m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def weierstrass_height_condition_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def torsion_form_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ finite_place_order v (jInv_1 W) → (3 : ℤ) ∣ finite_place_order v W.Δ) →
    arithmetic_height (jInv_1 W) ≤ 1 / p * ht (jInv_1 W) + log p →
    (∑ᶠ v, (local_order_index (6 * p) k (jInv_1 W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (jInv_1 W) + 444 * log p →
      logarithmicRadical_1 (jInv_1 W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv_1 W) + 50 * log p

def weierstrass_model_bound_1 : Prop := weierstrass_height_condition_19 → torsion_form_condition

def modular_valuation_of_torsion_form_and_bounds : Prop :=
  weighted_log_norm_sum_bound → polynomial_coefficient_condition_14 → ramification_index_eq_one_away_from_prime → valuation_order_base_change_condition → weierstrass_global_condition_7 → torsion_form_condition →
    global_weierstrass_of_local_discriminant

end w_arith.Variants_1.is_surjective_mod_prime
