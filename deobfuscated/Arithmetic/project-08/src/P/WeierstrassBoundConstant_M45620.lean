module

public import P.AckermannIntermediateFieldBound_M60054

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def weierstrass_bound_constant : ℕ := 2 ^ 51

def weierstrass_power_of_two_bound : ℕ := 2 ^ 62

def local_weierstrass_hypothesis : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def local_height_bound_3 (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def dedekind_curve_height_hypothesis : Prop := local_weierstrass_hypothesis → local_height_bound_3 weierstrass_bound_constant

def local_order_bound (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖torsion_point_invariant W p T‖

def dedekind_curve_prime_hypothesis : Prop :=
  sharp_szpiro_conjecture_4 → period_torsion_invariant_factorization → local_height_bound_3 weierstrass_bound_constant → sharp_szpiro_conjecture →
    local_order_bound weierstrass_power_of_two_bound

def local_prime_bound_2 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_representation_space W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (jInv_1 W)‖ * ‖σ ρ‖

def modular_reduction_condition : Prop :=
  torsion_invariant_map_compatibility → ∀ C : ℕ, local_order_bound C → local_prime_bound_2 C

def joint_local_bound (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, local_residue_condition p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      arithmetic_height j ≤ 2 / (p + 1) * ht j + C

def dedekind_curve_local_hypothesis : Prop := dedekind_field_bound → joint_local_bound weierstrass_power_of_two_bound combined_arithmetic_bound

def local_discriminant_bound_1 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), finite_place_order v j < 0 → (p : ℤ) ∣ finite_place_order v j ∨
      -((p : ℤ) ^ 2 - 1) * finite_place_order v j ≤ 12 * finite_place_order v (p : F)) →
      arithmetic_height j ≤ 1 / p * ht j + C

def torsion_reduction_condition_1 : Prop := dedekind_field_bound → local_discriminant_bound_1 combined_arithmetic_bound

def local_invariant_bound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_representation_space W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) →
      arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + C

def local_torsion_bound_1 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T) →
      arithmetic_height (jInv_1 W) ≤ 1 / p * ht (jInv_1 W) + C

def torsion_action_condition_2 : Prop :=
  dedekind_curve_hypothesis_2 → arithmetic_geometry_condition_30 → torsion_basis_product_formula → serre_uniformity_question_2 →
    ∀ C : ℕ, local_invariant_bound C → local_torsion_bound_1 C → uniform_conductor_bound C

def dedekind_curve_global_hypothesis : Prop :=
  uniform_conductor_bound combined_arithmetic_bound → log_tame_conductor_le_and_height_nonneg → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, szpiro_height_bound_1 d (1 / 3600) (A d 3599)) → j_height_bound_of_nonsurjective_mod_prime (affine_weierstrass_degree_bound A)

def dedekind_curve_uniformity_hypothesis : Prop :=
  ∀ A : ℕ → ℕ → ℕ, j_height_bound_of_nonsurjective_mod_prime (affine_weierstrass_degree_bound A) → uniform_model_height_condition (ackermann_intermediate_field_bound A)

def uniform_local_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    bounded_field_element_condition (finrank ℚ F) (degree_weierstrass_height_bound (finrank ℚ F) H) x

def arithmetic_curve_bound : Prop := dedekind_field_bound → uniform_local_bound

def uniform_weierstrass_bound_1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | bounded_field_element_condition d c x}.encard ≤ polynomial_complexity d c

def weierstrass_galois_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → IntegralAt_1 v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → condExp_1 v W ≤ 1

def local_global_condition : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → elliptic_curve_height (W.baseChange ℚ) = 0

def arithmetic_model_bound : Prop := weierstrass_galois_condition → local_global_condition

def arithmetic_curve_hypothesis : Prop :=
  local_global_condition → ∀ B : ℕ → ℕ, j_height_bound_of_nonsurjective_mod_prime B → bounded_weierstrass_reduction (3 ^ B 1)

def dedekind_curve_discriminant_hypothesis : Prop :=
  ∀ M : ℕ, bounded_weierstrass_reduction M → weierstrass_threshold_condition (M + 1)

def uniform_weierstrass_condition : Prop :=
  galois_torsion_condition → uniform_conductor_bound combined_arithmetic_bound → ∀ k : ℕ, 1 ≤ k → szpiro_bound_with_loss_and_constant (1 / 83) k →
    weierstrass_threshold_condition (scaled_thirteenth_power_bound k + 1)

end Corollaries_1.WeierstrassArithmetic_3
