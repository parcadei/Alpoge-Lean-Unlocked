module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module
open scoped MatrixGroups Classical

def weierstrass_torsion_condition_1 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, torsion_basis_condition_1 W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    galois_action_on_points W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def weierstrass_degree_bound (c γ d A D : ℕ) : ℕ :=
  curve_level_bound + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def curve_bound_condition (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrass_curve_condition_1 W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → weierstrass_torsion_condition_1 W p

def uniform_level_bound_2 (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → weierstrass_curve_condition_1 W → p.Prime → B < p → weierstrass_torsion_condition_1 W p

def torsion_condition_of_mod_prime_surjectivity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → mod_prime_surjectivity W p → weierstrass_torsion_condition_1 W p

def weierstrass_arithmetic_of_reduction : Prop := elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_reduction_hypothesis_3 → torsion_condition_of_mod_prime_surjectivity

def weierstrass_number_field_condition_12 : Prop :=
  dedekind_weierstrass_hypothesis_2 → torsion_condition_of_mod_prime_surjectivity → ∀ (c γ : ℕ) (A : ℕ → ℕ), weierstrass_bound_at c γ →
    (∀ d, EtaleSolution d (1 / 100) (A d)) → curve_bound_condition (fun d D => weierstrass_degree_bound c γ d (A d) D) ∧
      uniform_level_bound_2 (weierstrass_degree_bound c γ 1 (A 1) 1)

def weierstrass_height_condition_10 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (jInv_1 W) → weierstrass_curve_condition_1 W) ∧ ¬ weierstrass_curve_condition_1 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end Corollaries_1
