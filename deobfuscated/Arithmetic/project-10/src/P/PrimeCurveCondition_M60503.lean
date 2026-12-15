module
public import P.LocalIndex_M47790
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

def weierstrass_prime_condition_15 : Prop := curve_prime_local_condition_1 → sharp_szpiro_condition_6

def integral_rescaling_condition : Prop := curve_local_prime_condition → exists_variable_change_reduction_type

def reduction_prime_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), has_reduction_type W κ →
    (∀ n, κ ≠ .h_arg_4673 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.reduction_multiplicity + 1) ∣ W.Δ

def prime_reduction_hypothesis : Prop := weierstrass_prime_property_1 → reduction_prime_condition

def prime_curve_condition_1 (p : ℕ) [Fact p.Prime] (κ : SzpiroCase) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], has_reduction_type W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def curve_prime_valuation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders_1 W n →
    SatisfiesStarCondition_1 W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def local_prime_model_condition : Prop :=
  prime_curve_condition_1 3 .h_arg_11857 6 ∧ prime_curve_condition_1 3 .h_arg_12436 7 ∧ prime_curve_condition_1 3 .h_arg_4618 8

def prime_curve_reduction_condition : Prop :=
  prime_curve_condition_1 3 .h_arg_2413 12 ∧ prime_curve_condition_1 3 .h_arg_3775 13 ∧
    prime_curve_condition_1 3 .h_arg_14552 14

def reduction_order_condition : Prop := ∀ n : ℕ, prime_curve_condition_1 3 (.h_arg_5960 n) (n + 10)

def local_discriminant_condition : Prop := curve_prime_valuation_condition → reduction_order_condition

def reduction_invariant_condition : Prop :=
  prime_curve_condition_1 2 .h_arg_11857 9 ∧ prime_curve_condition_1 2 .h_arg_4618 11 ∧ prime_curve_condition_1 2 .h_arg_2413 15

def reduction_exponent_condition : Prop := prime_curve_condition_1 2 .h_arg_12436 10 ∧ prime_curve_condition_1 2 .h_arg_3775 16

def curve_local_bound : Prop := prime_curve_condition_1 2 (.h_arg_5960 0) 13 ∧ prime_curve_condition_1 2 .h_arg_14552 17

def reduction_model_condition : Prop := ∀ n : ℕ, Odd n → prime_curve_condition_1 2 (.h_arg_5960 n) (n + 13)

def two_adic_curve_condition : Prop := curve_prime_valuation_condition → reduction_model_condition

def reduction_discriminant_condition : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → prime_curve_condition_1 2 (.h_arg_5960 n) (n + 13)

def local_model_hypothesis : Prop := curve_prime_valuation_condition → reduction_discriminant_condition

def curve_prime_estimate : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ f : ℕ, f = conductorExponent_1 ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def integral_model_condition_4 : Prop :=
  curve_reduction_condition_2 → exists_variable_change_reduction_type → discr_valuation_bounds_of_reduction_type → curve_prime_estimate

def prime_power_reduction_condition : Prop := curve_prime_estimate → conductor_pos_and_dvd ∧ sharp_szpiro_bound_condition

def reduction_bound_condition : Prop := conductor_1 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def local_index_condition : Prop := curve_reduction_condition_2 → reduction_bound_condition

end Corollaries_1
