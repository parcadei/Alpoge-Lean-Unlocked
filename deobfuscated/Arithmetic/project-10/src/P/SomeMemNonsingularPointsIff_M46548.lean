module
public import P.LocalIndex_M47790

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

section h_arg_10656

variable {p : ℕ} [Fact p.Prime]

def padic_point_condition_1 (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem some_mem_nonsingular_points_iff (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ nonsingularPoints_1 W ↔ ¬ padic_point_condition_1 W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' h_loc_5482 => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj h_loc_5482
  exact hP

theorem zero_mem_nonsingular_points (W : WeierstrassCurve ℤ_[p]) : 0 ∈ nonsingularPoints_1 W :=
  fun _ _ _ h => nomatch h

def padic_point_condition (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem padic_origin_satisfies_condition : padic_point_condition (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def padic_curve_set_condition (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], padic_point_condition W x₁ y₁ → padic_point_condition W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def padic_curve_subset_condition (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], padic_point_condition W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def padic_model_condition (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, padic_curve_set_condition W A) ∧ (∀ B ∈ T, padic_curve_subset_condition W B) ∧
    (∀ x y : ℤ_[p], padic_point_condition W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def padic_curve_condition_1 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem padic_weierstrass_example : padic_curve_condition_1 (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [padic_curve_condition_1, b₂, b₄, b₆, b₈, hp]

end h_arg_10656

def padic_curve_order_condition : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def padic_dvd_of_dvd_shifted_product : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def curve_prime_trace_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    padic_point_condition_1 W x₀ y₀ → ‖x - x₀‖ < 1 → padic_point_condition_1 W x y

open Classical in
def local_reduction_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ nonsingularPoints_1 W → Q ∈ nonsingularPoints_1 W → P + Q ∉ nonsingularPoints_1 W

def weierstrass_prime_hypothesis_2 : Prop := curve_prime_trace_condition → local_reduction_condition_1

def weierstrass_prime_estimate_3 : Prop := local_reduction_condition_1 → sharp_szpiro_auxiliary_condition

def padic_curve_reduction_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (padic_point_condition_1 (C • W) x y ↔ padic_point_condition_1 W X Y)

def weierstrass_local_hypothesis_2 : Prop :=
  serre_uniformity_statement → curve_prime_trace_condition → padic_curve_reduction_condition → sharp_szpiro_height_condition

def local_discriminant_condition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → localIndex_1 W = 1

def local_curve_condition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), has_reduction_type W κ →
    (∀ n, κ ≠ .h_arg_4673 n) → ∃ C : VariableChange ℤ_[p],
      HasCoefficientOrders_1 (C • W) 1 1 1 1 1 ∧ has_reduction_type (C • W) κ

def padic_curve_local_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    HasCoefficientOrders_1 W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    padic_point_condition_1 W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def padic_addition_condition : Prop := padic_curve_local_condition → add_mem_nonsingular_points_of_norm_condition

def prime_coefficient_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    HasCoefficientOrders_1 W 1 1 1 1 1 → padic_model_condition W m →
    1 ≤ localIndex_1 W ∧ localIndex_1 W ≤ m + 1

def weierstrass_prime_condition_18 : Prop := padic_curve_order_condition → padic_curve_local_condition → add_mem_nonsingular_points_of_norm_condition → prime_coefficient_condition_1

def padic_curve_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCoefficientOrders_1 W 1 1 1 1 1 →
    (has_reduction_type W .h_arg_11857 → padic_model_condition W 0) ∧ (has_reduction_type W .h_arg_12436 → padic_model_condition W 1) ∧
      (has_reduction_type W .h_arg_4618 → padic_model_condition W 2)

def padic_curve_invariant_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (has_reduction_type W .h_arg_2413 → padic_model_condition W 2) ∧
      (has_reduction_type W .h_arg_3775 → padic_model_condition W 1) ∧
      (has_reduction_type W .h_arg_14552 → padic_model_condition W 0)

def weierstrass_local_bound_6 : Prop := padic_dvd_of_dvd_shifted_product → padic_curve_invariant_condition

def padic_curve_coefficient_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    has_reduction_type W (.h_arg_5960 0) → padic_model_condition W 3

def prime_discriminant_condition : Prop := padic_dvd_of_dvd_shifted_product → padic_curve_coefficient_condition

def curve_prime_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders_1 W n →
    ∀ x y : ℤ_[p], padic_point_condition W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def star_point_condition : Prop := padic_dvd_of_dvd_shifted_product → curve_prime_bound

def padic_curve_divisibility_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders_1 W n →
    padic_curve_set_condition W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def weierstrass_reduction_condition_1 : Prop := curve_prime_bound → padic_curve_divisibility_condition

def padic_curve_congruence_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    has_reduction_type W (.h_arg_5960 n) → padic_model_condition W 3

def weierstrass_reduction_bound : Prop := curve_prime_bound → padic_curve_divisibility_condition → padic_curve_congruence_condition

def padic_curve_compatibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    has_reduction_type W (.h_arg_5960 n) → padic_model_condition W 3

def weierstrass_prime_criterion_4 : Prop := padic_dvd_of_dvd_shifted_product → curve_prime_bound → padic_curve_divisibility_condition → padic_curve_compatibility

def prime_valuation_condition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      padic_curve_condition_1 (C • W) ∧ Associated (C • W).b₈ W.Δ

def curve_prime_reduction_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), padic_curve_condition_1 W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → padic_point_condition_1 W x y → ‖x‖ < 1

def minimal_curve_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), padic_curve_condition_1 W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def weierstrass_local_criterion : Prop := padic_dvd_of_dvd_shifted_product → minimal_curve_condition

open Classical in
def local_invariant_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), padic_curve_condition_1 W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ nonsingularPoints_1 W ∨ P + Q ∈ nonsingularPoints_1 W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ nonsingularPoints_1 W)

def padic_local_curve_condition : Prop := serre_uniformity_4 → curve_prime_reduction_condition → local_invariant_condition_2

def local_exponent_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), padic_curve_condition_1 W →
    1 ≤ localIndex_1 W ∧ localIndex_1 W ≤ W.b₈.valuation

def weierstrass_local_condition_20 : Prop := padic_curve_order_condition → curve_prime_reduction_condition → minimal_curve_condition → local_invariant_condition_2 → local_exponent_condition

def prime_curve_bound : Prop := tamagawaProduct_1 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def weierstrass_reduction_hypothesis_4 : Prop := sharp_szpiro_auxiliary_condition → sharp_szpiro_uniform_bound → prime_curve_bound

end Corollaries_1
