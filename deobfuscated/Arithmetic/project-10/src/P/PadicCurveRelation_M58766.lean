module
public import P.BoundedIntegerPairs_M38960

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 WeierstrassCurve

def padic_curve_relation {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def curve_prime_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def prime_curve_model_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def prime_curve_order_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasCuspAtOrigin_1 W'

def prime_curve_invariant_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCuspAtOrigin_1 W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasCoefficientOrders_1 W' 1 1 2 2 3

def prime_curve_exponent_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (HasCoefficientOrders_1 W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W →
      ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasCoefficientOrders_1 W' 1 1 2 3 4) ∧
    (HasCoefficientOrders_1 W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasCoefficientOrders_1 W' 1 2 3 3 5)

def weierstrass_prime_condition_13 : Prop := curve_prime_condition → prime_curve_model_condition → prime_curve_exponent_condition

def curve_prime_local_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders_1 W n →
    ¬ SatisfiesStarCondition_1 W n →
    ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasStarOrders_1 W' (n + 1)

def star_orders_condition : Prop := curve_prime_condition → curve_prime_local_condition

def weierstrass_prime_property_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders_1 W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def curve_local_prime_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧
      ((∃ κ, has_reduction_type W' κ) ∨ HasCoefficientOrders_1 W' 1 2 3 4 6)

def local_reduction_condition : Prop := prime_curve_order_condition → prime_curve_invariant_condition → prime_curve_exponent_condition → curve_prime_local_condition → weierstrass_prime_property_1 → curve_local_prime_condition

def weierstrass_prime_bound_7 : Prop := curve_local_prime_condition → curve_prime_asymptotic_estimate

def curve_prime_cusp_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), padic_curve_relation W W' →
    HasCuspAtOrigin_1 W → HasCuspAtOrigin_1 W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def curve_prime_invariant_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), padic_curve_relation W W' →
    (HasCoefficientOrders_1 W 1 1 2 2 3 → HasCoefficientOrders_1 W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W → (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W') ∧
    (HasCoefficientOrders_1 W 1 1 2 3 4 → HasCoefficientOrders_1 W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def curve_prime_coefficient_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), padic_curve_relation W W' →
    (HasCoefficientOrders_1 W 1 2 2 3 4 → HasCoefficientOrders_1 W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (HasCoefficientOrders_1 W 1 2 3 3 5 → HasCoefficientOrders_1 W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (HasCoefficientOrders_1 W 1 2 3 4 5 → HasCoefficientOrders_1 W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def curve_prime_compatibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), padic_curve_relation W W' → 1 ≤ n →
    HasStarOrders_1 W n → HasStarOrders_1 W' n → SatisfiesStarCondition_1 W n → SatisfiesStarCondition_1 W' n

def curve_prime_bound_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase),
    padic_curve_relation W W' → has_reduction_type W κ →
    (∀ κ' : SzpiroCase, has_reduction_type W' κ' → κ = κ') ∧ ¬ HasCoefficientOrders_1 W' 1 2 3 4 6

def reduction_uniqueness_condition : Prop :=
  curve_prime_cusp_condition → curve_prime_invariant_condition → curve_prime_coefficient_condition → curve_prime_compatibility → curve_prime_bound_condition

def weierstrass_reduction_condition_2 : Prop := curve_prime_bound_condition → curve_prime_asymptotic_comparison

def prime_curve_discriminant_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), W.Δ ≠ 0 →
    has_reduction_type W κ → κ.reduction_multiplicity ≤ W.Δ.valuation + 1

def weierstrass_prime_ideal_condition : Prop := weierstrass_prime_property_1 → prime_curve_discriminant_condition

def prime_invariant_condition : Prop := curve_prime_asymptotic_comparison → prime_curve_discriminant_condition → curve_reduction_condition_2

def curve_prime_divisibility_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .h_arg_5960 n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → has_reduction_type W κ → has_reduction_type W' κ

def curve_prime_reduction_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), weierstrass_invariant A B ≠ 0 →
    IsModelOf_1 W ((curve_of_invariants A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * weierstrass_invariant A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * weierstrass_invariant A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * weierstrass_invariant A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], IsModelOf_1 W' ((curve_of_invariants A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (weierstrass_invariant A B : ℤ_[p]) = W.Δ * (weierstrass_invariant A' B' : ℤ_[p])

def local_discriminant_condition_1 : Prop :=
  curve_prime_reduction_condition_1 → curve_prime_divisibility_condition_1 → weierstrass_prime_property_1 → prime_family_bound_spec local_discriminant_exponent

def curve_prime_divisibility_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase),
    W.Δ ≠ 0 → has_reduction_type W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.reduction_multiplicity = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.reduction_multiplicity = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.reduction_multiplicity = W.Δ.valuation + 1)

def prime_curve_minimality_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase),
    (∀ n, κ ≠ .h_arg_4673 n) → (∀ n, κ ≠ .h_arg_5960 (n + 1)) → W.Δ ≠ 0 → has_reduction_type W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.reduction_multiplicity + 1

def prime_curve_local_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    HasStarOrders_1 W n → SatisfiesStarCondition_1 W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def padic_divisibility_condition : Prop := prime_curve_minimality_condition → prime_curve_local_condition → weierstrass_prime_property_1 → curve_prime_divisibility_condition

def curve_prime_valuation_condition_1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, prime_pair_condition p A B → weierstrass_invariant A B ≠ 0 →
    local_discriminant_exponent p A B = local_prime_count p A B

def prime_model_condition : Prop := curve_prime_asymptotic_estimate → curve_prime_divisibility_condition → curve_prime_valuation_condition_1

def local_conductor_condition : Prop := curve_prime_valuation_condition_1 → curve_prime_asymptotic_limit

def curve_prime_local_condition_1 : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), conductor_1 (C • E) = conductor_1 E

def prime_model_condition_1 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, szpiro_pair_condition A B ∧ weierstrass_invariant A B ≠ 0 ∧
    szpiro_curve_data (curve_of_invariants A B) = szpiro_curve_data E

def weierstrass_prime_condition_2 : Prop :=
  ∀ A B A' B' : ℤ, szpiro_pair_condition A B → szpiro_pair_condition A' B' →
    szpiro_curve_data (curve_of_invariants A B) = szpiro_curve_data (curve_of_invariants A' B') → A = A' ∧ B = B'

def curve_prime_order_condition : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => szpiro_curve_data (curve_of_invariants q.1 q.2))
    (bounded_integer_pairs_1 local_discriminant_exponent X) (szpiro_height_ball X)

def weierstrass_valuation_condition_8 : Prop :=
  prime_model_condition_1 → weierstrass_prime_condition_2 → curve_prime_local_condition_1 → curve_prime_asymptotic_limit →
    curve_prime_order_condition

end Corollaries_1.ConductorCount_1
