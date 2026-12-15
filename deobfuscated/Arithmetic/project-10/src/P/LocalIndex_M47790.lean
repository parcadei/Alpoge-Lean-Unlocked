module
public import P.Conductor_M72228
public import P.SizeRoot_M66928

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Corollaries_1.ConductorCount_1 Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def sharp_szpiro_condition_6 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ IsGloballyMinimal_1 W ∧ conductor_1 (W.baseChange ℚ) = conductor_1 E

def conductor_pos_and_dvd : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    1 ≤ conductor_1 (W.baseChange ℚ) ∧ weierstrass_conductor_1 W ∣ conductor_1 (W.baseChange ℚ)

def sharp_szpiro_bound_condition : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    conductor_1 (W.baseChange ℚ) ∣ 1728 * weierstrass_conductor_1 W

def nonsingularPoints_1 {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def localIndex_1 {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (nonsingularPoints_1 W)).index

noncomputable def tamagawaProduct_1 (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    localIndex_1 (W.baseChange ℤ_[p])

def local_index_and_tamagawa_product_bounds : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ localIndex_1 (W.baseChange ℤ_[p]) ∧
      localIndex_1 (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    tamagawaProduct_1 W ≤ W.Δ.natAbs.divisors.card

def sharp_szpiro_conjecture_6 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimal_1 W → ∀ N : ℕ, N = conductor_1 (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ sizeRoot_1 ε K N ^ 12 ∧
      faltingsHeightInt_1 W ≤ log (sizeRoot_1 ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct_1 W : ℝ) ≤ (2 * k) ^ 2 ^ k * sizeRoot_1 ε K N ^ (12 / k : ℝ)

def sharp_szpiro_inequality_1 : Prop :=
  weierstrass_curve_condition_3 → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W → ∀ N : ℕ, N = conductor_1 (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), cusp_form_matches_curve W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * sizeRoot_1 ε K N ^ 2

def exists_variable_change_reduction_type : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∃ (C : VariableChange ℤ_[p]) (κ : SzpiroCase), C.u = 1 ∧ has_reduction_type (C • W.baseChange ℤ_[p]) κ

def discr_valuation_bounds_of_reduction_type : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), W.Δ ≠ 0 → has_reduction_type W κ →
    (∀ n, κ ≠ .h_arg_4673 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.reduction_multiplicity + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.reduction_multiplicity + 1 + padicValNat p 1728

def sharp_szpiro_auxiliary_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (nonsingularPoints_1 W) : Set _) = nonsingularPoints_1 W

def sharp_szpiro_height_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    localIndex_1 (C • W) = localIndex_1 W

def add_mem_nonsingular_points_of_norm_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    HasCoefficientOrders_1 W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ nonsingularPoints_1 W

def local_index_bounds_of_reduction_multiplicity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), W.Δ ≠ 0 → has_reduction_type W κ →
    (∀ n, κ ≠ .h_arg_4673 n) → 1 ≤ localIndex_1 W ∧ localIndex_1 W ≤ min 4 κ.reduction_multiplicity

def sharp_szpiro_bound : Prop := sharp_szpiro_height_condition → add_mem_nonsingular_points_of_norm_condition → local_index_bounds_of_reduction_multiplicity

def sharp_szpiro_uniform_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), has_reduction_type W (.h_arg_4673 n) →
    1 ≤ localIndex_1 W ∧ localIndex_1 W ≤ max n 1

def sharp_szpiro_uniform_condition : Prop := sharp_szpiro_height_condition → serre_uniformity_4 → sharp_szpiro_uniform_bound

def sharp_szpiro_conjecture_21 : Prop :=
  exists_variable_change_reduction_type → discr_valuation_bounds_of_reduction_type → sharp_szpiro_height_condition → local_index_bounds_of_reduction_multiplicity → sharp_szpiro_uniform_bound →
    local_index_and_tamagawa_product_bounds

def sharp_szpiro_condition_8 : Prop :=
  conductor_1 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    tamagawaProduct_1 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end Corollaries_1
