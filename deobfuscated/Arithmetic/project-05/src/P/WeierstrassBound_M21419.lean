module
public import P.WeierstrassLogBoundOfEstimates_M77467
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries_1

open Real

def polynomial_bound_at_constant (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def weierstrass_constant_condition (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → c * weierstrass_height_1 A B ≤ binary_map_height P

def weierstrass_level_condition_1 (N : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ s : Finset (weierstrass_model A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def uniform_weierstrass_estimate_1 (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B,
    |binary_map_height P - P.naiveHeight| ≤ C₀ * weierstrass_height_1 A B

def effective_curve_bound (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ G : AddSubgroup (weierstrass_model A B), G.FG → ∀ s : Finset (weierstrass_model A B),
      (∀ P ∈ s, P ∈ G ∧ has_integral_x P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def real_curve_bound (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(weierstrass_invariant A B : ℝ)| ≤ binary_map_height P

def weierstrass_level_condition (N : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def curve_growth_condition (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ affine_point_height P

def weierstrass_bound_3 : ℕ := 15

def weierstrass_bound : ℕ := 8

def elliptic_degree_bound_1 : ℕ := 26 + 3 * weierstrass_bound_3

def weierstrass_degree_bound_2 (K : ℕ) : ℕ := 7 * K + 160

def weierstrass_cardinality_bound : ℕ := 41 + 160 * elliptic_degree_bound_1

def weierstrass_count_threshold : ℕ := 4 ^ weierstrass_cardinality_bound * (4 ^ weierstrass_cardinality_bound - 1) / 2

def weierstrass_search_bound_1 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (weierstrass_cardinality_bound + 1)), ((i + 1) * (58).factorial) ^ 2

def weierstrass_threshold : ℕ := 2 * (4 ^ (weierstrass_cardinality_bound + 1) - 1) * weierstrass_search_bound_1

def weierstrass_count_bound_1 (K : ℕ) : ℕ := 2 * weierstrass_count_threshold * weierstrass_degree_bound_2 K

def weierstrass_height_cutoff (H : ℕ) : ℕ := 7 * 9 ^ H

def curve_search_threshold (K : ℕ) : ℕ :=
  (weierstrass_height_cutoff (1 + weierstrass_bound * weierstrass_count_bound_1 K) + 1) ^ 2 * (weierstrass_count_bound_1 K + 1)

def weierstrass_search_bound (K : ℕ) : ℕ := max weierstrass_threshold (curve_search_threshold K)

noncomputable def weierstrass_scale (K : ℕ) : ℝ := 1 / (weierstrass_search_bound K : ℝ)

noncomputable def weierstrass_finite_bound (K : ℕ) : ℝ := weierstrass_scale K / 6

noncomputable def weierstrass_count_constant (K : ℕ) : ℝ := weierstrass_scale K / 78

def weierstrass_computability_index : ℕ := 160 * elliptic_degree_bound_1 + 2

def curve_degree_bound (K : ℕ) : ℕ := 20 * 4 ^ (weierstrass_computability_index - 1) * weierstrass_degree_bound_2 K

def elliptic_complexity_bound (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ weierstrass_computability_index))
    (weierstrass_height_cutoff (weierstrass_bound * curve_degree_bound K))

def elliptic_height_bound (K : ℕ) : ℕ :=
  2 * ((elliptic_complexity_bound K + 1) * (elliptic_complexity_bound K + 1) * (2 * 4 ^ elliptic_complexity_bound K)) + 1

def curve_height_cutoff (K c : ℕ) : ℕ :=
  max (4 * (c + weierstrass_bound) * weierstrass_search_bound K + 1) (elliptic_height_bound K ^ 2)

def finite_weierstrass_condition_1 : Prop :=
  ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_constant_condition (weierstrass_scale K)

def computable_weierstrass_estimate : Prop :=
  ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → real_curve_bound (weierstrass_finite_bound K)

def finite_weierstrass_condition : Prop :=
  ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_level_condition (elliptic_complexity_bound K)

def weierstrass_effectivity : Prop :=
  ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_level_condition_1 (elliptic_height_bound K)

def weierstrass_finite_search : Prop :=
  ∀ K c : ℕ, szpiro_pair_power_inequality (1 / 50) K → polynomial_bound_at_constant c →
    effective_curve_bound (curve_height_cutoff K c)

def weierstrass_search_condition : Prop :=
  ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → curve_growth_condition (weierstrass_count_constant K)

def effective_weierstrass_bound : Prop := uniform_weierstrass_estimate_1 weierstrass_bound

def weierstrass_finite_family_condition : Prop :=
  Computable weierstrass_search_bound ∧ Computable elliptic_complexity_bound ∧ Computable elliptic_height_bound ∧
    Computable₂ curve_height_cutoff

end Corollaries_1
