module
public import P.ExistsRefinedRationalUltrascale_M17813
public import P.InvariantPairApproximation_M30483
public import P.GaloisPrimeWeight_M29208
public import P.ConcatenateIntervalsBound_M60849

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ultrascale_ball_condition (w : FlatUltrafilterModel L) (c₁ k : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (sc' : RationalUltrascale) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.ball_scale_condition c₁ sc' g

structure RankOneComparisonData (w : FlatUltrafilterModel L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (add_le_pow_add_succ : κ → ℕ)
    [∀ α, NeZero (add_le_pow_add_succ α)] (representation_mem_of_pair : ℕ) [NeZero representation_mem_of_pair] where
  sc : RationalUltrascale
  sc₁ : RationalUltrascale
  g : FiniteSetWithZeroAndFinset
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  log_terms_le_fractional_powers : w.ball_scale_condition c sc g
  log_bound_6 : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : PadicComplexValuation L
  underlying_prime_eq : p₀.1.P = q₀
  ideal_factor_eq_one : (q₀ : ℕ) ∈ exceptional_primes L
  modulus_le_two_mul_pow : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  exists_common_period_mod_ideal : κ → Tow_100 g Lp
  iA : κ → ℕ
  is_term_binary_apply : κ → ℕ
  filtration_mono : g.K ≤ 2 * Lp
  exp_eta_le_discounted_base : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K
  eq_one_on_interval : ∀ α i, iA α ≤ i → i < is_term_binary_apply α → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 1
  eq_zero_of_cutoff_le : ∀ α i, is_term_binary_apply α ≤ i → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 0
  period_index_le : ∀ α, (exists_common_period_mod_ideal α).n ≤ sc.n
  Qs : Finset Nat.Primes
  prime_power_window_spec : ∀ Q ∈ Qs, Num_100 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (is_term_binary_apply α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  factor_eq_prime_prod : ∀ α, add_le_pow_add_succ α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  eq_mul_factor : ∀ α, representation_mem_of_pair = add_le_pow_add_succ α * v' α
  prime_power_scale_le : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((exists_common_period_mod_ideal α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  scale_pow_le_1 : sc.T ^ c ≤ (v₁ : ℝ)
  scale_le_prod : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  card_mul_log_le : (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair ≤ z
  valuation_bound_of_transcendental_ratio : z ≤ sc.T
  unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation sc₁ 1 (add_le_pow_add_succ α) (g.ball_pair_weight (iA α) (is_term_binary_apply α))
  JB : ∀ α, w.InvariantPairApproximation sc σ representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α))
  R : ℝ
  ana_102 : ℝ
  int_104 : ℝ
  ε : ℝ
  analytic_set_condition : w.uniform_pair_approximation unit_scale_pair_approx R ana_102 ε
  modular_set_condition_1 : w.uniform_pair_approximation JB R int_104 ε
  one_le_radius : 1 ≤ R
  pow_le_beta : R ^ c ≤ g.β
  analytic_bound_le_scale : ana_102 ≤ sc.G
  module_bound_le_scale : int_104 ≤ sc.G
  epsilon_nonneg : 0 ≤ ε
  epsilon_le_one_div_hundred : ε ≤ 1
  Ps : Finset (PadicComplexValuation L)
  frobenius_at_places : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.extension_set_of_finset < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (is_term_binary_apply α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → PadicComplexValuation L → ℝ
  valuation_weight_1 : PadicComplexValuation L → ℝ
  scale_eq_zero_or_bounded : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  valuation_map_le_one_of_mem : ∀ α p, s α p ≤ valuation_weight_1 p
  weight_nonneg_2 : ∀ p, 0 ≤ valuation_weight_1 p
  a₂ : ℝ
  beta_div_scale_le : g.β / sc.T ≤ a₂
  second_parameter_le_beta_mul : a₂ ≤ g.β * sc.T
  exp_cutoff_le : ∀ α, g.β * Real.exp (is_term_binary_apply α * g.η) ≤ a₂
  sc' : RationalUltrascale
  rational_scale : RationalUltrascale
  ultrascale : RationalUltrascale
  rational_ultrascale_2 : RationalUltrascale
  inner' : ultrascale_ball_condition w c₁ 20 sc g sc'
  local_valuation_condition_30 : ultrascale_ball_condition w c₁ k sc g ultrascale
  n₁' : rational_scale.n = 1
  ω₁' : rational_scale.ω = sc'.ω
  T₁' : rational_scale.T = sc'.T
  e₁' : rational_scale.e = sc'.e
  τ₁' : rational_scale.τ = sc'.τ
  group_eq : rational_scale.G = sc'.G
  loe_100 : rational_scale.lo = sc'.lo
  Y₁' : rational_scale.Y = sc'.Y
  dimension_eq_one : rational_ultrascale_2.n = 1
  omega_eq : rational_ultrascale_2.ω = ultrascale.ω
  scale_eq_3 : rational_ultrascale_2.T = ultrascale.T
  exponent_eq : rational_ultrascale_2.e = ultrascale.e
  tau_eq : rational_ultrascale_2.τ = ultrascale.τ
  group_eq_1 : rational_ultrascale_2.G = ultrascale.G
  lower_cutoff_eq : rational_ultrascale_2.lo = ultrascale.lo
  height_eq : rational_ultrascale_2.Y = ultrascale.Y
  N : ℕ
  period_index_pos : 0 < N
  eight_le_level : sc'.T ^ c₁ ≤ N
  period_index_le_exp : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end com_125.Field.Quantitative_1
