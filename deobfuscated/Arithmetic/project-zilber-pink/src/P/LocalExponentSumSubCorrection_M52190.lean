module
public import P.RationalUltrascale_M24752
public import P.PrimeScale_M40988

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def FiniteSetWithZeroAndFinset.is_ball_bound (g : FiniteSetWithZeroAndFinset) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.tendsto_centered_value_log i, ∀ μ' ∈ g.tendsto_centered_value_log i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) → a m μ = 0

def ValuativeRankOneBounds.local_exponent_sum_sub_correction {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def galois_equivariant_approximation_condition : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : indexed_polynomial_family_parameter_condition) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.BoundedFiltration (lam ^ c) Y → ω.complex_realization_condition Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.EquivariantApproximation ω q n (bal_100 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def galois_field_measure_condition : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), AdmissibleScale c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.EquivariantApproximation sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def galois_measure_condition_2 : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals) (R D ε : ℝ), w.uniform_pair_approximation J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (valuation_weight_1 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ valuation_weight_1 P) → (∀ P, 0 ≤ valuation_weight_1 P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, characteristic_locus → Fin (v k.1)),
      siegel_uniformization_1 (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.local_divisor_weight ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α P) P - g.β / sc.T -
          100 * ε * valuation_weight_1 P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def galois_number_field_condition_4 : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → ValuativeRankOneBounds g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (N : ℕ) [NeZero N] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
      (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458),
      (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp sc.T →
      siegel_uniformization_1 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (Alg_100 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (Alg_100 β)] (U : ∀ β, characteristic_locus → ZMod (Alg_100 β)),
      (∀ β, siegel_uniformization_1 (U β)) → (∀ a, observable_relation (U (.inl a)) T₀) → (∀ b, observable_relation (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Alg_100 β ∧ (Alg_100 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω β => E β ω) ∧
        ∀ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (U β)) ω) ≤ sc.τ / 4) →
      (Alg_100 (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : characteristic_locus → ℤ), Loc V₀ → Loc V₀' →
      thi_100 (fun ω => V₀ ω ≠ exists_uniform_adjoint_residual_bound X ω + u * exists_uniform_adjoint_residual_bound (U (.inr j)) ω) ≤ sc.τ / 4 →
      thi_100 (fun ω => V₀' ω ≠ exists_uniform_adjoint_residual_bound X ω + u' * exists_uniform_adjoint_residual_bound (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.galois_approximation_condition sc (fun α => (S α).concatenate_intervals) (fun α => α.elim V₀ fun β => exists_uniform_adjoint_residual_bound (U β)) x →
      w.galois_approximation_condition sc (fun α => (S α).concatenate_intervals) (fun α => α.elim V₀' fun β => exists_uniform_adjoint_residual_bound (U β)) x' →
      dist ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ((w.A.pl q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ≤ g.β / sc.T

def galois_number_field_condition_7 : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : FlatUltrafilterModel) (m : ℕ) (ℓ : ℝ) (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → FiniteMeasureScaleBounds c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (exists_common_period_mod_ideal : Fin k → Tow_100 g L) (iA is_term_binary_apply : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (infinite_place_bounds_1 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ infinite_place_bounds_1 ∧ infinite_place_bounds_1 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (exists_common_period_mod_ideal α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (is_term_binary_apply α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < is_term_binary_apply α → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 1) ∧ (∀ α i, is_term_binary_apply α ≤ i → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (exists_common_period_mod_ideal α).real_scale_1 μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (exists_common_period_mod_ideal α).real_scale_1 (r α * μ) ≤ (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (exists_common_period_mod_ideal α).n ≤ 4 * (∑ α, r α) * infinite_place_bounds_1 + k * ℓ ^ c ∧
      ∀ (representation_mem_of_pair : ℕ) [NeZero representation_mem_of_pair] (inv_height_bound_iff_mul_mem : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ representation_mem_of_pair → Real.log representation_mem_of_pair ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1 ∧ inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1 ≤ representation_mem_of_pair ∧
          Real.exp (ℓ ^ c) ≤ inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) →
        ∀ (unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation sc₁ (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) (g.ball_pair_weight (iA α) (is_term_binary_apply α)))
          (JB : ∀ α, w.InvariantPairApproximation sc representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α))),
          w.uniform_pair_approximation unit_scale_pair_approx ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.uniform_pair_approximation JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def galois_field_estimate : Prop :=
  Nonempty FlatUltrafilterModel → galois_field_measure_condition → galois_number_field_condition_7 → galois_measure_condition_2 → galois_number_field_condition_4 →
    ∀ δ : ℝ, δ < 1 / 2 → prime_measure_tolerance δ

end com_125
