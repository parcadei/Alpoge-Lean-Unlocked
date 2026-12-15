module

public import P.LocalExponentSumSubCorrection_M52190
public import P.IntervalIndexUnique_M72478
public import P.FiltrationEstimateOfIndep_M23301
public import P.EquivariantFamilyEstimate_M50305
public import P.PreservedUnderNonnegShift_M89056
public import P.CubicScaleBound_M52348
public import P.AdmissibleScaleOfLe_M09968

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

structure GaloisApproximationFamily (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → ValuativeRankOneBounds g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : RationalUltrascale
  ultrascale : RationalUltrascale
  cubed_scale_parameters : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  galois_measure_condition_3 : FiniteMeasureScaleBounds cS sc' g
  doubled_scale_spec : ultrascale.ω = sc.ω ∧ ultrascale.n = sc.n ∧ ultrascale.lo = sc.lo ∧ ultrascale.Y = sc.Y ∧ ultrascale.T = 2 * sc.T
  e'' : ultrascale.e = (sc.T ^ 30)⁻¹
  τ'' : ultrascale.τ ≤ sc.τ ∧ ultrascale.τ ≤ sc'.τ ∧ ultrascale.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ ultrascale.G ∧ sc'.G ≤ ultrascale.G
  h : ℕ
  D : σ → ℕ
  exponents : σ → ℕ
  height_ne_zero_1 : NeZero h
  denominator_ne_zero_2 : ∀ α, NeZero (D α)
  value_ne_zero : ∀ α, NeZero (exponents α)
  mul_sq_ne_zero : ∀ α, NeZero (D α * h ^ 2)
  scale_pow_le_2 : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  mul_scale_pow_le : ∀ α, (exponents α : ℝ) * sc.T ^ 40 ≤ q α
  modulus_le_scale_pow : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  scale_mul_degree_le : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  scale_mul_eta_le_log_q : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  scale_product_le_degree_mul_sq : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  weighted_degree_le : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ exponents α
  scaled_degree_le_tau_mul : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * exponents α
  weighted_log_sum : ∑ α, (Real.log (exponents α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  card_mul_pow_le_1 : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  MatrixParameterBounds : ∀ α, @FlatUltrafilterModel.InvariantPairApproximation w ultrascale (exponents α) (value_ne_zero α) (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0)
  local_section_transform : ∀ α, @FlatUltrafilterModel.InvariantPairApproximation w ultrascale (D α * h ^ 2) (mul_sq_ne_zero α)
    (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1)
  parameter_estimate : ∀ (U' : ∀ α, characteristic_locus → ZMod (exponents α)) (Y' : ∀ α, characteristic_locus → ZMod (D α * h ^ 2)),
    (∀ α, @siegel_uniformization_1 _ (@ZMod.fintype _ (value_ne_zero α)) (U' α)) →
    (∀ α, @siegel_uniformization_1 _ (@ZMod.fintype _ (mul_sq_ne_zero α)) (Y' α)) →
    w.galois_approximation_condition sc' (fun k : σ ⊕ σ => k.elim
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => exists_uniform_adjoint_residual_bound (U' α)) (fun α => exists_uniform_adjoint_residual_bound (Y' α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (MatrixParameterBounds α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (local_section_transform α).Y (Y' α)))
  invariant_pair_approx : ∀ α, w.InvariantPairApproximation ultrascale (q α) (S α).concatenate_intervals
  local_section_operator_identity : ∀ α, (invariant_pair_approx α).Y = (J α).Y

attribute [instance] GaloisApproximationFamily.height_ne_zero_1 GaloisApproximationFamily.denominator_ne_zero_2 GaloisApproximationFamily.value_ne_zero GaloisApproximationFamily.mul_sq_ne_zero

abbrev GaloisApproximationFamily.invariant_pair_family {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ]
    {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals}
    {P : Nat.Primes} {s : σ → ℝ} {cS : ℕ} (ST : GaloisApproximationFamily w sc g S hi q J P s cS) : Type :=
  (∀ α : σ, ZMod (ST.exponents α)) × (∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h) × (∀ α : σ, ZMod (ST.D α))


open LogarithmicSums_1

private theorem ultrascale_fiber_approximation (w : FlatUltrafilterModel) (sc : RationalUltrascale) {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.EquivariantApproximation sc.ω q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G) (he : e ≤ sc.e) (hτ : sc.τ ≤ τ)
    (hε : ε ≤ sc.e) (hs : nonnegative_function_family_bound sc.n a) (hl : ∀ m μ, a m μ ≤ 1)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (h_loc_11213 : 10 * sc.Y ^ sc.n ≤ sc.τ * q)
    (exh_100 : Real.log q ≤ sc.T) : ∃ J : w.InvariantPairApproximation sc q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hs, hl, hsupp, h_loc_11213, exh_100⟩, h⟩

private def rational_ultrascale_of_growth (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (card_mul_le_mul_cube sc.hundred_le_thirtieth_power)
  hundred_le_thirtieth_power := (sc.hundred_le_thirtieth_power).trans (card_mul_le_mul_cube sc.hundred_le_thirtieth_power)
  cubic_splitting_bound := by
    have := (double_and_cube_le_pow sc.hundred_le_thirtieth_power hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  ramification_index_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _)
  linear_count_le_log_cube := inv_pow_le_inv_cube sc.hundred_le_thirtieth_power cS
  tau_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _)
  tau_eq_1 := inv_pow_le_fourth_power sc.hundred_le_thirtieth_power cS
  bound_trans_eq := hΛ

private def rational_ultrascale_of_height_growth (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (by linarith [sc.hundred_le_thirtieth_power])
  hundred_le_thirtieth_power := by linarith [sc.hundred_le_thirtieth_power]
  cubic_splitting_bound := by
    have := (double_and_cube_le_pow sc.hundred_le_thirtieth_power hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  ramification_index_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _)
  linear_count_le_log_cube := (inverse_power_bounds_1 sc.hundred_le_thirtieth_power cS).1
  tau_pos := lt_min sc.tau_pos (inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _))
  tau_eq_1 := (min_le_right _ _).trans (inverse_power_bounds_1 sc.hundred_le_thirtieth_power cS).2
  bound_trans_eq := hΛ




theorem exists_galois_scale_bound (hH : galois_field_measure_condition) (cS : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals) (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (GaloisApproximationFamily w sc g S hi q J P s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000, ?_⟩
  intro w sc g h_loc_2028 σ _ _ hcard S h_finite_53 hi h_le_6888 q _ hq h_loc_3603 J P hP s hs
  obtain ⟨⟨he, h_mem_1684⟩, hW⟩ := h_loc_2028
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have h_le_4055 : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ := scaled_pow_twenty_le hT hβ hW.2.2.2.2.1
  have h_le_861 : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    small_error_ratio_bound hT hβ hW.2.2.2.2.1 sc.bound_trans_eq sc.ramification_index_pos he (by linarith [sc.cubic_splitting_bound])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.beta_condition (by linarith)).le.trans h.1
  have h_loc_4270 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (card_mul_le_mul_cube hT) g.beta_condition.le)
  have h_loc_9690 : AdmissibleScale ch sc g sc.T := admissible_scale_of_le hW (by omega)
  obtain ⟨h, h_le_3732, h_loc_110⟩ : ∃ h : ℕ, sc.T ^ 40 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 40 :=
    ⟨⌈sc.T ^ 40⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 40 by positivity)
      have := one_le_pow₀ (n := 40) h1
      linarith⟩
  obtain ⟨block_diagonal_sum, h_mem_213, h_loc_1639⟩ : ∃ block_diagonal_sum h_mem_213 : σ → ℕ, ∀ α, 1 ≤ block_diagonal_sum α ∧ 1 ≤ h_mem_213 α ∧
      (h_mem_213 α : ℝ) * sc.T ^ 40 ≤ q α ∧ (q α : ℝ) ≤ 2 * block_diagonal_sum α * sc.T ^ (12 * cS + 262) ∧
      (P : ℝ) * h * block_diagonal_sum α * sc.T ^ 41 ≤ q α ∧ sc.n * g.K * g.η ≤ Real.log (q α) ∧
      sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ∧
      ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) * (sc.T ^ 3) ^ cS ≤ h_mem_213 α ∧
      4 * (P : ℝ) * ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_mem_213 α ∧
      4 * sc.Y ^ sc.n ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (h_mem_213 α : ℝ) ∧ (h_mem_213 α : ℝ) ≤ Real.exp sc.T ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ∧
      ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ≤ Real.exp sc.T ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * h_mem_213 α ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * q α ∧
      Real.log (h_mem_213 α) ≤ sc.T ∧ Real.log ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) ≤ sc.T := by
    have h_loc_13118 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (admissible_scale_le hW (by omega)))
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have log_height_le_of_size_bound := fun α => ultrascale_modulus_lower_bound (ch := ch) (cS := cS) hT hW.2.2.1 h_loc_13118 (hq α) (h_loc_3603 α) hP1 hP h_mem_1684 h_le_3732 h_loc_110
    choose block_diagonal_sum h_mem_213 h_loc_1639 using log_height_le_of_size_bound
    refine ⟨block_diagonal_sum, h_mem_213, fun α => ?_⟩
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, com_108⟩ := h_loc_1639 α
    exact ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, scale_product_le_log_modulus hW (by omega) (hq α), com_108⟩
  have h_loc_23497 : ∑ α, (Real.log (h_mem_213 α) + Real.log ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_add_le_cube hT hcard _ _ (fun α => (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun α => (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have height_ne_zero_1 : NeZero h := ⟨by have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) h_le_3732; exact_mod_cast (show (h:ℝ) ≠ 0 by linarith)⟩
  have denominator_ne_zero_2 : ∀ α, NeZero (block_diagonal_sum α) := fun α => ⟨by have := (h_loc_1639 α).1; omega⟩
  have value_ne_zero : ∀ α, NeZero (h_mem_213 α) := fun α => ⟨by have := (h_loc_1639 α).2.1; omega⟩
  have mul_sq_ne_zero : ∀ α, NeZero (block_diagonal_sum α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (denominator_ne_zero_2 α).out (pow_ne_zero _ height_ne_zero_1.out)⟩
  have hst : ∀ α (k : ℕ), nonnegative_function_family_bound sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k) ∧
      g.is_ball_bound (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k) ∧
      ∀ m μ, rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k m μ ≤ 1 :=
    fun α k => exists_compatible_ball_bound sc.n g P (S α) (hi α) (h_finite_53 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    have h_loc_2699 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ h_loc_2699.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => support_inside_scale_interval (hst α k).2.1 hβ hW.2.1 hlo
  have h_loc_17373 : ∀ α, w.EquivariantApproximation sc.ω (h_mem_213 α) sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_loc_9690 _ (h_mem_213 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.1
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.1).some
  have h_loc_5695 : ∀ α, w.EquivariantApproximation sc.ω (block_diagonal_sum α * h ^ 2) sc.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_loc_9690 _ (block_diagonal_sum α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.1 (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set semiconj_complexify_pow := rational_ultrascale_of_growth sc g cS ch hβ h_le_4055 with h_loc_20578
  set polynomial_bound_property := rational_ultrascale_of_height_growth sc g cS ch hβ h_le_861 with h_le_3141
  have differential_eq : sc.T ^ ch ≤ polynomial_bound_property.G ∧ g.β * sc.T ^ ch ≤ polynomial_bound_property.G := by
    have h_loc_2699 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans h_loc_2699
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) h_loc_2699 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) h_loc_2699 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have intertwine_transformed_operator : (sc.T ^ (3 * cS + 30))⁻¹ ≤ polynomial_bound_property.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : polynomial_bound_property.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have h_loc_2793 : ∀ α, ∃ MatrixParameterBounds : w.InvariantPairApproximation polynomial_bound_property (h_mem_213 α) (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0), MatrixParameterBounds.Y = (h_loc_17373 α).Y :=
    fun α => ultrascale_fiber_approximation w polynomial_bound_property (h_loc_17373 α) differential_eq.1 differential_eq.2 intertwine_transformed_operator hτ2 intertwine_transformed_operator (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_mem_999 : ∀ α, ∃ local_section_transform : w.InvariantPairApproximation polynomial_bound_property (block_diagonal_sum α * h ^ 2) (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1),
      local_section_transform.Y = (h_loc_5695 α).Y :=
    fun α => ultrascale_fiber_approximation w polynomial_bound_property (h_loc_5695 α) differential_eq.1 differential_eq.2 intertwine_transformed_operator hτ2 intertwine_transformed_operator (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_loc_16190 : ∀ α, ∃ J' : w.InvariantPairApproximation polynomial_bound_property (q α) (S α).concatenate_intervals, J'.Y = (J α).Y := fun α =>
    (J α).small_range_specialization w rfl rfl rfl rfl (by show sc.T ≤ 2 * sc.T; linarith)
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose MatrixParameterBounds h_arg_2583 using h_loc_2793
  choose local_section_transform h_arg_1989 using h_mem_999
  choose invariant_pair_approx h_arg_9233 using h_loc_16190
  refine ⟨{
    sc' := semiconj_complexify_pow
    ultrascale := polynomial_bound_property
    cubed_scale_parameters := ⟨rfl, rfl, rfl, rfl, rfl⟩
    galois_measure_condition_3 := ?_
    doubled_scale_spec := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := block_diagonal_sum
    exponents := h_mem_213
    height_ne_zero_1 := height_ne_zero_1
    denominator_ne_zero_2 := denominator_ne_zero_2
    value_ne_zero := value_ne_zero
    mul_sq_ne_zero := mul_sq_ne_zero
    scale_pow_le_2 := h_le_3732
    h_le := h_loc_110
    mul_scale_pow_le := fun α => (h_loc_1639 α).2.2.1
    modulus_le_scale_pow := fun α => (h_loc_1639 α).2.2.2.1
    scale_mul_degree_le := fun α => (h_loc_1639 α).2.2.2.2.1
    scale_mul_eta_le_log_q := fun α => (h_loc_1639 α).2.2.2.2.2.1
    scale_product_le_degree_mul_sq := fun α => (h_loc_1639 α).2.2.2.2.2.2.1
    weighted_degree_le := fun α => (h_loc_1639 α).2.2.2.2.2.2.2.1
    scaled_degree_le_tau_mul := fun α => (h_loc_1639 α).2.2.2.2.2.2.2.2.1
    weighted_log_sum := h_loc_23497
    card_mul_pow_le_1 := fun α => (h_loc_1639 α).2.2.2.2.2.2.2.2.2.1
    MatrixParameterBounds := MatrixParameterBounds
    local_section_transform := local_section_transform
    parameter_estimate := ?_
    invariant_pair_approx := invariant_pair_approx
    local_section_operator_identity := h_arg_9233 }⟩
  · refine ⟨⟨?_, ?_⟩, admissible_scale_cube hW (by omega)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim h_mem_213 (fun α => block_diagonal_sum α * h ^ 2)
    let directional_valuation_bounds : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) value_ne_zero mul_sq_ne_zero k
    let theta_pair_condition : ∀ k, w.EquivariantApproximation semiconj_complexify_pow.ω (qq k) semiconj_complexify_pow.n (directional_valuation_bounds k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.EquivariantApproximation semiconj_complexify_pow.ω (qq k) semiconj_complexify_pow.n (directional_valuation_bounds k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) h_loc_17373 h_loc_5695 k
    let period_block_projection : ∀ k, characteristic_locus → ZMod (qq k) := fun k => Sum.rec (motive := fun k => characteristic_locus → ZMod (qq k)) U' Y' k
    have h_loc_12483 : ∀ k, siegel_uniformization_1 (period_block_projection k) := fun k => Sum.rec (motive := fun k => siegel_uniformization_1 (period_block_projection k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have h_measurable_7 : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one h_measurable_7).2 (h_loc_4270 α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have h_le_5949 := finite_scale_polynomial_bound (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW.2.2.2.2.1 (by omega)
      (by push_cast; linarith)
    have key := w.family_fiber_approximation semiconj_complexify_pow theta_pair_condition (fun k => Sum.rec (motive := fun k => nonnegative_function_family_bound sc.n (directional_valuation_bounds k))
      (fun α => (hst α 0).1) (fun α => (hst α 1).1) k) period_block_projection h_loc_12483 cc hcc hN (by omega) (one_le_pow₀ (by linarith))
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) h_le_5949.1 le_rfl h_le_5949.2.1 h_le_5949.2.2.1 h_le_5949.2.2.2.1 h_le_5949.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * semiconj_complexify_pow.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * semiconj_complexify_pow.T) 1)) = (fun k m μ => cc k * directional_valuation_bounds k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (rank_one_scale_bound_mul g _ _ _ (hs0 α) h_measurable_7 0 m μ).symm
      | inr α => exact (rank_one_scale_bound_mul g _ _ _ (hs0 α) h_measurable_7 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => exists_uniform_adjoint_residual_bound (U' α)) (fun α => exists_uniform_adjoint_residual_bound (Y' α))) = (fun k => exists_uniform_adjoint_residual_bound (period_block_projection k)) := by
      funext k; cases k <;> rfl
    have spe_100 : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * semiconj_complexify_pow.T)).toNNReal • (MatrixParameterBounds α).Y (U' α))
        (fun α => (s α / (g.β * semiconj_complexify_pow.T)).toNNReal • (local_section_transform α).Y (Y' α))) = (fun k => cc k • (theta_pair_condition k).Y (period_block_projection k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (MatrixParameterBounds α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_loc_17373 α).Y (U' α)
        rw [h_arg_2583]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (local_section_transform α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_loc_5695 α).Y (Y' α)
        rw [h_arg_1989]
    rw [e1, e2, spe_100]
    exact key

end com_125
