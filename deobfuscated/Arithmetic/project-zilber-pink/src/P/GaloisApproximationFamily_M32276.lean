module
public import P.GaloisFieldMeasureCondition_M09036
public import P.InvariantPairApproximation_M30483
public import P.FiniteUnionLeSum_M19182
public import P.IntervalIndexUnique_M72478
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.EquivariantFamilyEstimate_M88789
public import P.ScaleProductEstimate_M74471
public import P.EquivariantApproximationMono_M51594

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure GaloisApproximationFamily (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → ValuativeRankOneBounds g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals) (p : PadicComplexValuation L) (s : σ → ℝ) (cS : ℕ) where
  sc' : RationalUltrascale
  ultrascale : RationalUltrascale
  cubed_scale_parameters : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  galois_measure_condition_3 : w.ball_scale_condition cS sc' g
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
  scale_pow_le_2 : sc.T ^ 41 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 41
  mul_scale_pow_le : ∀ α, (exponents α : ℝ) * sc.T ^ 41 ≤ q α
  modulus_le_scale_pow : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 265)
  scale_mul_degree_le : ∀ α, sc.T ^ 3 * (h : ℝ) * D α * sc.T ^ 41 ≤ q α
  scale_mul_eta_le_log_q : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  scale_product_le_degree_mul_sq : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  weighted_degree_le : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ exponents α
  scaled_degree_le_tau_mul : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * exponents α
  weighted_log_sum : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (exponents α) +
    (Fintype.card w.D : ℝ) * Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  card_mul_pow_le_1 : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  MatrixParameterBounds : ∀ α, @FlatUltrafilterModel.InvariantPairApproximation L _ _ _ w ultrascale scaled_pair_sum (exponents α) (value_ne_zero α)
    (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  local_section_transform : ∀ α, @FlatUltrafilterModel.InvariantPairApproximation L _ _ _ w ultrascale scaled_pair_sum (D α * h ^ 2) (mul_sq_ne_zero α)
    (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  parameter_estimate : ∀ (U' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (exponents α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (D α * h ^ 2)),
    (∀ α, @siegel_uniformization_1 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (value_ne_zero α)) (U' α)) →
    (∀ α, @siegel_uniformization_1 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (mul_sq_ne_zero α)) (Y' α)) →
    w.galois_approximation_condition sc' (galois_weight_extension scaled_pair_sum fun k : σ ⊕ σ => k.elim
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => w.conjugate_integer_family 1 (U' α)) (fun α => w.conjugate_integer_family 1 (Y' α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (MatrixParameterBounds α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (local_section_transform α).Y (Y' α)))
  invariant_pair_approx : ∀ α, w.InvariantPairApproximation ultrascale scaled_pair_sum (q α) (S α).concatenate_intervals
  local_section_operator_identity : ∀ α, (invariant_pair_approx α).Y = (J α).Y

attribute [instance] GaloisApproximationFamily.height_ne_zero_1 GaloisApproximationFamily.denominator_ne_zero_2 GaloisApproximationFamily.value_ne_zero GaloisApproximationFamily.mul_sq_ne_zero

abbrev GaloisApproximationFamily.invariant_pair_family {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals} {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}
    (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) : Type :=
  (∀ α : σ, mem_of_coordinate_extension w.D (ST.exponents α)) × (∀ _ : σ, mem_of_coordinate_extension w.D (ST.h ^ 2)) × (∀ _ : σ, mem_of_coordinate_extension w.D ST.h) ×
    (∀ α : σ, mem_of_coordinate_extension w.D (ST.D α))

open LogarithmicSums_1 GaloisWeights

theorem exists_galois_scale_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L) (cS : ℕ) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → ∀ (scaled_pair_sum : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals) (p : PadicComplexValuation L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4, ?_⟩
  intro w sc g h_loc_2028 scaled_pair_sum σ _ _ hcard S h_finite_53 hi h_le_6888 q _ hq h_loc_3603 J p _hP s hs
  obtain ⟨⟨⟨he, h_mem_1684⟩, hW⟩, h_mem_374⟩ := id h_loc_2028
  have h_loc_22099 : w.parameter_size_condition sc.ω ⌊sc.lo⌋₊ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4))⁻¹ := h_mem_374.2.1
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ sc.T := h_mem_374.2.2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have polynomial_compatibility_6 : AdmissibleScale (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) sc g sc.T := com_125.LogarithmicSums_1.admissible_scale_of_le hW (by omega)
  have h_le_7011 : AdmissibleScale (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) sc g sc.T := com_125.LogarithmicSums_1.admissible_scale_of_le hW (by omega)
  have h_le_4055 : ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    scaled_pow_twenty_le (ch := ch + 2) hT hβ polynomial_compatibility_6.2.2.2.2.1
  have lie_bracket_eq_zero_of_ne : sc.e ≤ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have h_le_861 : (max sc.G ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    small_error_ratio_bound (ch := ch + 2) hT hβ polynomial_compatibility_6.2.2.2.2.1 sc.bound_trans_eq sc.ramification_index_pos lie_bracket_eq_zero_of_ne (by linarith [sc.cubic_splitting_bound])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.beta_condition (by linarith)).le.trans h.1
  have h_loc_4270 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (card_mul_le_mul_cube hT) g.beta_condition.le)
  have h_loc_9690 : w.finite_ball_scale_bound ch sc g sc.T := FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w h_mem_374 h1 (by omega)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_domain
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := by linarith
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := by
    rcases le_total w.extension_set_of_finset 1 with h | h
    · linarith
    · exact (le_self_pow₀ h (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_7833
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_lt_1085
  have h_loc_13118 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (admissible_scale_le hW (by omega)))
  have h_le_2410 : 1 ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative h_loc_13118
  have h_le_5528 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ h1
  have rat_norm_inv_two_le_one : ∀ α, (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) ≤ q α := fun α => by
    have h_loc_15222 : (Fintype.card w.D : ℝ) ≤ g.β * sc.T := h_loc_24193.trans (le_mul_of_one_le_left (by linarith) hβ)
    calc (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3)
        = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (Fintype.card w.D : ℝ) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (g.β * sc.T) :=
        mul_le_mul_of_nonneg_left h_loc_15222 (by positivity)
      _ = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4) := by ring
      _ ≤ q α := hq α
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have h_loc_12726 : ∀ α, Real.log (q α) ≤ sc.T := fun α =>
    (le_mul_of_one_le_left (Real.log_nonneg (tangent_size_one_of_height_axioms α)) exists_normalized_moment_derivative).trans (h_loc_3603 α)
  obtain ⟨h, h_le_3732, h_loc_110⟩ : ∃ h : ℕ, sc.T ^ 41 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 41 :=
    ⟨⌈sc.T ^ 41⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 41 by positivity)
      have := one_le_pow₀ (n := 41) h1
      linarith⟩
  have log_height_le_of_size_bound := fun α => ultrascale_power_estimate_1 (ch := ch + 2) (cS := cS) (P := sc.T ^ 3) hT h_le_7011.2.2.1 h_le_2410 (rat_norm_inv_two_le_one α)
    (h_loc_12726 α) le_rfl h_mem_1684 h_le_3732 h_loc_110
  choose block_diagonal_sum h_mem_213 h_loc_1639 using log_height_le_of_size_bound
  have h_loc_23701 : ∀ α {x : ℝ}, 0 < x → x ≤ q α → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T := fun α x hx hxq =>
    (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxq) has_matrix_derivative_at_ratio).trans (h_loc_3603 α)
  have h_loc_10578 : ∀ α, (0 : ℝ) < h_mem_213 α := fun α => by have := (h_loc_1639 α).2.1; exact_mod_cast this
  have h_mem_1528 : ∀ α, (0 : ℝ) < ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) := fun α => by
    have h_loc_21736 : (1 : ℝ) ≤ block_diagonal_sum α := by exact_mod_cast (h_loc_1639 α).1
    have h2' : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ (le_trans (one_le_pow₀ h1) h_le_3732)
    push_cast; nlinarith
  have h_loc_23497 : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (h_mem_213 α) + (Fintype.card w.D : ℝ) * Real.log ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_add_le_cube hT hcard _ _ (fun α => h_loc_23701 α (h_loc_10578 α) (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun α => h_loc_23701 α (h_mem_1528 α) (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have height_ne_zero_1 : NeZero h := ⟨by
    have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) h_le_3732
    exact_mod_cast (show (h : ℝ) ≠ 0 by linarith)⟩
  have denominator_ne_zero_2 : ∀ α, NeZero (block_diagonal_sum α) := fun α => ⟨by have := (h_loc_1639 α).1; omega⟩
  have value_ne_zero : ∀ α, NeZero (h_mem_213 α) := fun α => ⟨by have := (h_loc_1639 α).2.1; omega⟩
  have mul_sq_ne_zero : ∀ α, NeZero (block_diagonal_sum α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (denominator_ne_zero_2 α).out (pow_ne_zero _ height_ne_zero_1.out)⟩
  have hst : ∀ α (k : ℕ), nonnegative_function_family_bound sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      g.is_ball_bound (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      ∀ m μ, rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≤ 1 :=
    fun α k => exists_compatible_ball_bound sc.n g p.1.P (S α) (hi α) (h_finite_53 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≠ 0 →
      1 < μ ∧ μ < sc.lo := by
    have h_loc_2699 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ h_loc_2699.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => support_inside_scale_interval (hst α k).2.1 hβ hW.2.1 hlo
  have hlo_100 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (h_mem_213 α : ℝ) := fun α =>
    (mul_pow_le_mul_pow_add_two exists_normalized_moment_derivative (by positivity) h_le_5528).trans (h_loc_1639 α).2.2.2.2.2.2.2.2.2.1
  have h_loc_1915 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((block_diagonal_sum α * h ^ 2 : ℕ) : ℝ) := fun α =>
    (mul_pow_le_mul_pow_add_two exists_normalized_moment_derivative (by positivity) h_le_5528).trans (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.1
  have h_loc_17373 : ∀ α, w.EquivariantApproximation sc.ω scaled_pair_sum (h_mem_213 α) sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w scaled_pair_sum sc g h_loc_9690 _ (h_mem_213 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (hlo_100 α)
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.1).some
  have h_loc_5695 : ∀ α, w.EquivariantApproximation sc.ω scaled_pair_sum (block_diagonal_sum α * h ^ 2) sc.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w scaled_pair_sum sc g h_loc_9690 _ (block_diagonal_sum α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2 (h_loc_1915 α)
      (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set semiconj_complexify_pow := rescale_rational_ultrascale sc g cS (ch + 2) hβ h_le_4055 with h_loc_20578
  set polynomial_bound_property := normalize_rational_ultrascale sc g cS (ch + 2) hβ h_le_861 with h_le_3141
  have differential_eq : sc.T ^ ch ≤ polynomial_bound_property.G ∧ g.β * sc.T ^ ch ≤ polynomial_bound_property.G := by
    have h_loc_2699 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans h_loc_2699
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) h_loc_2699 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) h_loc_2699 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have intertwine_transformed_operator : (sc.T ^ (3 * cS + 30))⁻¹ ≤ polynomial_bound_property.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : polynomial_bound_property.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra polynomial_bound_property.ω := h_loc_22099.2.1
  have polynomial_relation_iff : sc.T ≤ polynomial_bound_property.T := by show sc.T ≤ 2 * sc.T; linarith
  have h_loc_2793 : ∀ α, ∃ MatrixParameterBounds : w.InvariantPairApproximation polynomial_bound_property scaled_pair_sum (h_mem_213 α) (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0), MatrixParameterBounds.Y = (h_loc_17373 α).Y :=
    fun α => equivariant_approximation_mono w polynomial_bound_property (h_loc_17373 α) differential_eq.1 differential_eq.2 intertwine_transformed_operator hτ2 intertwine_transformed_operator combine_arithmetic_bounds (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (by rw [mul_assoc]; exact (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((h_loc_23701 α (h_loc_10578 α) (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans polynomial_relation_iff)
  have h_mem_999 : ∀ α, ∃ local_section_transform : w.InvariantPairApproximation polynomial_bound_property scaled_pair_sum (block_diagonal_sum α * h ^ 2) (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1), local_section_transform.Y = (h_loc_5695 α).Y :=
    fun α => equivariant_approximation_mono w polynomial_bound_property (h_loc_5695 α) differential_eq.1 differential_eq.2 intertwine_transformed_operator hτ2 intertwine_transformed_operator combine_arithmetic_bounds (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (by rw [mul_assoc]; exact (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((h_loc_23701 α (h_mem_1528 α) (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans polynomial_relation_iff)
  have h_loc_16190 : ∀ α, ∃ J' : w.InvariantPairApproximation polynomial_bound_property scaled_pair_sum (q α) (S α).concatenate_intervals, J'.Y = (J α).Y := fun α =>
    (J α).small_range_specialization w rfl rfl rfl rfl polynomial_relation_iff
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (by rw [mul_assoc]; exact (h_loc_1639 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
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
    scale_mul_eta_le_log_q := fun α => scale_product_le_log_modulus hW (by omega) (hq α)
    scale_product_le_degree_mul_sq := fun α => by
      have := (h_loc_1639 α).2.2.2.2.2.1
      rw [mul_assoc] at this
      show sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ _
      exact (le_mul_of_one_le_left (mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by linarith)
        (by positivity)) _)) exists_normalized_moment_derivative).trans this
    weighted_degree_le := fun α => (h_loc_1639 α).2.2.2.2.2.2.1
    scaled_degree_le_tau_mul := fun α => (h_loc_1639 α).2.2.2.2.2.2.2.1
    weighted_log_sum := h_loc_23497
    card_mul_pow_le_1 := fun α => by rw [mul_assoc]; exact (h_loc_1639 α).2.2.2.2.2.2.2.2.1
    MatrixParameterBounds := MatrixParameterBounds
    local_section_transform := local_section_transform
    parameter_estimate := ?_
    invariant_pair_approx := invariant_pair_approx
    local_section_operator_identity := h_arg_9233 }⟩
  · refine ⟨⟨⟨?_, ?_⟩, admissible_scale_cube hW (by omega)⟩, admissible_scale_cube hW (by omega), ?_, h_le_7833.trans (card_mul_le_mul_cube hT)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
    · show w.parameter_size_condition sc.ω ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ cS)⁻¹
      refine FlatUltrafilterModel.parameter_size_condition.mono w ?_ h_loc_22099
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim h_mem_213 (fun α => block_diagonal_sum α * h ^ 2)
    let directional_valuation_bounds : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) value_ne_zero mul_sq_ne_zero k
    let theta_pair_condition : ∀ k, w.EquivariantApproximation semiconj_complexify_pow.ω scaled_pair_sum (qq k) semiconj_complexify_pow.n (directional_valuation_bounds k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.EquivariantApproximation semiconj_complexify_pow.ω scaled_pair_sum (qq k) semiconj_complexify_pow.n (directional_valuation_bounds k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) h_loc_17373 h_loc_5695 k
    let period_block_projection : ∀ k, characteristic_locus → mem_of_coordinate_extension w.D (qq k) := fun k => Sum.rec (motive := fun k => characteristic_locus → mem_of_coordinate_extension w.D (qq k)) U' Y' k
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
    have h_le_5949 := finite_scale_distance_bound (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ polynomial_compatibility_6.2.2.2.2.1 (by omega)
      (by push_cast; linarith) has_matrix_derivative_at_ratio h_loc_24193 h_loc_15926 h_lt_1085
    have key := FlatUltrafilterModel.equivariant_approximation_bound_2 w semiconj_complexify_pow (β := scaled_pair_sum) theta_pair_condition
      (fun k => Sum.rec (motive := fun k => nonnegative_function_family_bound sc.n (directional_valuation_bounds k)) (fun α => (hst α 0).1) (fun α => (hst α 1).1) k)
      period_block_projection h_loc_12483 cc hcc hN (by omega) (one_le_pow₀ (by linarith)) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) combine_arithmetic_bounds h_le_5949.1 le_rfl h_le_5949.2.1 h_le_5949.2.2.1 h_le_5949.2.2.2.1 h_le_5949.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * semiconj_complexify_pow.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * semiconj_complexify_pow.T) 1)) =
        (fun k m μ => cc k * directional_valuation_bounds k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (rank_one_scale_bound_mul g _ _ _ (hs0 α) h_measurable_7 0 m μ).symm
      | inr α => exact (rank_one_scale_bound_mul g _ _ _ (hs0 α) h_measurable_7 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => w.conjugate_integer_family 1 (U' α)) (fun α => w.conjugate_integer_family 1 (Y' α))) =
        (fun k => w.conjugate_integer_family 1 (period_block_projection k)) := by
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

end com_125.Field.Quantitative_1
