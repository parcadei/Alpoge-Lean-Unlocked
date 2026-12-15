module
public import P.UltrafilterGaloisBounds_M67883
public import P.NumberFieldCoordinateConditions_M21008

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def padic_place_weight (p : PadicComplexValuation L) : ℝ := (place_index p : ℝ) ^ (polynomial_size_2 p - 1)

structure UltrascaleBallData (w : FlatUltrafilterModel L) (c₂ cF : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  log_terms_le_fractional_powers : w.ball_scale_condition c₂ sc g
  constant_le_field_constant : c₂ ≤ cF
  T_eq : sc.T = measure_eq_2 ^ 30
  hundred_le_parameter : 100 ≤ measure_eq_2
  eta : measure_eq_2⁻¹ ≤ g.η
  extension_set_le : w.extension_set_of_finset ^ 10 ≤ measure_eq_2
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ place_index p
  lt_place_index : w.extension_set_of_finset < (place_index p : ℝ)
  sum_compl_coordinates_pow_nonneg : (place_index p : ℝ) ^ Fintype.card w.D ≤ measure_eq_2
  card : (Fintype.card κ : ℝ) ≤ measure_eq_2
  dim_mul_log_height_le : sc.n * Real.log sc.Y ≤ measure_eq_2
  iA : κ → ℕ
  log_place_bound : ∀ α, finite_ball_cutoff g (iA α) (padic_place_weight p) ≤ g.K
  weighted_exp_le : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * measure_eq_2
  rational_scale_1 : RationalUltrascale
  scale_parameters_eq : rational_scale_1.ω = sc.ω ∧ rational_scale_1.n = sc.n ∧ rational_scale_1.Y = sc.Y ∧ rational_scale_1.T = sc.T ∧ rational_scale_1.τ = sc.τ
  U : w.UltrascaleGrowthEstimates rational_scale_1 σ κ (fun α => scaled_ball_weight g (iA α) (padic_place_weight p)) g.β cF
  good : U.Num_100 sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  exists_place_index_pow : ∃ k : ℕ, Γ = place_index p ^ k
  scaled_beta_cube_le_gamma : (g.β * measure_eq_2) ^ 3 ≤ (Γ : ℝ)
  gamma_le_fourth_pow : (Γ : ℝ) ≤ (g.β * measure_eq_2) ^ 4

variable {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def UltrascaleBallData.RelativeDifferentialPointData (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.rational_scale_1.Y ^ K.rational_scale_1.n * (g.β * K.rational_scale_1.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ measure_eq_2

def UltrascaleBallData.finite_scale_condition (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.rational_scale_1.Y ^ K.rational_scale_1.n * (g.β * K.rational_scale_1.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ measure_eq_2

theorem UltrascaleBallData.finite_scale_of_differential_data (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {N : ℕ} (h : K.RelativeDifferentialPointData N) : K.finite_scale_condition N := by
  obtain ⟨lie_103, hdvd, hei_109, exh_100⟩ := h
  refine ⟨lie_103, ?_, exh_100⟩
  have h_le_6979 : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact lie_103 (by simpa using hdvd)
  have h_le_296 : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_le_6979
  have h_loc_23491 : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ h_le_296
  have h_le_7275 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.rational_scale_1.Y ^ K.rational_scale_1.n * (g.β * K.rational_scale_1.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans h_le_7275
  · exact (le_mul_of_one_le_right h0.le h_loc_23491).trans hei_109

theorem UltrascaleBallData.small_range_sequence_of_bounds (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {N : κ → ℕ} (h : ∀ α, K.finite_scale_condition (N α)) :
    K.U.SmallRangeSequence N := by
  intro α
  obtain ⟨lie_103, hei_109, exh_100⟩ := h α
  refine ⟨lie_103, hei_109, ?_⟩
  have h1 : (1 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  have h_le_6153 : measure_eq_2 ≤ measure_eq_2 ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.scale_parameters_eq.2.2.2.1, K.T_eq]
  linarith

def UltrascaleBallData.galois_profile_condition (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {ν : Type} (Alg_100 : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, nonnegative_function_family_bound sc.n (a i) ∧ g.is_ball_bound (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.finite_scale_condition (Alg_100 γ)

theorem UltrascaleBallData.small_range_of_differential_data (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {N : κ → ℕ} (h : ∀ α, K.RelativeDifferentialPointData (N α)) :
    K.U.SmallRangeSequence N :=
  K.small_range_sequence_of_bounds fun α => K.finite_scale_of_differential_data (h α)

end com_125.Field.Quantitative_1.subspace_bound_condition
