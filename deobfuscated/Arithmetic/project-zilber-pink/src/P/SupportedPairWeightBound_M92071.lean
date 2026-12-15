module
public import P.ReduceProjectiveInteger_M34956
public import P.SupportedPrimePairEstimate_M24516
public import P.SupportedDifferenceBound_M17626
public import P.SiegelUniformizationRowAdd_M03355
import P.RealPlaceFactorSize_M71925

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem supported_pair_weight_bound (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (s : Option ℤ) (hs : reduce_projective_integer p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_loc_1265 : i ∉ A) (h_inj_43 : j ∉ A) (infinite_place_bounds_1 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : thi_100 (fun ω => combine_residue_coordinates E i j s ω ≠ infinite_place_bounds_1 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, thi_100 (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ pair_indexed_matrix) :
    let x := residue_pair_measure_1 S n b E i j
    ∀ r, isi_100 (real_place_factor p N (projective_weighted_value x) r) ^ 2 + 2 * N.card * profile_pair_integral p n b i j A t -
        residue_error_bound pair_indexed_matrix T τ (Fintype.card I) N.card ≤
      isi_100 (real_place_factor p (insert (reduce_projective_integer p s) N) (Function.update (projective_weighted_value x) (reduce_projective_integer p s) (t • witt_lift_matrix_condition W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, h_loc_10636, h_finite_2, h1, h2⟩ :=
    supported_prime_pair_estimate S b N hW hT hn hij hcard hb weight_le hsupp hint h_loc_20540 hk weight_difference_bound hτ h_loc_6168 E hE s hs Z int_109 hΘ A
      h_loc_1265 h_inj_43 infinite_place_bounds_1 κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ ima_100 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ ima_100 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(weight_difference_bound m μ h0).2.1, (weight_difference_bound m μ h0).2.2⟩
  have hex := prime_weight_eq_or_gap S i j b N hW hij hb hint' hd h_loc_20540 hk E'' hU hs hF h_loc_10636 A h_loc_1265 h_inj_43 h_finite_2 t r
  have hnum := dominated_weight_estimate hW hT hn (hb i) (hb j) (fun m μ => weight_le i m μ) (hsupp i) hint N hk weight_difference_bound t ht
  simp only [ResidueIntegration_4.real_place_factor_size] at hex ⊢
  have hφ : 0 ≤ exists_uniform_approximation_exponent (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold exists_uniform_approximation_exponent
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have integral_base_eq : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ pair_indexed_matrix ^ 2 := sq_nonneg _
  have h4 : pair_indexed_matrix ^ 2 * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left integral_base_eq hB
  have h5 : pair_indexed_matrix ^ 2 * T ^ 4 ≤ pair_indexed_matrix ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have h_le_6141 : 2 * (10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * pair_indexed_matrix ^ 2 * T ^ 2 ≤
      residue_error_bound pair_indexed_matrix T τ (Fintype.card I) N.card := by
    unfold residue_error_bound
    nlinarith
  unfold profile_pair_integral
  linear_combination h1 + hex + h2 + 2 * hnum + h_le_6141

end com_125.Field
