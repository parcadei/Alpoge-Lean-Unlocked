module

public import P.ProjectiveWeightedValue_M69870
public import P.SiegelUniformizationRowAdd_M03355
public import P.WeightDifferencePositivePart_M86335
public import P.ObservableRelationTrans_M85458

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem projective_direction_infty {n : ℕ} (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) : Cone.projective_direction_relation E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
  · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
  · simp [projective_linear_combination]

open Classical in
theorem bounded_support_weight_comparison (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod M) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (hV : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, Loc (V (some (.inl a))) ∧ observable_relation (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ observable_relation (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : prime_power_residue_condition_1 τ E V) :
    let x := residue_pair_measure_1 S n b E none (some (.inr j))
    ∀ r, isi_100 (real_place_factor p N (projective_weighted_value x) r) ^ 2 + 2 * N.card * (hi * prime_family_estimate_2 p n (fun b' : σ₁ => b (some (.inr b'))) +
        projective_profile_pairing p n (b none) (b (some (.inr j)))) - residue_error_bound pair_indexed_matrix T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      isi_100 (real_place_factor p (insert OnePoint.infty N) (Function.update (projective_weighted_value x) OnePoint.infty (hi.toNNReal • witt_lift_matrix_condition W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, hle_121, int_109, hA, h1, h2⟩ := ResidueIntegration_4.supported_prime_family_bound S j b N hW hT hn hcard hb weight_le hsupp h_loc_20540 hk hlo hlh hhi hτ h_loc_6168
    X T₀ T₁ h_loc_732 hM h_mem_2028 h_loc_22292 V hV h_ne_zero_1096 hV₁ E hE
  have hnum := ResidueIntegration_4.interlaced_weight_comparison (T := T) (pair_indexed_matrix := pair_indexed_matrix) (lo := lo) (hi := hi) j b N hW hT hn hb weight_le hsupp hint hk weight_difference_bound
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ ima_100 p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ ima_100 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (weight_difference_bound m μ h0).2
  have hex := prime_weight_eq_or_gap S none (some (.inr j)) b N hW (by simp) hb hint' hd h_loc_20540 hk E' hle_121 h_loc_20540
    (projective_direction_infty (E' none) (E' (some (.inr j)))) int_109
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', h_loc_21736, h2', h_loc_24669⟩ := hA b' hb'
      exact ⟨Δ', Z', h_loc_21736, h_loc_24669, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.paired_integrals_eq_diagonal p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.paired_integrals_eq_diagonal p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [ResidueIntegration_4.real_place_factor_size] at hex ⊢
  rw [ResidueIntegration_4.real_place_factor_size] at hex ⊢
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith
  have hφ : 0 ≤ exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have polynomial_relation_iff : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have submodule_independence : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have h_le_5528 : pair_indexed_matrix ^ 2 * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc pair_indexed_matrix ^ 2 * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := by gcongr
      _ = pair_indexed_matrix ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [residue_error_bound]
  linarith

end com_125
