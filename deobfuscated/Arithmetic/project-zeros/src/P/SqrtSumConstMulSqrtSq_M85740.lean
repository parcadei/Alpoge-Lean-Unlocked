module

public import P.CubicSplittingHeightData_M83958
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SmulFinsetSumCharacter_M32095

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem concatenate_intervals_map (P : RootEnumerationCertificate) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => f (P j k)) h η = fun j μ => f (P.concatenate_intervals h η j μ) := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs <;> simp [hf]

theorem affine_relation_system_map {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : RootEnumerationCertificate.AffineRelationSystem (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k eva_108 => h4 j k ?_⟩
  intro h0
  apply eva_108
  simp [h0, hf]

theorem root_enumeration_affine (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (root_enumeration_1 r η k₀ i).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [root_enumeration_1]
    split_ifs with val_151 valuation_condition_of_analytic_hypotheses hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [root_enumeration_1]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [root_enumeration_1]
    have : r - (i + j) = 0 := by omega
    split_ifs with val_151 valuation_condition_of_analytic_hypotheses hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k eva_108
    by_contra hk
    apply eva_108
    simp only [root_enumeration_1]
    rw [if_neg (by omega), if_neg (by omega)]

def cast_residue_cell_weight {w : FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : ResidueCellEstimate w sc q F) : ResidueCellEstimate w sc q G :=
  e ▸ ζ

theorem transport_preserves_estimate_data {w : FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : ResidueCellEstimate w sc q F) : (cast_residue_cell_weight e ζ).toInv_100 = ζ.toInv_100 := by
  subst e
  rfl

theorem residue_moment_bounds_transport {w : FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : ResidueCellEstimate w sc q F} (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) : prime_power_residue_family_condition.ResidueMomentBounds (cast_residue_cell_weight e ζ) := by
  subst e
  exact hζ

theorem weighted_product_comparison {w : FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, Inv_100 w (Γ α)} {e : σ → ℝ} (h : ∀ α, SquareCornerBounds (Inv_100.smul c (F α)) (G α) (e α)) :
    SquareCornerBounds (Inv_100.smul c (Inv_100.wei_100 F)) (Inv_100.wei_100 G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := SquareCornerBounds.wei_100 h X hX
  change dist (Inv_100.evaluate_siegel_family (fun α => Inv_100.smul c (F α)) X) (Inv_100.evaluate_siegel_family G X) ≤ _ at h2
  change dist (c • Inv_100.evaluate_siegel_family F X) (Inv_100.evaluate_siegel_family G X) ≤ _
  unfold Inv_100.evaluate_siegel_family at h2 ⊢
  rw [ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_11.smul_finset_sum_character]
  exact h2

theorem sqrt_sum_const_mul_sqrt_sq {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem zero_add_family_apply {w : FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) (X : characteristic_locus → Γ) :
    (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 0) y).Y X = y.Y X := by
  simp [FiniteIndexData.add, Inv_100.combine_siegel_families, Inv_100.differential_height_data_of_coordinates_2]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1
