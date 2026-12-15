module
public import P.FlatBoundOfSurjectiveTests_M37043
public import P.ValuativeScaleFamily_M41321
public import P.ScaleSeparationEstimates_M45132
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183
public import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_family_rank_bound {w : FlatUltrafilterModel L} {c c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
    {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)} (U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps) (p : PadicComplexValuation L)
    (hp : p ∈ Ps) : place_index p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.exists_place_index_pow
  have hT : (100 : ℝ) ≤ sc.T := K.hundred_le_parameter
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.beta_condition
    rwa [inv_le_one₀ this] at hβ₁
  have has_independent_restrictions : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.scaled_beta_cube_le_gamma
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at has_independent_restrictions
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at has_independent_restrictions
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem galois_ball_family_estimate (hH : galois_field_measure_condition L) : ∃ h_arg_2484 : ℕ, 10 ≤ h_arg_2484 ∧ ∀ c₂ : ℕ, h_arg_2484 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s → σ = 1 →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) (weighted_residue_coordinate w p U.lv.normalization_eq Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨h_arg_6405, -, hg⟩ := flat_bound_of_surjective_tests (L := L) hH
  refine ⟨max 10 h_arg_6405, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have hlo_156 : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have mem_bot_of_is_algebraic : h_arg_6405 ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := replicated_valuation_estimate (L := L) c₂ cF hlo_156
  obtain ⟨c₃, h₃⟩ := exists_uniform_rank_one_constants (L := L) c₂ cF hlo_156
  obtain ⟨c₄, h₄⟩ := rank_one_family_bound (L := L) c₂ cF hlo_156
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.h_arg_7989
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hlo_110 : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have extended_function_family := U.paired_bounds p hp
  have hpos : K.U.SmallRangeSequence fun α => ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.small_range_sequence_of_bounds fun α => extended_function_family.2 (Sum.inl α)
  have h_loc_20584 : siegel_uniformization_1 (fun o γ => U.lv.normalization_eq γ o) := (uniform_pair_iff.1 U.lv.local_measure_condition_8).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.exists_place_index_pow
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := exists_independent_subset_rank_bound (κ → mem_of_coordinate_extension w.D K.Γ) h_loc_20584.1
  have hW : siegel_uniformization_1 (fun o => ((fun γ => U.lv.normalization_eq γ o), (fun α => E o α))) :=
    uniform_pair_iff.2 ⟨h_loc_20584, hE, hI.symm⟩
  have hdvd : place_index p ∣ K.Γ := scaled_family_rank_bound U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hC U
  have h_loc_6445 := h₄ c hlo_110 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hC U
  have key := hg c₂ mem_bot_of_is_algebraic cF hcF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ K (local_coordinate_family κ Ps sc.n)
    (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) _ U.lv.Λ le_rfl extended_function_family hcard U.lv.normalization_eq h_loc_20584 h_loc_6445
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
