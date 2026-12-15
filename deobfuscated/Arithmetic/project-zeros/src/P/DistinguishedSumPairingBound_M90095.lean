module

public import P.EquivariantResiduePointEstimate_M35676
public import P.CongruenceFamilyUniform_M27115
public import P.ProjectivePointFieldBound_M53633
public import P.ExistsUniformWeightRelation_M93322
public import P.PresentationPolynomials_M34415
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distinguished_sum_pairing_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (F.weight_sequence_field_element)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := FiniteResidueFamilies.flat hH
  obtain ⟨c₂, h₂⟩ := FiniteResidueFamilies.small hH
  obtain ⟨c₃, h₃⟩ := FiniteResidueFamilies.exists_uniform_weight_relation hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.AffineRelationSystem (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.AffineRelationSystem c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.AffineRelationSystem c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, h_loc_5357, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have h_ne_zero_861 : E.A ≠ 0 := by
    have hβ := E.g.beta_condition
    have int_109 : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ int_109)).ne'
  have hR' : ∀ i, FiniteResidueFamilies.weight_sequence_value F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [FiniteResidueFamilies.weight_sequence_value, dif_neg hi]
      exact h_loc_5357.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, prime_power_fiber_scaling_finset_sum (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using h_loc_5357.zero
    | succ n ih =>
      rw [PrimeAverages.character_sum_range_succ h_loc_5357 (fun i _ => hu i)]
      exact h_loc_5357.box _ ih _ (hu n)
  have core_of_structural_hypotheses : ∀ j, FiniteResidueFamilies.tendsto_coeff_sum_smul F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.weight_sequence_field_element ∈ 𝒦 := h_loc_5357.smul _ _ hτ
  have h_loc_20502 : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := PrimeAverages.cone_sum_compatibility h_loc_5357 hx hy h_loc_5357.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, FiniteResidueFamilies.tendsto_coeff_sum_smul F j = FiniteResidueFamilies.weight_sequence_value F j ⊞₂ FiniteResidueFamilies.tendsto_coeff_sum_smul F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold FiniteResidueFamilies.tendsto_coeff_sum_smul
    rw [hn, hn', PrimeAverages.sum_character_range_succ h_loc_5357 (fun i _ => hR' _), zero_add]
    congr 1
    apply PrimeAverages.finset_sum_character_congr_1
    intro i _
    congr 1
    omega
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.index_le_scale
  have key : E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • (FiniteResidueFamilies.tendsto_coeff_sum_smul F 0 ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • (FiniteResidueFamilies.tendsto_coeff_sum_smul F F.S.r ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element))) :=
    FiniteResidueFamilies.equivariant_residue_point_estimate E.indep F.B hB F.S.r (FiniteResidueFamilies.weight_sequence_value F) (FiniteResidueFamilies.weight_sequence_value F) (FiniteResidueFamilies.wt F)
      (fun j => E.S.exists_fixed_tripotent_of_idempotent (E.A • (FiniteResidueFamilies.tendsto_coeff_sum_smul F j ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element)))
      (fun j hj => FiniteResidueFamilies.presentation_polynomials E F j hj) hw hap
      (fun j hj => by
        show E.S.exists_fixed_tripotent_of_idempotent (E.A • (FiniteResidueFamilies.tendsto_coeff_sum_smul F j ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element)) =
          E.S.exists_fixed_tripotent_of_idempotent (E.A • (FiniteResidueFamilies.weight_sequence_value F j ⊞₂ (FiniteResidueFamilies.tendsto_coeff_sum_smul F (j + 1) ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element)))
        rw [hsplit j hj, h_loc_20502 _ _ _ (hR' j) (core_of_structural_hypotheses _) ht])
      (fun j _ => rfl)
  have err := FiniteResidueFamilies.scaled_gamma_le_beta_div_pow k E hk F.S.r h_linIndep_34
  have hlast : E.A • (FiniteResidueFamilies.tendsto_coeff_sum_smul F F.S.r ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element) = F.weight_sequence_field_element := by
    simp [FiniteResidueFamilies.tendsto_coeff_sum_smul, smul_smul, mul_inv_cancel₀ h_ne_zero_861]
  have h_loc_15793 : E.A • (FiniteResidueFamilies.tendsto_coeff_sum_smul F 0 ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element) = ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element := by
    rw [smul_metric_cone_box, smul_smul, mul_inv_cancel₀ h_ne_zero_861, one_smul]
    congr 1
    unfold ArithmeticDistribution.weight_sequence_element_2 BlowupSequenceOpenCover.residue_family_element FiniteResidueFamilies.tendsto_coeff_sum_smul
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [PrimeAverages.sum_character_range_eq_univ h_loc_5357 (fun i _ => hR' i)]
    apply PrimeAverages.finset_sum_character_congr_1
    intro i _
    rw [FiniteResidueFamilies.weight_sequence_value, dif_pos i.isLt]
  rw [hlast, h_loc_15793] at key
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution

end
