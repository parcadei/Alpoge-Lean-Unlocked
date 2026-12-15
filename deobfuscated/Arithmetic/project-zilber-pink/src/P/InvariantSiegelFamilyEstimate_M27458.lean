module
public import P.UltrafilterGaloisBounds_M67883
public import P.FiltrationEstimateOfIndep_M42752
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.SumCharacterMap_M52599
public import P.LieRepresentationOfAdjointGeneration_M09290
public import P.FinsetSumCharacterCongr_M81169

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Inv_100.invariant_siegel_family_estimate_1 {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {Alg_100 : κ ⊕ ι → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.Inv_100 sc (κ ⊕ ι) Alg_100 a o) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 (fun t γ => X γ t)) :
    Λ.field_range_le_of_ratios_generate X = prime_power_fiber_scaling_finset_sum Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, isi_100 (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 = ∑ γ, isi_100 (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := joint_iff_marginals_and_independence.1 hX
  have hx : ∀ γ, mem_polar_cone_1 (Λ.part γ (X γ)) ∧ bou_100 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.preserved_under_nonneg_shift γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := com_125.Field.Ext.is_dense_of_hypotheses w.toExt
  obtain ⟨𝒦, h_loc_5357, hmem, hN⟩ := exists_pairing_cone_subset_polar hU.2 hx
  have hA : prime_power_fiber_scaling_finset_sum Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    h_loc_5357.finset_sum_mem_cone fun α _ => hmem _
  have hB : prime_power_fiber_scaling_finset_sum Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    h_loc_5357.finset_sum_mem_cone fun i _ => hmem _
  have hP : Λ.field_range_le_of_ratios_generate X ∈ 𝒦 := h_loc_5357.finset_sum_mem_cone fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (com_125.Field.Quantitative_1.filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hU.2 hx hx).2.1⟩
  · refine h_loc_5357.ext hP (h_loc_5357.box _ hA _ hB) fun z hz => ?_
    rw [h_loc_5357.add _ hA _ hB z hz, com_125.Field.Quantitative_1.FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate, h_loc_5357.sum_bilinear_form_le hz fun γ _ => hmem γ, h_loc_5357.sum_bilinear_form_le hz fun α _ => hmem _,
      h_loc_5357.sum_bilinear_form_le hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have wed_100 : ∀ γ, mem_polar_cone_1 (v γ) ∧ bou_100 (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨PrimeAverages.zero_mem_polar_cone, ProjectiveKobayashiChain.bounded_parameter_set_at_zero _⟩
      · exact hx _
    have h_loc_2970 : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact h_loc_5357.zero
      · exact hmem _
    have h_loc_6245 : prime_power_fiber_scaling_finset_sum Finset.univ v = prime_power_fiber_scaling_finset_sum Finset.univ (v ∘ Function.Embedding.inr) :=
      h_loc_5357.sum_character_equiv Function.Embedding.inr h_loc_2970 (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (com_125.Field.Quantitative_1.filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hU.2 wed_100 wed_100).2.1
    rw [h_loc_6245, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, isi_100]

theorem Inv_100.invariant_sum_family_bound {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {Alg_100 : κ ⊕ ι → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.Inv_100 sc (κ ⊕ ι) Alg_100 a o) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 (fun t γ => X γ t))
    {scale_eq_1 : Type} (Z : characteristic_locus → scale_eq_1) (int_109 : ∀ i, ∃ f : scale_eq_1 → mem_of_coordinate_extension w.D (Alg_100 (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    bou_100 Z (prime_power_fiber_scaling_finset_sum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := joint_iff_marginals_and_independence.1 hX
  refine (box_cone_and_is_closed_of_bounded_parameters Z).1.prime_power_fiber_scaling_finset_sum fun i _ => ?_
  obtain ⟨f, hf⟩ := int_109 i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
