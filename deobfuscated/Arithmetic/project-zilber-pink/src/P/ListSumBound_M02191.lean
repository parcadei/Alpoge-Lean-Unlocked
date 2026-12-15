module
public import P.FiniteGroupCoordinateComparison_M87540
public import P.FilteredPairCompatible_M28274
public import P.ExistsUniformTraceBound_M30734

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_matrix_zero_1 (w : FlatUltrafilterModel L) (B : FilteredNilpotentGenerators) : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) 0 := by
  rw [(filtered_pair_compatible w.toMaskedCoefficientBounds B).filtration_split_iff]; simp

theorem list_sum_bound (w : FlatUltrafilterModel L) (B : FilteredNilpotentGenerators) (l : List w.W.M.F)
    (h : ∀ x ∈ l, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) x) :
    Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using weighted_matrix_zero_1 w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact weighted_matrix_condition_add_1 w.toMaskedCoefficientBounds B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem character_sum_bound (w : FlatUltrafilterModel L) (B : FilteredNilpotentGenerators) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (u i)) : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  exact list_sum_bound w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem pairing_fold_zero (w : FlatUltrafilterModel L) (B : FilteredNilpotentGenerators) (l : List w.W.M.F)
    (h : ∀ x ∈ l, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) x) (h0 : ∀ x ∈ l, matrix_family_bilinear_form (B.exi_106 w.W) x = 0) :
    matrix_family_bilinear_form (B.exi_106 w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have h_loc_8599 := (filtered_pair_compatible w.toMaskedCoefficientBounds B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := list_sum_bound w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [h_loc_8599.pairing_add_of_complementary (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem pairing_character_sum (w : FlatUltrafilterModel L) (B : FilteredNilpotentGenerators) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (u i)) (h0 : ∀ i, matrix_family_bilinear_form (B.exi_106 w.W) (u i) = 0) :
    matrix_family_bilinear_form (B.exi_106 w.W) (prime_power_fiber_scaling_finset_sum s u) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  refine pairing_fold_zero w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem ultrascale_ball_bound {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.SmallRangeSequence N) (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (hL : siegel_uniformization_1 (fun o α => iterated_ratio_closure α o)) (α : κ) (B : FilteredNilpotentGenerators)
    (hB : B.Is (iterated_ratio_closure α)) (hoff : B.filtered_generator_condition (fun o (β : {β // β ≠ α}) => iterated_ratio_closure β o)) :
    Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (K.U.small_range_observable N hN iterated_ratio_closure) := by
  haveI := w.toMaskedCoefficientBounds.toExt.is_dense_of_hypotheses
  obtain ⟨hu, -⟩ := joint_iff_marginals_and_independence.1 hL
  obtain ⟨Λ, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.small_range_observable N hN iterated_ratio_closure = prime_power_fiber_scaling_finset_sum Finset.univ fun γ => Λ.part γ (iterated_ratio_closure γ) := (exists_ad_nilpotent_eigenvector_of_row_pairings iterated_ratio_closure hL).symm
  rw [e]
  refine character_sum_bound w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact top_matrix_condition w.toMaskedCoefficientBounds B (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB (Λ.fix γ _ (hu γ)))
  · have wed_100 : B.filtered_generator_condition (iterated_ratio_closure γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B (Λ.preserved_under_nonneg_shift γ _ (hu γ)) (bou_100.exists_common_exceptional_integer (Λ.fix γ _ (hu γ)) wed_100)).1

theorem ultrascale_ball_approximation {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.SmallRangeSequence N) (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (hL : siegel_uniformization_1 (fun o α => iterated_ratio_closure α o)) (B : FilteredNilpotentGenerators)
    (hoff : B.filtered_generator_condition (fun o α => iterated_ratio_closure α o)) :
    Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (K.U.small_range_observable N hN iterated_ratio_closure) ∧ matrix_family_bilinear_form (B.exi_106 w.W) (K.U.small_range_observable N hN iterated_ratio_closure) = 0 := by
  haveI := w.toMaskedCoefficientBounds.toExt.is_dense_of_hypotheses
  obtain ⟨hu, -⟩ := joint_iff_marginals_and_independence.1 hL
  obtain ⟨Λ, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.small_range_observable N hN iterated_ratio_closure = prime_power_fiber_scaling_finset_sum Finset.univ fun γ => Λ.part γ (iterated_ratio_closure γ) := (exists_ad_nilpotent_eigenvector_of_row_pairings iterated_ratio_closure hL).symm
  have hk : ∀ γ, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ.part γ (iterated_ratio_closure γ)) ∧ matrix_family_bilinear_form (B.exi_106 w.W) (Λ.part γ (iterated_ratio_closure γ)) = 0 := by
    intro γ
    have wed_100 : B.filtered_generator_condition (iterated_ratio_closure γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B (Λ.preserved_under_nonneg_shift γ _ (hu γ)) (bou_100.exists_common_exceptional_integer (Λ.fix γ _ (hu γ)) wed_100)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨character_sum_bound w B _ _ fun γ => (hk γ).1,
    pairing_character_sum w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample
