module
public import P.RelativeDifferentialPointData_M26888
public import P.InvariantSiegelFamilyComparison_M07382

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_family_estimate_1 {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 (fun o γ => X γ o)) (exists_common_period_mod_ideal : κ → ν)
    (hinj : Function.Injective exists_common_period_mod_ideal) (house_zero_2 : ∀ α, Λ.part (exists_common_period_mod_ideal α) = 0) (hft : ∀ α, K.finite_scale_condition (Alg_100 (exists_common_period_mod_ideal α)))
    (X₀ : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α))) (h_le_5730 : siegel_uniformization_1 (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) fun α => X (exists_common_period_mod_ideal α))) =
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) X₀)) := by
  classical
  have h_le_8708 : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 hX).1
  let S := {γ : ν // γ ∉ Set.range exists_common_period_mod_ideal}
  let f : (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) → (∀ γ : S, mem_of_coordinate_extension w.D (Alg_100 γ.1)) × (∀ α, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α))) :=
    fun x => (fun γ => x γ.1, fun α => x (exists_common_period_mod_ideal α))
  have hcast : ∀ (b : ∀ α, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α))) (α α' : κ) (e : exists_common_period_mod_ideal α' = exists_common_period_mod_ideal α),
      cast (congrArg (fun γ => mem_of_coordinate_extension w.D (Alg_100 γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range exists_common_period_mod_ideal
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range exists_common_period_mod_ideal then
          cast (congrArg (fun γ => mem_of_coordinate_extension w.D (Alg_100 γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : exists_common_period_mod_ideal α ∈ Set.range exists_common_period_mod_ideal := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let upper_half_plane_twist := Equiv.ofBijective f hf
  have hAB : siegel_uniformization_1 (exi_114 (fun o (γ : S) => X γ.1 o) (fun o α => X (exists_common_period_mod_ideal α) o)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX upper_half_plane_twist
  let e2 := (upper_half_plane_twist.prodCongr (Equiv.refl (∀ α, mem_of_coordinate_extension w.D (Alg_100 (exists_common_period_mod_ideal α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have h_loc_14856 : siegel_uniformization_1 (exi_114 (exi_114 (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (exists_common_period_mod_ideal α) o)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_5730 e2
  obtain ⟨k, h_loc_24641, h_loc_22556⟩ := siegel_uniformization_1.weight_three_modular_form_comparison hAB (siegel_uniformization_1.exists_level_three_translate h_loc_14856)
  have hoff : ∀ γ, γ ∉ Set.range exists_common_period_mod_ideal → prime_power_lift_condition_reindex k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun h_loc_24641 o) ⟨γ, h⟩
  have h_finite_90 : ∀ α, prime_power_lift_condition_reindex k (X (exists_common_period_mod_ideal α)) = X₀ α := fun α => funext fun o => congrFun (congrFun h_loc_22556 o) α
  have exists_ad_nilpotent_eigenvector_of_row_pairings : k • Λ.field_range_le_of_ratios_generate X = Λ.field_range_le_of_ratios_generate X := by
    rw [AdelicIntegration_4.invariant_siegel_family_comparison_2 Λ X (fun γ => prime_power_lift_condition_reindex k (X γ)) h_le_8708 k (fun γ => rfl)]
    unfold FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range exists_common_period_mod_ideal
    · obtain ⟨α, rfl⟩ := h
      simp [house_zero_2 α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have h_loc_19378 : k • K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) (fun α => X (exists_common_period_mod_ideal α)) =
      K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) X₀ := by
    unfold FlatUltrafilterModel.UltrascaleGrowthEstimates.small_range_observable
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [(K.U.coordinate_polynomial_sum α _ _ _).eqv k _ (h_le_8708 (exists_common_period_mod_ideal α)), h_finite_90 α]
  have h_loc_10644 : ∀ y : w.W.M.F, w.map_105 p (k • y) = k • w.map_105 p y := fun y => MaskedCoefficientBounds.residue_map_permute _ _ k y
  rw [← bilinear_form_smul_invariant_1 k (w.map_105 p (Λ.field_range_le_of_ratios_generate X)), ← h_loc_10644, ← h_loc_10644, exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_19378]

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
