module
public import P.ExtendCoordinateFamily_M91243
public import P.LocalDerivationDefectEqZero_M57806
public import P.FilteredPairCompatible_M28274
public import P.IterateSatisfiesMask_M21605
public import P.PreservedUnderNonnegShift_M98724
public import P.BoundedProjectionMono_M31825
public import P.CoordinateFamilyIndependence_M07711
public import P.IndepResidueCoordinateSub_M19369
public import P.ExistsUniformTraceBound_M30734
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M50030
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticIntegration_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure_3 com_125.Field.Quantitative_1.subspace_bound_condition.LocalDensity

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_coordinates_congr (p : PadicComplexValuation L) {w : FlatUltrafilterModel L} {N : ℕ} (Z : characteristic_locus → mem_of_coordinate_extension w.D N) {o o' : characteristic_locus} (h : Z o = Z o') :
    residue_coordinates p Z o = residue_coordinates p Z o' := by
  have e : w.conjugate_integer_family 1 Z o = w.conjugate_integer_family 1 Z o' := by
    show exists_uniform_adjoint_residual_bound _ (Z o) = exists_uniform_adjoint_residual_bound _ (Z o')
    rw [h]
  unfold residue_coordinates
  rw [e]

theorem loc_of_observable_relation {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z) (h : observable_relation Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := int_109
  exact ⟨I, fun o o' h_loc_22284 => h o o' (hI h_loc_22284)⟩

theorem invariant_family_valuation_bound (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {sc : RationalUltrascale} {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ}
    [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (h_loc_15097 : place_index p ∣ Alg_100 y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W (Function.update (fun α => residue_coordinates p (X (pos α))) α₀
        (fun o => residue_coordinates p (X x) o - residue_coordinates p (X y) o)) s)) ≤
      (w.exists_alg_closed_valuation_extension p).b (Λ.field_range_le_of_ratios_generate X) (valuation_extension_point w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := com_125.Field.Ext.is_dense_of_hypotheses w.toExt
  obtain ⟨h_loc_20584, -⟩ := joint_iff_marginals_and_independence.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → residue_coordinates p (X γ) = residue_coordinates p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : characteristic_locus},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : characteristic_locus → prime_field_alg_closure p.1.P := fun o => residue_coordinates p (X x) o - residue_coordinates p (X y) o with hD
  set Z₁ : κ → characteristic_locus → prime_field_alg_closure p.1.P := Function.update (fun α => residue_coordinates p (X (pos α))) α₀ D with h_loc_16244
  set Z₂ : κ → characteristic_locus → prime_field_alg_closure p.1.P := Function.update (fun α => residue_coordinates p (X (pos α))) α₀ (residue_coordinates p (X y)) with h_loc_9389
  set Z' : κ → characteristic_locus → Option (mem_of_coordinate_extension w.D (Alg_100 x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, observable_relation (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_loc_16244, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, residue_coordinates_congr p (X x) hx',
        residue_coordinates_congr p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_loc_16244, hZ', Function.update_of_ne hα, if_neg hα, residue_coordinates_congr p (X (pos α)) hp']
  have hf₂ : ∀ α, observable_relation (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_loc_9389, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, residue_coordinates_congr p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_loc_9389, hZ', Function.update_of_ne hα, if_neg hα, residue_coordinates_congr p (X (pos α)) hp']
  have h_loc_20067 : ∀ α, observable_relation (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have h_loc_7903 : ∀ α, observable_relation (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : joint_observable_condition fun α => exi_114 (Z₁ α) (Z' α) := coordinate_family_independence hX _ S hS hf₁
  have hP₂ : joint_observable_condition fun α => exi_114 (Z₂ α) (Z' α) := coordinate_family_independence hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    indep_of_disjoint_coordinates hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have h_loc_17435 : observable_relation (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := indep_residue_coordinate_sub w p (uniform_pair_iff.2 ⟨h_loc_20584 x, h_loc_20584 y, hxy'⟩) h_loc_15097
      refine h0.mono ?_ h_loc_17435
      intro o o' h
      simp only [h_loc_16244, Function.update_self]
      exact h
    · refine indep_of_disjoint_coordinates hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_loc_16244, Function.update_of_ne hα]
        exact residue_coordinates_congr p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ h_loc_17435)
      intro o o' h
      simp only [h_loc_9389, Function.update_self]
      exact residue_coordinates_congr p _ h
    · refine indep_of_disjoint_coordinates hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_loc_9389, Function.update_of_ne hα]
        exact residue_coordinates_congr p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, h_mem_1976⟩ := siegel_uniformization_1.periodic_relation_of_coefficients (h_loc_20584 x)
    (indep_of_disjoint_coordinates hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = witt_lift_matrix_condition w.W (X x) := by
    show w.W.F (configuration_space.F B.exists_complex_lattice_realization) = w.W.F (configuration_space.F (Setoid.ker (X x)))
    rw [hB]
  have h_loc_10043 : exists_iterate_close_to_constant w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold exists_iterate_close_to_constant
    rw [sum_character_eq_single (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, valuation_matrix_const, MetricCone.smul_zero_1])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact valuation_matrix_eq_of_same_fibers (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : exists_iterate_close_to_constant w.W Z₁ s ⊞₂ s α₀ • B.top w.W = exists_iterate_close_to_constant w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← h_loc_10043, ← com_125.Field.Quantitative_1.iterate_close_pair (h := w.toMaskedCoefficientBounds) Z₁ Z' hP₁ hi₁ s,
      ← com_125.Field.Quantitative_1.iterate_close_pair (h := w.toMaskedCoefficientBounds) Z₂ Z' hP₂ hi₂ s]
    unfold exists_iterate_close_to_constant
    refine PrimeIndexedMeasures.finset_sum_character_congr_1 fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine valuation_matrix_eq_of_same_fibers ?_ ?_
      · intro o o' h
        simp only [h_loc_16244, h_loc_9389, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, residue_coordinates_congr p (X x) h2, h1]
      · intro o o' h
        simp only [h_loc_16244, h_loc_9389, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, residue_coordinates_congr p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [h_loc_16244, h_loc_9389, Function.update_of_ne hj]
  have hR : valuation_extension_point w p X (Function.update pos α₀ y) s = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W Z₂ s) := by
    unfold valuation_extension_point
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [h_loc_9389, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [h_loc_9389, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : exists_iterate_close_to_constant w.W Z₁ s = exists_iterate_close_to_constant w.W Z₂ s := by
      unfold exists_iterate_close_to_constant
      refine PrimeIndexedMeasures.finset_sum_character_congr_1 fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul]
      · simp only [h_loc_16244, h_loc_9389, Function.update_of_ne hj]
    rw [h12]
  have h_ne_66 : ∀ γ, γ ≠ x → B.filtered_generator_condition (X γ) := by
    intro γ hγ
    refine ⟨(h_loc_20584 γ).1, le_trans h_mem_1976.2 (ker_le_of_observable_relation ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have h_ne_29 : ∀ γ, γ ≠ x → B.uniform_polynomial_criterion w.W (witt_lift_matrix_condition w.W (residue_coordinates p (X γ))) := by
    intro γ hγ
    have hf : observable_relation (residue_coordinates p (X γ)) (X γ) := fun o o' h => residue_coordinates_congr p _ h
    have hl : Loc (residue_coordinates p (X γ)) := loc_of_observable_relation (h_loc_20584 γ).1 hf
    exact bou_100.exists_common_exceptional_integer (bounded_parameter_set_of_loc hl) ⟨hl, le_trans (h_ne_66 γ hγ).2 (ker_le_of_observable_relation hf)⟩
  have hcone : BoxCone {u : w.W.M.F | B.uniform_polynomial_criterion w.W u} := (FilteredNilpotentGenerators.polynomial_criterion_closed_box_cone B).1
  have hkx : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (exists_iterate_close_to_constant w.W Z₂ s) := by
    refine FilteredNilpotentGenerators.local_affine_relation ?_
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun j => s j • witt_lift_matrix_condition w.W (Z₂ j)) ∈ {u : w.W.M.F | B.uniform_polynomial_criterion w.W u}
    refine hcone.prime_power_fiber_scaling_finset_sum fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [h_loc_9389, Function.update_self]
      exact h_ne_29 y (Ne.symm hxy)
    · simp only [h_loc_9389, Function.update_of_ne hj]
      exact h_ne_29 (pos j) (hpx j hj)
  have hkp : ∀ γ, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact FilteredNilpotentGenerators.weighted_condition_of_power_series (evaluation_of_bounded_parameters hB (Λ.fix _ _ (h_loc_20584 _)))
    · exact FilteredNilpotentGenerators.local_affine_relation (bou_100.exists_common_exceptional_integer (Λ.fix γ (X γ) (h_loc_20584 γ)) (h_ne_66 γ hγ))
  have h_le_4016 : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) := by
    have com_109 : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (0 : w.W.M.F) := FilteredNilpotentGenerators.local_affine_relation hcone.zero
    show Mri_100.weighted_witt_matrix_condition _ _ (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => Λ.part γ (X γ))
    unfold prime_power_fiber_scaling_finset_sum
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact com_109
    | cons a l ih => exact weighted_matrix_condition_add_1 w.toMaskedCoefficientBounds B (hkp a) ih
  have h_le_3902 : (Λ.field_range_le_of_ratios_generate X).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (projection_fold_eq_zero (h := w.toMaskedCoefficientBounds) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.preserved_under_nonneg_shift γ (X γ) (h_loc_20584 γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨h_loc_8599, h_arg_13634⟩ := scaled_valuation_matrix_condition w.toMaskedCoefficientBounds B hs0 hkx
  have h_loc_17810 := (scaled_valuation_matrix_condition w.toMaskedCoefficientBounds B hs0 h_le_4016).2
  have hx : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds (exists_iterate_close_to_constant w.W Z₁ s) :=
    com_125.Field.Quantitative_1.iterate_satisfies_mask Z₁ (coordinate_family_independence hX Z₁ S hS h_loc_20067) s
  have hx' : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds (exists_iterate_close_to_constant w.W Z₂ s) :=
    com_125.Field.Quantitative_1.iterate_satisfies_mask Z₂ (coordinate_family_independence hX Z₂ S hS h_loc_7903) s
  have hT : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds (s α₀ • B.top w.W) := by
    rw [htop]
    exact (com_125.Field.Quantitative_1.valuation_condition_of_local_1 (h_loc_20584 x).1).smul _
  have hT' : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds (s α₀ • B.exi_106 w.W) := (com_125.Field.Quantitative_1.filtered_generators_condition B).smul _
  exact com_125.Field.Quantitative_1.weighted_matrix_of_add_eq p hx hx' hT hT' h_loc_8599 he h_arg_13634 h_loc_17810 h_le_3902

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticIntegration_4
