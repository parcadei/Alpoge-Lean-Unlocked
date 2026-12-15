module

public import P.UltrascaleValuationFamily_M97227
public import P.PadicComplexValuation_M73159
public import P.ResidueConditionAddSmul_M99695
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.MaximalIdealMapFixed_M92488
public import P.ExistsQuotientProductEquiv_M08145
public import P.CharacteristicFamilyPostcomp_M47067
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.LocalFieldMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem projection_component_eq_zero {K : Type} [Field K] (V : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, characteristic_locus → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (exists_iterate_close_to_constant V Z t).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.mul_volume_ball_le_lintegral_of_circle_average = 0) → (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, Mri_100.filtration_sum_projection, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold exists_iterate_close_to_constant prime_power_fiber_scaling_finset_sum
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [Mri_100.residue_weight_eq_succ, com_125.projection_action_eq_zero_of_loc V (hL j), mul_zero]

theorem algebraic_coordinate_estimate (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (h_le_2645 : siegel_uniformization_1 (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : place_index p ∣ ω) (s : (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + residue_coordinates p (W α) o) (fun o γ => X γ o) ∧
      joint_observable_condition (fun α o => p.1.ι (s (fun γ => X γ o) α) + residue_coordinates p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := com_125.Field.PrimeIdeals.exists_quotient_product_equiv (w.is_transcendence_basis_sum_elim 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, h_loc_10636⟩ := uniform_pair_iff.1 h_le_2645
  have hE : siegel_uniformization_1 fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hW _
  have h_loc_16937 : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    h_loc_10636.symm.mono (fun o o' h => by simp only [h]) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _)
  have hS := Indep.finite_polynomial_system_estimate hE h_loc_16937 fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + residue_coordinates p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [residue_coordinates, FlatUltrafilterModel.conjugate_integer_family]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _), ?_⟩
  have hF := (joint_iff_marginals_and_independence.1 hS.1).2
  have hc := characteristic_family_postcomp hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem scale_ball_coordinate_estimate {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {is_degree_bound : FilteredNilpotentGenerators} (hBX : is_degree_bound.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → characteristic_locus → prime_field_alg_closure p.1.P)
    (hY : Y = (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) ∨ Y = fun α => residue_coordinates p (W α)) :
    w.toMaskedCoefficientBounds.map_105 p (exists_iterate_close_to_constant w.W Y t ⊞₂ is_degree_bound.top w.W) = exists_iterate_close_to_constant (w.A.res p.1.P) Y t ⊞₂ is_degree_bound.top (w.A.res p.1.P) := by
  have h_finite_46 : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ joint_observable_condition Y := by
    rcases hY with rfl | rfl
    · have := algebraic_coordinate_estimate w p hG.inherited_identity hG.dvd fun x α => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (x (pos α))
      simpa only [residue_coordinates, FlatUltrafilterModel.conjugate_integer_family] using this
    · have := algebraic_coordinate_estimate w p hG.inherited_identity hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := h_finite_46
  have h_loc_10063 : ∀ α, Loc (Y α) := hF.1
  have h_loc_4551 : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : is_degree_bound.top w.W = witt_lift_matrix_condition w.W (fun o α => X (pos α) o) := by
    unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition
    rw [hBX]
  have h_mem_1482 : is_degree_bound.top (w.A.res p.1.P) = witt_lift_matrix_condition (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition
    rw [hBX]
  rw [htop, h_mem_1482, GlobalFieldMeasure.residue_condition_add_smul_1 w p (com_125.Field.Quantitative_1.ScaleStepHypotheses.bounded_parameter_of_local_family w.toMaskedCoefficientBounds Y t h_loc_10063)
    (projection_component_eq_zero w.W h_loc_10063 t) h_loc_4551 hBX.exists_column_choice_for_det_product, com_125.Field.Quantitative_1.restrict_iterate_eq_residue_iterate (w := w) p hF h_loc_10063 t]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.LocalFieldMeasure_2

namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scale_ball_coordinate_estimate {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {is_degree_bound : FilteredNilpotentGenerators} (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → characteristic_locus → prime_field_alg_closure p.1.P)
    (hY : Y = (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) ∨ Y = fun α => residue_coordinates p (W α)) :
    w.toMaskedCoefficientBounds.map_105 p (exists_iterate_close_to_constant w.W Y t ⊞₂ is_degree_bound.top w.W) = exists_iterate_close_to_constant (w.A.res p.1.P) Y t ⊞₂ is_degree_bound.top (w.A.res p.1.P) :=
  LocalFieldMeasure_2.scale_ball_coordinate_estimate hG hBX t Y hY

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicMeasure_3
