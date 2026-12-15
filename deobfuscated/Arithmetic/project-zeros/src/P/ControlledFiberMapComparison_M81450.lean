module

public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.PlaceVolume_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p}

theorem controlled_fiber_map_comparison (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) :
    ∃ B : FilteredNilpotentGenerators, B.Is (fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o)) ∧
      Mri_100.compatible_ring_filtrations (S.dist_le_of_rare_residue_error (B.top w.W)) (S.dist_le_of_rare_residue_error (B.exi_106 w.W)) ∧
      ∀ v, D.ControlledFiberMap D.Y ⊞₂ D.ControlledFiberMap (fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) = S.dist_le_of_rare_residue_error (B.top w.W) := by
  classical
  have h_loc_732 := D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hE : siegel_uniformization_1 (exi_114 (fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o)) D.integer_index_set.T₁) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_732 (Equiv.prodAssoc (mem_of_coordinate_extension w.D N) h_arg_11094 h_arg_10458).symm
  obtain ⟨h_loc_1940, -, hind⟩ := uniform_pair_iff.1 hE
  have h_mem_1021 : siegel_uniformization_1 D.Y := D.integer_index_set.uniform_comparison (.inr ())
  have h_loc_8355 : Ari_102.PrimeLocalAnalysis.Indep (fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.integer_index_set.random_variable_refl ())
  have hP : siegel_uniformization_1 (exi_114 (fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o)) D.Y) := uniform_pair_iff.2 ⟨h_loc_1940, h_mem_1021, h_loc_8355⟩
  have hT : siegel_uniformization_1 fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hP (Equiv.prodAssoc (mem_of_coordinate_extension w.D N) h_arg_11094 (mem_of_coordinate_extension w.D (Alg_100 (.inr ()))))
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hT (ResidueSums.indep_const_of_loc hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_pair_smul_generators S B 1
  · intro v
    let e : mem_of_coordinate_extension w.D (Alg_100 (.inr ())) → (mem_of_coordinate_extension w.D N × h_arg_11094) ≃ (mem_of_coordinate_extension w.D N × h_arg_11094) := fun y =>
      (Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N (D.ul v * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) y))).prodCongr (Equiv.refl h_arg_11094)
    obtain ⟨h_loc_10340, h_ne_5⟩ := Indep.finite_polynomial_system_estimate h_loc_1940 h_loc_8355 e
    have hV : (fun o => e (D.Y o) (D.integer_index_set.X o, D.integer_index_set.T₀ o)) = fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o) := by
      funext o
      simp [e, ResidueMeasureParameters.complex_vector_action, FlatUltrafilterModel.galois_translate, translate_coordinates]
    rw [hV] at h_loc_10340 h_ne_5
    have h_loc_6447 : siegel_uniformization_1 (exi_114 D.Y fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) := uniform_pair_iff.2 ⟨h_mem_1021, h_loc_10340, h_ne_5.symm⟩
    rw [← (ExtendedRiemannHypothesis_1.EquivariantResidueModel.controlled_fiber_orthogonal S h_loc_6447).1]
    show S.dist_le_of_rare_residue_error (witt_lift_matrix_condition w.toMaskedCoefficientBounds.W _) = S.dist_le_of_rare_residue_error (B.top w.W)
    rw [FilteredNilpotentGenerators.Is.top hB]
    congr 1
    apply valuation_matrix_eq_of_same_fibers
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [exi_114, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [ResidueMeasureParameters.complex_vector_action, FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, translate_coordinates, hX, hY]
    · intro o o' h
      simp only [exi_114, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [ResidueMeasureParameters.complex_vector_action, FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, translate_coordinates, hY] at hX
      exact (add_right_cancel hX : D.integer_index_set.X o = D.integer_index_set.X o')

end ExtendedRiemannHypothesis_1.GaloisAction.PlaceVolume_1
