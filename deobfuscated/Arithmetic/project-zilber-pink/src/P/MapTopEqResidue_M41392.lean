module
public import P.SquareCornerBounds_M37104
import P.ResidueMapValuationMatrix_M34458
import P.AdjointRelationOfTraceSqEq_M88747
import P.BoundedParameterSetOfLoc_M68071
import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.FieldMeasureProducts

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}

theorem map_top_eq_residue (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) (v : C) :
    S.E.ControlledFiberMap S.E.Y ⊞₂ S.E.ControlledFiberMap (fun o => (S.E.complex_vector_action v o, S.E.integer_index_set.T₀ o)) = w.map_105 p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.initial_scale_eq, ← S.matrix_eq_period_product] at hB
  obtain ⟨hX, h_arg_6895, h_arg_12380⟩ := uniform_pair_iff.1 S.E.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨adj_101, -, h_arg_13854⟩ := uniform_pair_iff.1 h_arg_6895
  have hE : siegel_uniformization_1 (exi_114 S.E.integer_index_set.X S.E.integer_index_set.T₀) := uniform_pair_iff.2 ⟨hX, adj_101, h_arg_12380.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)⟩
  have h_loc_17772 : Indep (exi_114 S.E.integer_index_set.X S.E.integer_index_set.T₀) S.E.integer_index_set.T₁ := (Indep.indep_pair_reassoc h_arg_12380 h_arg_13854).1
  have h_loc_17103 : Indep (exi_114 S.E.integer_index_set.X S.E.integer_index_set.T₀) S.E.Y :=
    h_loc_17772.mono (FiniteMeasureModels.random_variable_relation_refl _) (S.E.integer_index_set.random_variable_refl ())
  obtain ⟨-, h_loc_20222⟩ := Indep.finite_polynomial_system_estimate hE h_loc_17103 fun y =>
    Equiv.prodCongr (Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N (S.E.ul v * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) y))) (Equiv.refl h_arg_11094)
  have hind : Indep S.E.Y (exi_114 (S.E.complex_vector_action v) S.E.integer_index_set.T₀) := h_loc_20222.symm
  have h_loc_7251 := (independent_sum_and_orthogonality (W := w.A.res p.1.P) hind).1
  have hc : witt_lift_matrix_condition (w.A.res p.1.P) (exi_114 S.E.Y (exi_114 (S.E.complex_vector_action v) S.E.integer_index_set.T₀)) =
      witt_lift_matrix_condition (w.A.res p.1.P) fun o => (S.E.integer_index_set.X o, S.E.integer_index_set.T₀ o, S.E.Y o) := by
    apply valuation_matrix_eq_of_same_fibers
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [exi_114, ResidueMeasureParameters.complex_vector_action, FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, h1, h2, h3]
    · intro o o' h
      simp only [exi_114, Prod.mk.injEq] at h
      obtain ⟨hY, h_loc_5661, hT⟩ := h
      simp only [ResidueMeasureParameters.complex_vector_action, FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, translate_coordinates, hY] at h_loc_5661
      simp only [add_left_inj] at h_loc_5661
      simp only [h_loc_5661, hT, hY]
  have hr : w.map_105 p (S.B.top w.W) = witt_lift_matrix_condition (w.A.res p.1.P) fun o => (S.E.integer_index_set.X o, S.E.integer_index_set.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact residue_map_valuation_matrix w.toMaskedCoefficientBounds p hB.exists_column_choice_for_det_product
  rw [hr, ← hc, h_loc_7251]

end com_125.Field.Quantitative_1.subspace_bound_condition.FieldMeasureProducts
