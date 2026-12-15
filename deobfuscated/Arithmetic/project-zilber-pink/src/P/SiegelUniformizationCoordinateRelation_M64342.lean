module
public import P.MapProductLeDegreeFiltration_M98476
public import P.PrimeWindowTransformEstimate_M91050
public import P.ResidueMapValuationMatrix_M34458
public import P.CardCoordinateExtension_M32419
public import P.PrimePowerLiftConditionReindex_M74183
public import P.BoundedParameterSetOfLoc_M68071
public import P.EventFunctionalMono_M01722
public import P.FinsetSumCharacterCongr_M50030
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.MeasureScaleEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_coordinate_relation (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {T : ℝ} {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094]
    [Fintype h_arg_10458] (X : characteristic_locus → mem_of_coordinate_extension w.D N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458) (h_loc_732 : siegel_uniformization_1 fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T)
    (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (U : characteristic_locus → 𝓞 L) (hU : observable_relation U T₁) :
    ∃ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).map_105 (matrix_reindex_condition.top w.W) ⊞₂ (w.res p).map_105 (matrix_reindex_condition.exi_106 w.W) = 0 ∧
      ∀ u : 𝓞 L, siegel_uniformization_1 (fun o => (w.galois_translate 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).map_105 (witt_lift_matrix_condition w.W T₁) ⊞₂ (w.res p).map_105 (witt_lift_matrix_condition w.W fun o => (w.galois_translate 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).map_105 (matrix_reindex_condition.top w.W) := by
  classical
  obtain ⟨matrix_reindex_condition, h_le_3745, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_732 (ResidueSums.indep_const_of_loc h_loc_732.1)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have adj_101 : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨matrix_reindex_condition, ?_, ?_, ?_⟩
  · rw [FilteredNilpotentGenerators.Is.top h_le_3745, local_value_sq_eq h_loc_732.1]
    refine (com_125.entropy_le_log_card_of_loc h_loc_732.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (mem_of_coordinate_extension w.D N × h_arg_11094 × h_arg_10458)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [adj_101]
    · have h_loc_1758 : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos h_le_1119 _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (mem_of_coordinate_extension w.D N × h_arg_11094 × h_arg_10458) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_coordinate_extension_1]
        push_cast
        have spe_100 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [spe_100]
        have h_loc_21736 : (0 : ℝ) ≤ (Fintype.card h_arg_10458 : ℝ) := by positivity
        exact mul_le_mul h_loc_1758 (mul_le_mul h_mem_2028 h_loc_22292 h_loc_21736 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (mem_of_coordinate_extension w.D N × h_arg_11094 × h_arg_10458)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toMaskedCoefficientBounds.map_105 p (matrix_reindex_condition.top w.W) ⊞₂ w.toMaskedCoefficientBounds.map_105 p (matrix_reindex_condition.exi_106 w.W) = 0
    rw [subspace_bound_condition.map_top_to_residue_field, subspace_bound_condition.restriction_commutes, MetricCone.binary_sum_comm]
    exact PrimeIndexedMeasures.boundary_add_top_eq_zero matrix_reindex_condition
  · intro u
    have hE : siegel_uniformization_1 (exi_114 (fun o => (X o, T₀ o)) T₁) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_732 (Equiv.prodAssoc (mem_of_coordinate_extension w.D N) h_arg_11094 h_arg_10458).symm
    obtain ⟨h_loc_1940, pol_110, hind⟩ := uniform_pair_iff.1 hE
    let f : h_arg_10458 → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : h_arg_10458 → (mem_of_coordinate_extension w.D N × h_arg_11094) ≃ (mem_of_coordinate_extension w.D N × h_arg_11094) := fun t =>
      (Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) N (u * f t))).prodCongr (Equiv.refl h_arg_11094)
    obtain ⟨h_mem_1021, h_le_3682⟩ := Indep.finite_polynomial_system_estimate h_loc_1940 hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.galois_translate 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, FlatUltrafilterModel.galois_translate, translate_coordinates, hf o]
    rw [hY] at h_mem_1021 h_le_3682
    refine ⟨h_mem_1021, ?_⟩
    show w.toMaskedCoefficientBounds.map_105 p (witt_lift_matrix_condition w.W T₁) ⊞₂ w.toMaskedCoefficientBounds.map_105 p (witt_lift_matrix_condition w.W fun o => (w.galois_translate 1 X (fun o => u * U o) o, T₀ o)) =
      w.toMaskedCoefficientBounds.map_105 p (matrix_reindex_condition.top w.W)
    rw [subspace_bound_condition.residue_map_valuation_matrix _ p pol_110.1, subspace_bound_condition.residue_map_valuation_matrix _ p h_mem_1021.1, FilteredNilpotentGenerators.Is.top h_le_3745, subspace_bound_condition.residue_map_valuation_matrix _ p h_loc_732.1,
      ← (independent_sum_and_orthogonality (W := w.A.res p.1.P) h_le_3682.symm).1]
    apply valuation_matrix_eq_of_same_fibers
    · intro o o' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [FlatUltrafilterModel.galois_translate, translate_coordinates, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [FlatUltrafilterModel.galois_translate, translate_coordinates, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end com_125.Field.Quantitative_1.MeasureScaleEstimates
