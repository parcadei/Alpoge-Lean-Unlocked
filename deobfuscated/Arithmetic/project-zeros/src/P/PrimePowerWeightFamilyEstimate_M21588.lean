module

public import P.ConfigurationMapNormalization_M98452
public import P.BilinearFormLowerBound_M98193
public import P.HomogeneousFormBound_M62594

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticResiduePositivity
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_weight_family_estimate (w : FlatUltrafilterModel L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, nonnegative_function_family_bound n (A i)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : characteristic_locus → Θ} (h_le_784 : siegel_uniformization_1 (exi_114 (fun o i => E i o) Q)) :
    matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) (exi_114 (fun o i => E i o) Q)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E) = ∑ i, com_125.Cone.paired_integrals_eq_diagonal P n (A i) := by
  classical
  have h_loc_6740 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E =
      (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P hP) n A fun o α => E α o) := by
    unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt com_125.Cone.homogeneous_mem_span_of_degree_gt
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos hP]
    exact (Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_finset_sum_character_1 _ _ _ _).symm
  have hF : (w.exists_derivation_over_algebraic_extension.core P).exi_102 (witt_lift_matrix_condition (w.exists_derivation_over_algebraic_extension.core P).W' (exi_114 (fun o i => E i o) Q)) =
      witt_lift_matrix_condition (w.A.res P) (exi_114 (fun o i => E i o) Q) := (w.exists_derivation_over_algebraic_extension.core P).map_valuation_matrix_of_loc h_le_784.1
  rw [h_loc_6740, ← hF]
  refine (((w.exists_derivation_over_algebraic_extension.core P).preserves_pairing_and_invariant _ _).1).trans ?_
  have h_loc_22855 : siegel_uniformization_1 fun o i => E i o := siegel_uniformization_fst_of_prod_1 h_le_784
  have h_loc_10509 : ∀ α, siegel_uniformization_1 fun ω => E α ω := fun α => ((joint_iff_marginals_and_independence (E := E)).1 h_loc_22855).1 α
  have h_loc_18213 : ∀ α, observable_relation (fun ω => E α ω) (exi_114 (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (observable_relation_prime_power_zero_one _ _ ω ω' h) α
  have h_loc_18941 : ∀ α, matrix_family_bilinear_form (witt_lift_matrix_condition (w.exists_derivation_over_algebraic_extension.core P).W' (exi_114 (fun o i => E i o) Q))
      (com_125.sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P hP) n (A α) fun ω => E α ω) = com_125.Cone.paired_integrals_eq_diagonal P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := com_125.Cone.trace_observable_equivalence h_le_784 (h_loc_10509 α) (h_loc_18213 α)
    rw [valuation_matrix_eq_of_same_fibers h₂ h₁]
    exact com_125.Cone.filtration_pairing_eq_diagonal (w.exists_derivation_over_algebraic_extension.sys P hP) (hA α) (h_loc_10509 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, bou_100 (exi_114 (fun o i => E i o) Q)
      (com_125.sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((com_125.Cone.equivariant_sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P hP) (hA α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)).mono (h_loc_18213 α)
  have h := (com_125.Cone.bilinear_form_list_fold h_le_784 (fun α => com_125.sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show matrix_family_bilinear_form _ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => com_125.sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P hP) n (A α) fun ω => E α ω) = _
  rw [prime_power_fiber_scaling_finset_sum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_loc_18941 α

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticResiduePositivity
