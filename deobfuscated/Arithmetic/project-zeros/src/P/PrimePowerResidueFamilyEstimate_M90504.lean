module

public import P.ConfigurationMapNormalization_M98452
public import P.BilinearFormLowerBound_M98193

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticIntegration_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_residue_family_estimate (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, nonnegative_function_family_bound n (A i)) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o i => E i o) {Γ : Type}
    {Z : characteristic_locus → Γ} (h_subset_72 : Indep (fun o i => E i o) Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) Z) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E) = 0 := by
  have h_loc_6740 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E =
      (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P hP) n A fun o i => E i o) := by
    unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt com_125.Cone.homogeneous_mem_span_of_degree_gt
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos hP]
    exact (Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_finset_sum_character_1 _ _ _ _).symm
  rw [h_loc_6740]
  show matrix_family_bilinear_form (witt_lift_matrix_condition (w.exists_derivation_over_algebraic_extension.A.res P) Z) _ = 0
  rw [← (w.exists_derivation_over_algebraic_extension.core P).map_valuation_matrix_of_loc h_subset_72.2.1, ((w.exists_derivation_over_algebraic_extension.core P).preserves_pairing_and_invariant _ _).1, matrix_family_pairing_comm]
  have h_loc_22590 := com_125.Cone.equivariant_of_nonnegative_bounds (w.exists_derivation_over_algebraic_extension.sys P hP) hA
  exact bilinear_form_eq_zero_of_indep h_subset_72 (h_loc_22590.preserved_under_nonneg_shift _ hE) (com_125.Cone.bounded_parameter_of_uniform (w.exists_derivation_over_algebraic_extension.sys P hP) hA hE) (bounded_parameter_set_of_loc h_subset_72.2.1)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticIntegration_3
