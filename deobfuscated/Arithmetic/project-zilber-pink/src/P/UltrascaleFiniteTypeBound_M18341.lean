module
public import P.ReindexCoordinateFamily_M63944
public import P.ExtendCoordinateFamily_M91243
public import P.DifferentialCoverTransform_M59972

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

theorem ultrascale_finite_type_bound {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.finite_scale_condition (Alg_100 (pos α))) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω)
    (h_le_2645 : siegel_uniformization_1 (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) fun α => X (pos α)))
             (w.map_105 p (Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W))) =
      matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) (reindex_coordinate_family w X pos W)))
        (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) := by
  classical
  obtain ⟨h_loc_4551, h_loc_11380, h_loc_10636⟩ := uniform_pair_iff.mp h_le_2645
  have h_loc_20584 : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.mp h_loc_4551).1
  let h_loc_8436 : (κ → mem_of_coordinate_extension w.D ω) → ∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ) := fun u γ =>
    if h : ∃ α, pos α = γ then basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 γ) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (u h.choose)) else 0
  obtain ⟨g, hg, h_mem_530⟩ := exists_reindex_of_indep h_loc_4551 h_loc_10636 fun u => Equiv.addRight (h_loc_8436 u)
  have h_loc_9987 : ∀ γ, prime_power_lift_condition_reindex g (X γ) = extend_coordinate_family w X pos W γ := by
    intro γ
    funext o
    have h1 : prime_power_lift_condition_reindex g (X γ) o = X γ o + h_loc_8436 (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold extend_coordinate_family
    simp only [h_loc_8436]
    split_ifs with h
    · rfl
    · exact add_zero _
  have h_le_8422 : ∀ α, prime_power_lift_condition_reindex g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun h_mem_530 o) α
  have h_loc_3117 : ∀ α, prime_power_lift_condition_reindex g (reindex_coordinate_family w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = translate_coordinates (w.is_transcendence_basis_sum_elim 1) (X (pos α) o) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (W α o)) := by
      have h := congrFun (h_loc_9987 (pos α)) o
      rw [show extend_coordinate_family w X pos W (pos α) = w.galois_translate 1 (X (pos α)) (w.conjugate_integer_family 1 (W α)) by
        unfold extend_coordinate_family; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (h_le_8422 α) o
    show translate_coordinates (w.is_transcendence_basis_sum_elim 1) (X (pos α) (g.1.symm o)) (-exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [translate_coordinates]
    rw [add_assoc, ← basis_coordinates_mod_add, add_neg_cancel, basis_coordinates_mod_zero, add_zero]
  have hUf : ∀ α, siegel_uniformization_1 (reindex_coordinate_family w X pos W α) := by
    intro α
    have h : prime_power_lift_condition_reindex g⁻¹ (X (pos α)) = reindex_coordinate_family w X pos W α := by
      rw [← h_loc_3117 α]
      funext o
      simp [prime_power_lift_condition_reindex, Equiv.Perm.inv_def]
    rw [← h]
    exact (h_loc_20584 (pos α)).prime_power_lift_condition_reindex g⁻¹
  have hu : g • K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) (reindex_coordinate_family w X pos W) =
      K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) fun α => X (pos α) := by
    simp only [FlatUltrafilterModel.UltrascaleGrowthEstimates.small_range_observable, smul_finset_sum_character_1]
    congr 1
    funext α
    rw [FlatUltrafilterModel.EquivariantApproximation.eqv _ g _ (hUf α), h_loc_3117 α]
  have wed_100 : g • Λ.field_range_le_of_ratios_generate X = Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W) := by
    simp only [FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate, smul_finset_sum_character_1]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (h_loc_20584 γ), h_loc_9987 γ]
  rw [← hu, ← wed_100, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, MaskedCoefficientBounds.residue_map_permute, MaskedCoefficientBounds.residue_map_permute, NormalizedMeasureAction.pairing_permutation_invariant]

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes
