module
public import P.UltrascaleValuationFamily_M97227
public import P.ResidueMapValuationMatrix_M34458
public import P.FilteredPairCompatible_M28274
public import P.PreservedUnderNonnegShift_M98724
public import P.ExistsBoundedIntegralRealization_M33384
public import P.DisjointAverageNormDistBounds_M28661
public import P.AdjointRelationOfTraceSqEq_M88747

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_matrix_sum_bound {K : Type} [Field K] {W : NormalizedMeasureAction K} {Ξ h_arg_3910 : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) :
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  apply Mri_100.compatible_ring_filtrations.weighted_condition_of_is_compl h_loc_23822
  have h₁ := sum_bilinear_form_le Ξ s u
  have h₂ := sum_bilinear_form_le h_arg_3910 s u
  have h₀ : ∑ i ∈ s, (matrix_family_bilinear_form Ξ (u i) + matrix_family_bilinear_form h_arg_3910 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrix_family_pairing_comm Ξ, matrix_family_pairing_comm h_arg_3910]; exact Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_23822 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) Ξ, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) h_arg_3910]
  linarith

theorem filtered_generator_condition_of_observable {B : FilteredNilpotentGenerators} {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : B.filtered_generator_condition Z)
    (hf : observable_relation Z' Z) : B.filtered_generator_condition Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem residue_filtration_matrix_condition {w : FlatUltrafilterModel L} (p : PadicComplexValuation L) {B : FilteredNilpotentGenerators} {Γ Δ : Type} {Y : characteristic_locus → Δ} (scale_eq : B.Is Y)
    {Z : characteristic_locus → Γ} (int_109 : B.filtered_generator_condition Z) :
    Mri_100.weighted_witt_matrix_condition (B.top (w.A.res p.1.P)) (B.exi_106 (w.A.res p.1.P)) (witt_lift_matrix_condition (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top w.W) (B.exi_106 w.W) := filtered_pair_compatible w.toMaskedCoefficientBounds B
  have hy : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (witt_lift_matrix_condition w.W Z) :=
    (weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B (mem_polar_cone_of_local int_109.1) (bou_100.exists_common_exceptional_integer (bounded_parameter_set_of_loc int_109.1) int_109)).1
  have htop : B.top w.W = witt_lift_matrix_condition w.W Y := by
    have hB' : Setoid.ker Y = B.exists_complex_lattice_realization := scale_eq
    unfold witt_lift_matrix_condition FilteredNilpotentGenerators.top
    rw [hB']
  have hu : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.top w.W) := by
    rw [htop]
    exact valuation_condition_of_local_1 scale_eq.exists_column_choice_for_det_product
  have hu' : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.exi_106 w.W) := filtered_generators_condition B
  have hr : Mri_100.compatible_ring_filtrations (w.map_105 p (B.top w.W)) (w.map_105 p (B.exi_106 w.W)) := by
    simpa only [one_smul] using compatible_pair_smul_generators w.toMaskedCoefficientBounds p B 1
  have hk := (weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p hu hu' h_loc_8599 h_loc_8599 hy hr).1
  rwa [map_top_to_residue_field w.toMaskedCoefficientBounds p B, restriction_commutes w.toMaskedCoefficientBounds p B, residue_map_valuation_matrix w.toMaskedCoefficientBounds p int_109.1] at hk

theorem ultrascale_ball_family_estimate {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {k : residue_coordinate_space} {is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators}
    (hk : ∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) (h_loc_1877 : ∀ α, prime_power_lift_condition_reindex k (W α) = W α)
    (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (h_mem_1894 : analytic_continuity_principle_1.Is (fun o α => W α o))
    (h_arg_913 : analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o))
    (h_arg_9179 : is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (W α)) t) ∧
      Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) (analytic_continuity_principle_1.top (w.A.res p.1.P)) := by
  have h_loc_11380 : is_degree_bound.filtered_generator_condition (fun o α => W α o) :=
    filtered_generator_condition_of_observable h_arg_9179 fun o o' h => congrArg Prod.snd h
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) := FilteredNilpotentGenerators.adj_100 is_degree_bound
  refine ⟨?_, ?_⟩
  · unfold exists_iterate_close_to_constant
    refine weighted_matrix_sum_bound h_loc_8599 _ fun α _ => h_loc_8599.weighted_matrix_condition_smul_2 ?_ _
    refine residue_filtration_matrix_condition p hBX (filtered_generator_condition_of_observable h_loc_11380 fun o o' h => ?_)
    show p.1.ι (w.conjugate_integer_family 1 (W α) o) = p.1.ι (w.conjugate_integer_family 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [FlatUltrafilterModel.conjugate_integer_family, h2]
  · have htop : analytic_continuity_principle_1.top (w.A.res p.1.P) = witt_lift_matrix_condition (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = analytic_continuity_principle_1.exists_complex_lattice_realization := h_mem_1894
      unfold witt_lift_matrix_condition FilteredNilpotentGenerators.top
      rw [hB']
    rw [htop]
    exact residue_filtration_matrix_condition p hBX h_loc_11380

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalMeasures
