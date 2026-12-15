import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

theorem prime_congruence_condition_holds_3 : filtration_interpolation_translation := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hle_121 : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) := hE.comp (residue_map_of_le hj)
  have hi' : Indep (dist_le_of_rare_residue_error p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (dist_le_of_rare_residue_error p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hle_121.periodic_relation_of_coefficients hi'
  have hG := L.good j
  have equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l j) := residue_profile_equivariant fun _ => (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
  obtain ⟨adj_100, preserved_under_nonneg_shift, on, -⟩ := power_series_map_of_derivations ⟨hG.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ hle_121, (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hle_121).on hB.ge⟩
    ⟨equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ hle_121, (equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hle_121).on hB.ge⟩ ((hG.exists_coordinate_completion h hle_121).1.trans hB.top.symm)
  have keep := interpolate_filtration_add_smul p hc' adj_100 (fun v => (pair_vanishing_of_compatible adj_100 ⟨hG.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ hle_121, (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hle_121).on hB.ge⟩
    ⟨preserved_under_nonneg_shift, on⟩ ((hy v).exists_common_exceptional_integer hZ')).1) α s
  simp only [ReductionCompatible.up, binary_sum_comm (α • _), binary_sum_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end w_arith.E.PrimePowerResidues
