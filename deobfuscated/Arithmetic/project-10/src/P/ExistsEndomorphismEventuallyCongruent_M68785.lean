module

public import P.FilterFamilyPointModification_M83911
public import P.ExistsBoundedLocalIdealExpansion_M70192
public import P.SiegelValueLeOfPolynomialMap_M17972

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open MetricCone weighted_atlas_transform int_102 Fin_101

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) {x y z : ∀ i, Mri_100 (L i)} (hx : Mri_100.ultrafilter_family_condition 𝒰 x)
include hx

theorem projective_generator_bound_comparison (hy : Mri_100.ultrafilter_family_condition 𝒰 y) (h : ∀ i, Mri_100.compatible_ring_filtrations (x i) (y i)) : Mri_100.compatible_ring_filtrations (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators y) := by
  rw [Mri_100.compatible_ring_filtrations, ← (U.ultralimit_pair_add hx hy).2, funext h]
  exact (U.filtration_map_preserves_constants 0).2

theorem projective_limit_compatibility (hy : Mri_100.ultrafilter_family_condition 𝒰 y) (hz : Mri_100.ultrafilter_family_condition 𝒰 z) (o : ∀ i, Mri_100.compatible_ring_filtrations (x i) (y i))
    (h : ∀ i, Mri_100.weighted_witt_matrix_condition (x i) (y i) (z i)) : Mri_100.weighted_witt_matrix_condition (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators y) (U.uniform_bound_of_projective_generators z) := by
  have lim := (U.tendsto_bilinear_form_1 hz hx).add (U.tendsto_bilinear_form_1 hz hy)
  simp only [fun i => ((o i).filtration_split_iff (z i)).1 (h i)] at lim
  exact ((projective_generator_bound_comparison U hx hy o).filtration_split_iff _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem projective_limit_atom_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), IntegralZeroSetBounds (x i).exists_computable_theta_level g m)
    (a : ℝ) : (U.uniform_bound_of_projective_generators x).exists_computable_theta_level {a} ≤ m := by
  have up : (U.uniform_bound_of_projective_generators x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.ultrafilter_step hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.uniform_bound_of_projective_generators x).step (a - g / 2 + g) := by
    rw [U.ultrafilter_step hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_val_of_error_tendsto_zero fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_val_of_error_tendsto_zero fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← measure_ico_eq_sub (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, measure_ico_eq_sub _ (by linarith)]
  linarith [Mri_100.val_mono up, Mri_100.val_mono low]
end Ultra

variable {K : Type} [Field K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → BoundedLieFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, ScaleStepHypotheses p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem ultrafilter_condition_at_point (s : OnePoint K) : Mri_100.ultrafilter_family_condition 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((Mri_100.tendsto_dist_approx_zero (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, mab_100⟩ := (S i).tail s A
  have := Mri_100.dist_truncation_le_twice_1 (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem exists_endomorphism_eventually_congruent (eventually_transfer_to_alg_closed_fields : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), IntegralZeroSetBounds (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.paired_integrals_eq_diagonal = 1) : ∃ (M' : Fin_101.{0} K) (φ : M.toint_102.Hom M'.toint_102)
      (hφ : ∀ A : M.Sub Unit, eta_100 (M := M') (φ.app Unit A) = eta_100 A) (L' : OnePoint K → BoundedLieFiltration M'),
      CompatibleProjectiveFiltrations p L' ∧ one_point_filtration_condition p L' ∧ (∀ s, dist (L' s) (map_mem_cone_of_maps_generators φ hφ (L s)) ≤ ρ) ∧
      ∀ y, filtration_family_condition L y → filtration_family_condition L' (map_mem_cone_of_maps_generators φ hφ y) := by
  have hC : ∀ i, (S i).N.paired_integrals_eq_diagonal ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := exists_complete_valued_lattice_ultraproduct_1 𝒰 (fun i => (S i).N) 1 hC
  have small_range_measure_transfer := ultrafilter_condition_at_point (𝒰 := 𝒰) S hr
  have hφ := U.measure_preserving_of_eventually (.of_forall fun i => exists_bounded_ratio_on_subspace (S i).φ (S i).preserves_multiplier) Unit
  have h_loc_3851 : ∀ y, Mri_100.ultrafilter_family_condition 𝒰 fun i => map_mem_cone_of_maps_generators (S i).φ (S i).preserves_multiplier y := fun y =>
    .ultrafilter_condition_of_eventually_eq (.of_forall fun i => Mri_100.filtration_map_level _ _ _ y)
  have diag : ∀ y, map_mem_cone_of_maps_generators _ hφ y = U.uniform_bound_of_projective_generators fun i => map_mem_cone_of_maps_generators (S i).φ (S i).preserves_multiplier y := fun y =>
    (U.submodule_ultraproduct_quotient Unit).filtration_ultraproduct_transfer _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.uniform_bound_of_projective_generators fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => weighted_matrix_condition_transfer p fun s s' h k => ?_⟩
  · exact projective_generator_bound_comparison _ (small_range_measure_transfer _) (small_range_measure_transfer _) fun i => (S i).measure_structure_of_indicator.adj_100 s s' h
  · rw [finite_modification_preserves_generators p _ _ U hC (fun v i => (S i).T v) fun v _ => small_range_measure_transfer v]
    simp only [fun i => (S i).measure_structure_of_indicator.place_outside s]
  · have : IsProbabilityMeasure (L (exists_intermediate_field_with_indep_generators p s)).exists_computable_theta_level := isProbabilityMeasure_iff_real.2 ((Mri_100.measure_real_univ _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := eventually_transfer_to_alg_closed_fields n
    exact projective_limit_atom_le _ (small_range_measure_transfer _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.integral_zero_set_bounds_convolution _) a
  · rw [diag]
    exact le_of_tendsto' ((U.submodule_ultraproduct_quotient Unit).tendsto_dist_lift (small_range_measure_transfer s) (h_loc_3851 _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact projective_limit_compatibility _ (small_range_measure_transfer _) (small_range_measure_transfer _) (h_loc_3851 y) (fun i => (S i).measure_structure_of_indicator.adj_100 s s' h) fun i => (S i).the_104 s s' y h k
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
