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

theorem projective_generator_bound_comparison (hy : Mri_100.ultrafilter_family_condition 𝒰 y) (h : ∀ i, Mri_100.compatible_ring_filtrations (x i) (y i)) : Mri_100.compatible_ring_filtrations (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators y) :=
  (U.ultralimit_pair_add hx hy).2.symm.trans ((U.filter_value_congr (.of_forall h)).trans (U.filtration_map_preserves_constants 0).2)

theorem projective_limit_compatibility (hy : Mri_100.ultrafilter_family_condition 𝒰 y) (hz : Mri_100.ultrafilter_family_condition 𝒰 z) (o : ∀ i, Mri_100.compatible_ring_filtrations (x i) (y i))
    (h : ∀ i, Mri_100.weighted_witt_matrix_condition (x i) (y i) (z i)) : Mri_100.weighted_witt_matrix_condition (U.uniform_bound_of_projective_generators x) (U.uniform_bound_of_projective_generators y) (U.uniform_bound_of_projective_generators z) :=
  ((projective_generator_bound_comparison U hx hy o).filtration_split_iff _).2 <| tendsto_nhds_unique ((U.tendsto_bilinear_form_1 hz hx).add (U.tendsto_bilinear_form_1 hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).filtration_split_iff _).1 (h i)).symm)

theorem projective_limit_atom_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), IntegralZeroSetBounds (x i).exists_computable_theta_level g m)
    (a : ℝ) : (U.uniform_bound_of_projective_generators x).exists_computable_theta_level {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.uniform_bound_of_projective_generators x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.ultrafilter_step hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.uniform_bound_of_projective_generators x).step c := (U.ultrafilter_step hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.uniform_bound_of_projective_generators x).exists_computable_theta_level.real (Set.Ico a c) ≤ m.toReal := by
    rw [measure_ico_eq_sub _ (by linarith [hc])]
    refine (sub_le_sub (Con_101.val_mono top) (Con_101.val_mono bot)).trans (le_of_tendsto
      ((U.tendsto_val_of_error_tendsto_zero _).sub (U.tendsto_val_of_error_tendsto_zero fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← measure_ico_eq_sub _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.uniform_bound_of_projective_generators x).exists_computable_theta_level {a} ≤ (U.uniform_bound_of_projective_generators x).exists_computable_theta_level (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → BoundedLieFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, ScaleStepHypotheses p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem ultrafilter_condition_at_point (s : OnePoint K) : Mri_100.ultrafilter_family_condition 𝒰 fun i => (S i).T s := by
  refine Mri_100.ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero fun ε hε => ?_
  obtain ⟨A, hA⟩ := Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .complete_filtration_of_local_constancy (A + ρ) (.of_forall fun i => Mri_100.BoundedFiltration.truncate_normalized_eq ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem exists_endomorphism_eventually_congruent (eventually_transfer_to_alg_closed_fields : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), IntegralZeroSetBounds (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.paired_integrals_eq_diagonal = 1) : ∃ (M' : Fin_101.{0} K) (φ : M.toint_102.Hom M'.toint_102)
      (hφ : ∀ A : M.Sub Unit, eta_100 (M := M') (φ.app Unit A) = eta_100 A) (L' : OnePoint K → BoundedLieFiltration M'),
      CompatibleProjectiveFiltrations p L' ∧ one_point_filtration_condition p L' ∧ (∀ s, dist (L' s) (map_mem_cone_of_maps_generators φ hφ (L s)) ≤ ρ) ∧
      ∀ y, filtration_family_condition L y → filtration_family_condition L' (map_mem_cone_of_maps_generators φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := Fin_101.exists_complete_valued_lattice_ultraproduct_1 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, eta_100 (M := N) ((U.induced_family_hom fun i => (S i).φ).app Unit A) = eta_100 A := fun A => by
    rw [U.family_map_app, U.submodule_transfer_invariant_eq, ultrafilter_limit_congr (g := fun _ => eta_100 A) (.of_forall fun i => (S i).preserves_multiplier A), ultrafilter_limit_const]
  have is_unit_of_matrix_base_change (y : BoundedLieFiltration M) : map_mem_cone_of_maps_generators _ hφ y = U.uniform_bound_of_projective_generators fun i => map_mem_cone_of_maps_generators (S i).φ (S i).preserves_multiplier y :=
    (U.submodule_ultraproduct_quotient Unit).filtration_ultraproduct_transfer _ _ _ _ _ _ (fun _ => rfl) y
  have small_range_measure_transfer (y : BoundedLieFiltration M) : Mri_100.ultrafilter_family_condition 𝒰 fun i => map_mem_cone_of_maps_generators (S i).φ (S i).preserves_multiplier y :=
    .ultrafilter_condition_of_eventually_eq (.of_forall fun i => map_preserves_theta_level _ _ y)
  have adj_100 s s' (ne : s ≠ s') :=
    projective_generator_bound_comparison (U.submodule_ultraproduct_quotient Unit) (ultrafilter_condition_at_point S hr _) (ultrafilter_condition_at_point S hr _) fun i => (S i).measure_structure_of_indicator.adj_100 s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).exists_computable_theta_level := fun s =>
    isProbabilityMeasure_iff_real.2 ((Mri_100.measure_real_univ _).trans hM)
  refine ⟨N, _, hφ, fun s => U.uniform_bound_of_projective_generators fun i => (S i).T s, ⟨adj_100, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (finite_modification_preserves_generators p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => ultrafilter_condition_at_point S hr v).trans
      (congrArg U.uniform_bound_of_projective_generators (funext fun i => (S i).measure_structure_of_indicator.place_outside s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := eventually_transfer_to_alg_closed_fields n
    exact projective_limit_atom_le (U.submodule_ultraproduct_quotient Unit) (ultrafilter_condition_at_point S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.integral_zero_set_bounds_convolution _) a
  · rw [is_unit_of_matrix_base_change]
    exact le_of_tendsto ((U.submodule_ultraproduct_quotient Unit).tendsto_dist_lift (ultrafilter_condition_at_point S hr s) (small_range_measure_transfer _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [is_unit_of_matrix_base_change]
    exact weighted_matrix_condition_transfer p fun s s' ne k => projective_limit_compatibility _ (ultrafilter_condition_at_point S hr _) (ultrafilter_condition_at_point S hr _) (small_range_measure_transfer y)
      (fun i => (S i).measure_structure_of_indicator.adj_100 s s' ne) fun i => (S i).the_104 s s' y ne k
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
