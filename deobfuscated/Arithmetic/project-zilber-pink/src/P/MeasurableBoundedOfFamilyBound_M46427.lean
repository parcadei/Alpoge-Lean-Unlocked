module
public import P.EquivariantFamilyBound_M66939
import P.ExistsComplexParameterSequence_M13641

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

namespace arithmetic_chart_valuation_condition

theorem nonnegative_family_bound_min (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem measurable_bounded_of_family_bound (ha : nonnegative_function_family_bound n a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have h_loc_18809 : MeasurableSet (ima_100 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (inseparable_residue_comparison (p := p)).1.1
  refine ⟨(hm i).indicator h_loc_18809, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem cell_multiplier_norm_le (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) (hE : siegel_uniformization_1 E) :
    isi_100 (PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S n a) E) ≤ isi_100 (sum_filtration_increments S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : characteristic_locus → ZMod (p ^ 0)), sum_filtration_increments S 0 c L = 0 := by
      intro c L
      simp [sum_filtration_increments, prime_power_fiber_scaling_finset_sum]
    unfold PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, valuation_matrix_const, MetricCone.smul_zero_1, MetricCone.zero_box_add_1, WeightFiltrationSplitting.filtration_map_eq_self (fun g _ => pri_109 g), MetricCone.prime_local_map_zero]
      exact MetricCone.matrix_norm_nonneg _
    · rw [MetricCone.prime_local_map_zero]
      exact MetricCone.matrix_norm_nonneg _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨adjoin_complex_parameters, h_le_401, h_mem_2178⟩ := exists_complex_parameter_sequence hE
    have height_linear_forms_le := FiniteAverages.compare_local_measure_profiles D t (fun i => measurable_bounded_of_family_bound ha i) (by have := S.meromorphic_data; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (equivariant_sum_filtration_increments S ha).eqv (fun L hL => local_mean_square_bound S ha hL) h_mem_2178
    rw [h_le_401] at height_linear_forms_le
    have hcap : ((fun _ _ => t) ⊓ fun i => com_125.mat_100 p (a i)) = fun i => com_125.mat_100 p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ ima_100 p
      · simp [com_125.mat_100, Set.indicator_of_mem hμ, min_comm]
      · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
    have h_loc_19040 := (local_mean_square_bound S (nonnegative_family_bound_min ha t) hE).exists_computable_theta_level.2.1
    have hsq : isi_100 (PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S (m + 1) a) E) ^ 2 ≤
        isi_100 (sum_filtration_increments S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [h_loc_19040]
      have hd := matrix_weight_nonneg (invariant_form_matrix W (m + 1) E) (PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S (m + 1) a) E)
        (residue_profile_mem D (m + 1) ((fun _ _ => t) ⊓ fun i => com_125.mat_100 p (a i)) E)
      rw [hcap] at height_linear_forms_le hd
      nlinarith [sq_nonneg (weighted_pairing (invariant_form_matrix W (m + 1) E) (PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S (m + 1) a) E)
        (residue_profile_mem D (m + 1) (fun i => com_125.mat_100 p fun μ => min (a i μ) t) E))]
    nlinarith [MetricCone.matrix_norm_nonneg (PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S (m + 1) a) E),
      MetricCone.matrix_norm_nonneg (sum_filtration_increments S (m + 1) (fun i μ => min (a i μ) t) E)]

end arithmetic_chart_valuation_condition

theorem cell_multiplier_filtration (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) (hE : siegel_uniformization_1 E) :
    PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S n a) E = sum_filtration_increments S n (fun i μ => min (a i μ) t) E := by
  have hC := arithmetic_chart_valuation_condition.cell_multiplier_norm_le S ha t hE
  have hb : nonnegative_function_family_bound n fun i μ => min (a i μ) t := arithmetic_chart_valuation_condition.nonnegative_family_bound_min ha t
  obtain ⟨E', h_loc_19829, hind⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod (p ^ n)) hE.1
  have h_loc_17983 : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨hE, h_loc_19829, hind.symm⟩
  set q := sum_filtration_increments S n fun i μ => min (a i μ) t with hq
  set S' : characteristic_locus → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := sum_filtration_increments S n a E' ⊞₂ t • witt_lift_matrix_condition W S' with hu
  have hm : PrimeLocalAnalysis.bounded_multiplier_of_cell_bounds W t (sum_filtration_increments S n a) E = filtration_level_condition_bounded_filtration_map E u := equivariant_transport_eq (W := W) (equivariant_sum_filtration_increments S ha).eqv t h_loc_17983
  rw [hm] at hC ⊢
  have h_loc_10654 : EquivariantFiltrationAssignment q := equivariant_sum_filtration_increments S hb
  have hbt : ∀ μ ∈ ima_100 p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have h_loc_17049 : Le q fun E => t • witt_lift_matrix_condition W E := filtration_increments_le S hb hbt
  have h_loc_20002 : Loc S' := by
    obtain ⟨I, hI⟩ := h_loc_17983.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have bracket_cartan_lowering : observable_relation S' (exi_114 E E') := FiniteMeasureModels.observable_relation_comp_1 (exi_114 E E') fun z => z.1 + z.2
  have h_loc_24260 : bou_100 (exi_114 E E') (sum_filtration_increments S n a E') := ((equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line h_loc_19829).mono (FiniteMeasureModels.coordinate_pair_relation E E')
  have h_loc_15865 : bou_100 (exi_114 E E') (t • witt_lift_matrix_condition W S') := WeightFiltrationSplitting.bounded_and_zero_smul ((bounded_parameter_set_of_loc (W := W) h_loc_20002).mono bracket_cartan_lowering) t
  have h_loc_23245 : bou_100 (exi_114 E E') u := WeightFiltrationSplitting.exists_uniform_witt_bound_1 h_loc_24260 h_loc_15865
  have L1 : finite_group_approximation_condition 0 q (exi_114 E E') (fun z => z.1 + z.2) (t • witt_lift_matrix_condition W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (FiniteMeasureModels.random_variable_relation_refl B) bracket_cartan_lowering
    exact (dist_eq_zero.2 (filtration_shift_eq S (fun z => z) hb hbt hB hiS)).le
  have h_loc_2614 : finite_group_approximation_condition 0 q (exi_114 E E') (fun z => z.1 + z.2) u := by
    have h := finite_group_approximation_condition.box h_loc_10654 h_loc_15865 h_loc_24260 L1
    rwa [MetricCone.binary_sum_comm (t • witt_lift_matrix_condition W S')] at h
  have L2 : finite_group_approximation_condition 0 q (exi_114 E E') (fun z => -z.2) (sum_filtration_increments S n a E') := by
    intro B hB hi
    have h_loc_20109 : siegel_uniformization_1 (exi_114 B E') := uniform_pair_iff.2 ⟨hB, h_loc_19829, hi.mono (FiniteMeasureModels.random_variable_relation_refl B) (FiniteMeasureModels.coordinate_pair_relation E E')⟩
    have h_le_952 : siegel_uniformization_1 (exi_114 B fun ω => -E' ω) := siegel_uniformization_1.siegel_uniformization_of_ker_eq h_loc_20109 (by
      intro ω ω'
      simp [exi_114, Prod.mk.injEq, neg_inj])
    have h1 := sum_filtration_increments_mono S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) h_le_952
    rw [sum_filtration_increments_neg S ha h_loc_19829] at h1
    exact (dist_eq_zero.2 h1).le
  have analytic_exponent_condition : finite_group_approximation_condition 0 q (exi_114 E E') (fun z => -z.2) u := finite_group_approximation_condition.box h_loc_10654 h_loc_24260 h_loc_15865 L2
  have hshift : finite_group_approximation_condition 0 q (exi_114 E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.finite_polynomial_system_estimate hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : characteristic_locus → ZMod (p ^ n) := fun ω => B ω + -E' ω with h_arg_5459
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (h_loc_2614 B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (analytic_exponent_condition B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [h_arg_5459]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : isi_100 (q E) ^ 2 - 0 * isi_100 (q E) ≤ matrix_family_bilinear_form (q E) u :=
    equivariant_filtration_local_estimate (f := Prod.fst) h_loc_10654 h_loc_17049 h_loc_17983.1 hE h_loc_23245 hshift
  have h_loc_23767 : q E ∈ {y : W.M.F | bou_100 E y} := h_loc_10654.eqv.exists_base_coordinates_of_galois_stable_line hE
  have hB : matrix_family_bilinear_form u (q E) ≤ matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map E u) (q E) :=
    (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters E).1 (box_cone_and_is_closed_of_bounded_parameters E).2 u).2.2.1 (q E) h_loc_23767
  have hd := MetricCone.dist_sq_eq_symm_integral (filtration_level_condition_bounded_filtration_map E u) (q E)
  rw [MetricCone.matrix_family_pairing_comm (q E) u] at hA
  have hsq : dist (filtration_level_condition_bounded_filtration_map E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [MetricCone.matrix_norm_nonneg (filtration_level_condition_bounded_filtration_map E u), MetricCone.matrix_norm_nonneg (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := filtration_level_condition_bounded_filtration_map E u) (y := q E)])

end com_125.Cone
