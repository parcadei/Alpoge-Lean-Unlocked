module

public import P.UniformizationDigit_M32292

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SquareCornerBounds
export _root_.Ari_102.PrimeLocalAnalysis.SquareCornerBounds (exists_root_reflection_matrix)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SquareCornerBounds
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (projected_distance_le_dist exists_independent_subset_rank_bound algebraic_independent_of_adjoin_eq_top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

private theorem cone_distance_sq_pairing_bound {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.HomogeneousEliminationData n n' a) (hb : MetricCone.HomogeneousEliminationData n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + isi_100 n ^ 2 + 2 * (matrix_family_bilinear_form n a - matrix_family_bilinear_form n b) := by
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, norm_add_sq_1, matrix_family_pairing_comm (a ⊞₂ n) b, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite h ha hb, matrix_family_pairing_comm b a,
    matrix_family_pairing_comm b n, matrix_family_pairing_comm a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ}

private theorem window_indicator_measurable_bounded (η l : ℝ) (_ : ℕ) : measurable_bounded_on_fundamental_interval p (window_indicator η l) := by
  exact window_indicator_measurable_bounded_1 η l
private theorem measurable_bounded_one_sub_window (η l : ℝ) (_ : ℕ) : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) := by
  exact (measurable_bounded_on_fundamental_interval.const (p := p) 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
private theorem chart_comparison_pairing_eq_zero {j : ℕ} {L : characteristic_locus → ZMod (p ^ j)} (hL : siegel_uniformization_1 L) :
    ConvexCoordinateChart D η l j L ⊞₂ witt_lift_comparison D η l j L = witt_lift_matrix_condition W L ∧ matrix_family_bilinear_form (ConvexCoordinateChart D η l j L) (witt_lift_comparison D η l j L) = 0 := by
  have hei_103 : ∀ μ, window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
  have hs := residue_profile_add_smul (D := D) (measurable_bounded_one_sub_window η l) (window_indicator_measurable_bounded η l) 1 hL
  rw [ConvexCoordinateChart, witt_lift_comparison, ← hs.1, hs.2.2, ← residue_profile_one hL]
  constructor
  · congr 1
    funext i μ
    rcases hei_103 μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases hei_103 μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 (exi_114 E E'))
private def combine_residue_maps (E E' : characteristic_locus → ZMod (p ^ (n + 1))) : characteristic_locus → ZMod (p ^ (n + 1)) :=
  projective_residue_combination E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem combine_residue_maps_comm (E E' : characteristic_locus → ZMod (p ^ (n + 1))) : combine_residue_maps E E' = combine_residue_maps E' E := by
  funext ω
  simp [combine_residue_maps, projective_residue_combination, residue_linear_combination, linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_line_representative, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem uniformization_both_pairs : siegel_uniformization_1 (exi_114 (combine_residue_maps E E') E') ∧ siegel_uniformization_1 (exi_114 (combine_residue_maps E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  refine ⟨trace_bound_of_residue_combination ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [combine_residue_maps_comm]
  exact trace_bound_of_residue_combination ((1 : ZMod p) : OnePoint (ZMod p)) (uniform_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem observable_pair_combine : observable_family_value W _ ![E, E'] = observable_family_value W _ ![combine_residue_maps E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  rw [combine_residue_maps_comm]
  refine Eq.trans ?_ (residue_family_compatible_2.eval_auxiliary_family (W := W)
    (projective_pair_compatible E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (uniformization_pair_of_ne.2 (uniform_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold observable_family_value
  rw [sum_univ_fin_two, sum_univ_fin_two]
  exact binary_sum_comm _ _
private theorem exists_compatible_witt_lifts {𝒦 : Set W.M.F} (h_loc_5357 : InvariantIndicatorCone D ![E, E'] 𝒦) :
    ∃ Y', witt_lift_comparison D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, bou_100 E x → MetricCone.HomogeneousEliminationData (witt_lift_comparison D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, MetricCone.HomogeneousEliminationData (witt_lift_comparison D η l _ E') Y' x) ∧
    MetricCone.HomogeneousEliminationData (witt_lift_comparison D η l _ E') Y' (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) := by
  obtain ⟨T, -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := uniform_pair_iff.1 (uniformization_both_pairs hE).1
  have log_growth_bound_1 : EquivariantFiltrationAssignment (witt_lift_comparison D η l (n + 1)) := residue_profile_equivariant (window_indicator_measurable_bounded η l)
  have quadratic_terms_le_exp_bound : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l (n + 1)) := residue_profile_equivariant (measurable_bounded_one_sub_window η l)
  have ker : ∀ ω ω', exi_114 E E' ω = exi_114 E E' ω' ↔
      exi_114 (combine_residue_maps E E') E' ω = exi_114 (combine_residue_maps E E') E' ω' := fun ω ω' => by
    have := (projective_pair_compatible E E' (1 : ZMod p)).local_bound_matrix_image ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, mem_polar_cone_1 z ∧ B.power_series_evaluation_condition z := fun z hz => ⟨h_loc_5357.preserved_under_nonneg_shift z hz,
    ((h_loc_5357.fix z hz).mono (Z' := exi_114 E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have specialized_y_eq_d : witt_lift_comparison D η l _ E ∈ 𝒦 := h_loc_5357.residue_profile_mem (window_indicator_measurable_bounded η l) 0
  have h_mem_1273 : witt_lift_comparison D η l _ E' ∈ 𝒦 := h_loc_5357.residue_profile_mem (window_indicator_measurable_bounded η l) 1
  have block_matrix_complexity_bound : ConvexCoordinateChart D η l _ E ∈ 𝒦 := h_loc_5357.residue_profile_mem (measurable_bounded_one_sub_window η l) 0
  have h_loc_14396 : ConvexCoordinateChart D η l _ E' ∈ 𝒦 := h_loc_5357.residue_profile_mem (measurable_bounded_one_sub_window η l) 1
  have mF : witt_lift_matrix_condition W E ∈ 𝒦 := (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h₁).1 ▸ h_loc_5357.flat.box _ block_matrix_complexity_bound _ specialized_y_eq_d
  have com_124 := h_loc_5357.flat.box _ mF _ h_loc_14396
  have sum : witt_lift_comparison D η l _ E' ⊞₂ (witt_lift_matrix_condition W E ⊞₂ ConvexCoordinateChart D η l _ E') = B.top W := by
    rw [binary_sum_comm, h_loc_5357.flat.indep_pair_reassoc mF h_loc_14396 h_mem_1273, (chart_comparison_pairing_eq_zero h₂).1, hB.top, (independent_sum_and_orthogonality h₁₂).1]
  obtain ⟨adj_100, -, -, the_104⟩ := power_series_map_of_derivations (on _ h_mem_1273) (on _ com_124) sum
  simp only [adj_100.filtration_split_iff] at the_104
  have complexity_functional_splitting : B.power_series_evaluation_condition (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) :=
    ((quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, adj_100, fun x hx => (the_104 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (the_104 x (on x hx).2).2 ?_, (the_104 _ complexity_functional_splitting).2 ?_⟩
  · have := pairing_box_add_of_opposite x (witt_lift_matrix_condition W E) (ConvexCoordinateChart D η l _ E')
    rw [matrix_family_pairing_comm x (ConvexCoordinateChart ..), bilinear_form_eq_zero_of_indep h₁₂.symm (quadratic_terms_le_exp_bound.preserved_under_nonneg_shift _ h₂) (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₂) hx] at this
    rw [hB.top, (bilinear_pair_of_indep h₁₂ hx).1, matrix_family_pairing_comm x (witt_lift_comparison ..),
      bilinear_form_eq_zero_of_indep h₁₂.symm (log_growth_bound_1.preserved_under_nonneg_shift _ h₂) (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₂) hx]
    linarith
  · rw [← sum, h_loc_5357.flat.add _ h_mem_1273 _ com_124 _ hx]
  · obtain ⟨h_arg_13369, h'⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (uniformization_both_pairs hE).1)
    have ske_100 : ∀ {Z : characteristic_locus → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (combine_residue_maps E E') Z → bou_100 Z y →
        matrix_family_bilinear_form (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) y = 0 := fun h => bilinear_form_eq_zero_of_indep h (quadratic_terms_le_exp_bound.preserved_under_nonneg_shift _ h₃) (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃)
    have energy_gap_le_perturbed_norm_sq : ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ ConvexCoordinateChart D η l _ E' = ConvexCoordinateChart D η l _ E ⊞₂ ConvexCoordinateChart D η l _ E' :=
      residue_profile_additive _ hE (measurable_bounded_one_sub_window η l)
    have cS : ConvexCoordinateChart D η l _ (combine_residue_maps E E') ∈ h_arg_13369 := h'.residue_profile_mem (measurable_bounded_one_sub_window η l) 0
    have self_adjoint_lie_projection_sum : witt_lift_comparison D η l _ (combine_residue_maps E E') ∈ h_arg_13369 := h'.residue_profile_mem (window_indicator_measurable_bounded η l) 0
    have top : B.top W = witt_lift_matrix_condition W (exi_114 (combine_residue_maps E E') E') :=
      hB.top.trans (valuation_matrix_eq_of_same_fibers (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : matrix_family_bilinear_form (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (B.top W) = isi_100 (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) ^ 2 := by
      rw [top, (bilinear_pair_of_indep h₃₂ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃)).1, ← (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ self_adjoint_lie_projection_sum _ cS, pairing_self_eq_norm_sq, (chart_comparison_pairing_eq_zero h₃).2, add_zero]
    have e₂ := pairing_box_add_of_opposite (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (witt_lift_comparison D η l _ E)
      (ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ ConvexCoordinateChart D η l _ E')
    have e₃ := pairing_box_add_of_opposite (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (ConvexCoordinateChart D η l _ E')
    rw [pairing_self_eq_norm_sq, ske_100 h₃₂ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₂)] at e₃
    rw [ske_100 (uniform_pair_iff.1 (uniformization_both_pairs hE).2).2.2 (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₁)] at e₂
    rw [e₁, ske_100 h₃₂ (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₂), ← (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h₁).1,
      binary_sum_comm (ConvexCoordinateChart D η l _ E), h_loc_5357.flat.indep_pair_reassoc specialized_y_eq_d block_matrix_complexity_bound h_loc_14396, ← energy_gap_le_perturbed_norm_sq]
    linarith
private theorem witt_lift_dist_sq_bound (c ϱ t : ℝ≥0) {x : W.M.F} (hx : bou_100 E x) :
    (isi_100 (c • witt_lift_comparison D η l _ E) - isi_100 x) ^ 2 + isi_100 (c • ConvexCoordinateChart D η l _ (combine_residue_maps E E')) ^ 2 +
      isi_100 (ϱ • witt_lift_comparison D η l _ E') ^ 2 ≤
      dist ((c • ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ (c • witt_lift_comparison D η l _ E ⊞₂ ϱ • witt_lift_comparison D η l _ E'))
        ⊞₂ t • observable_family_value W _ ![E, E'])
        (x ⊞₂ t • observable_family_value W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := uniform_pair_iff.1 (uniformization_both_pairs hE).1
  have h₃₁ := (uniform_pair_iff.1 (uniformization_both_pairs hE).2).2.2
  have log_growth_bound_1 : EquivariantFiltrationAssignment (witt_lift_comparison D η l (n + 1)) := residue_profile_equivariant (window_indicator_measurable_bounded η l)
  have quadratic_terms_le_exp_bound : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l (n + 1)) := residue_profile_equivariant (measurable_bounded_one_sub_window η l)
  obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 hE)
  obtain ⟨Y', adj_100, finite_measure_condition_holds_4, h_arg_8343, h_arg_10058⟩ := exists_compatible_witt_lifts (η := η) (l := l) hE h_loc_5357
  have adj_100 := compatible_pair_smul_1 adj_100 ϱ
  have period_field_value := (h_arg_10058.smul c).bilinear_rat_smul_left ϱ
  have self_adjoint_lie_projection_reindex := ((finite_measure_condition_holds_4 _ (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₁)).smul c).bilinear_rat_smul_left ϱ
  have h_loc_24772 := ((h_arg_8343 _ h_loc_5357.eval_auxiliary_family).smul t).bilinear_rat_smul_left ϱ
  have base_bound_of_witness := (finite_measure_condition_holds_4 x hx).bilinear_rat_smul_left ϱ
  have dependent_pair_germ_bound := period_field_value.box adj_100 self_adjoint_lie_projection_reindex
  have ske_100 : ∀ {Z : characteristic_locus → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → bou_100 Z y →
      matrix_family_bilinear_form (ϱ • witt_lift_comparison D η l _ E') y = 0 := fun h hy => by
    rw [bilinear_form_smul_left, bilinear_form_eq_zero_of_indep h.symm (log_growth_bound_1.preserved_under_nonneg_shift _ h₂) (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₂) hy, mul_zero]
  have definable_polynomial_system := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃)
  have valuation_cutoff_1 := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₁)
  rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 period_field_value self_adjoint_lie_projection_reindex, binary_sum_comm _ (t • _), ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 h_loc_24772 dependent_pair_germ_bound,
    binary_sum_comm (t • _), cone_distance_sq_pairing_bound adj_100 (dependent_pair_germ_bound.box adj_100 h_loc_24772) (base_bound_of_witness.box adj_100 h_loc_24772),
    dependent_pair_germ_bound.pairing_add_of_complementary adj_100 h_loc_24772, base_bound_of_witness.pairing_add_of_complementary adj_100 h_loc_24772, period_field_value.pairing_add_of_complementary adj_100 self_adjoint_lie_projection_reindex, ske_100 h₃₂ definable_polynomial_system, ske_100 h₁₂ valuation_cutoff_1,
    ske_100 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
  obtain ⟨h_arg_13369, h'⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (uniformization_both_pairs hE).2)
  have polynomial_scale_index : c • ConvexCoordinateChart D η l _ (combine_residue_maps E E') ∈ h_arg_13369 := h'.flat.smul c _ (h'.residue_profile_mem (measurable_bounded_one_sub_window η l) 0)
  have measure_normalization_constant : c • witt_lift_comparison D η l _ E ∈ h_arg_13369 := h'.flat.smul c _ (h'.residue_profile_mem (window_indicator_measurable_bounded η l) 1)
  have mQ : t • invariant_form_matrix W _ (combine_residue_maps E E') ∈ h_arg_13369 := h'.flat.smul t _ (h'.hermitian_pairing_eq_twice_norm_sq 0)
  have ad_commutes_with_local_operators : t • invariant_form_matrix W _ E ∈ h_arg_13369 := h'.flat.smul t _ (h'.hermitian_pairing_eq_twice_norm_sq 1)
  have jet_eval := (box_cone_and_is_closed_of_bounded_parameters _).1.smul t _ (invariant_form_mem_bounded_cone (W := W) h₃).2
  have semiring_polynomial := (box_cone_and_is_closed_of_bounded_parameters _).1.smul t _ (invariant_form_mem_bounded_cone (W := W) h₁).2
  have split : t • observable_family_value W _ ![E, E'] = t • invariant_form_matrix W _ (combine_residue_maps E E') ⊞₂ t • invariant_form_matrix W _ E := by
    rw [observable_pair_combine hE, observable_family_value, sum_univ_fin_two, smul_metric_cone_box]
    rfl
  have h_loc_12719 := h'.flat.box _ polynomial_scale_index _ mQ
  rw [split, h'.flat.partial_add_interchange polynomial_scale_index measure_normalization_constant mQ ad_commutes_with_local_operators, binary_sum_comm x,
    ← (indep_dist_and_assoc h₃₁ (h'.preserved_under_nonneg_shift _ mQ) jet_eval semiring_polynomial hx).2,
    (polar_cone_of_indep h₃₁ (h'.preserved_under_nonneg_shift _ h_loc_12719) (h'.preserved_under_nonneg_shift _ mQ) (h'.preserved_under_nonneg_shift _ (h'.flat.box _ h_loc_12719 _ mQ))
      ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ definable_polynomial_system _ jet_eval) jet_eval ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ valuation_cutoff_1 _ semiring_polynomial)
      ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ semiring_polynomial _ hx)).1,
    binary_sum_comm (c • ConvexCoordinateChart ..), dist_comm, dist_add_right_1, add_comm, add_le_add_iff_left, binary_sum_comm,
    ← dist_add_right_1 (t • invariant_form_matrix W _ E) x, ← dist_add_right_1 (t • invariant_form_matrix W _ E) (c • witt_lift_comparison ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W (n + 1)} (hG : Num_100 D η l (n + 1) G) {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ)
include h hG h_loc_1054
private theorem combined_witt_lift_sum : SquareCornerBounds (observable_family_value W _ ![E, E']) (c • witt_lift_matrix_condition W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ (c • witt_lift_comparison D η l _ E ⊞₂ ϱ • witt_lift_comparison D η l _ E')) := by
  have hle_121 := (uniform_pair_iff.1 hE).2.1
  have h_ne_zero_275 := (uniform_pair_iff.1 (uniformization_both_pairs hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (uniform_pair_iff.1 (uniformization_projective_transform hE s1).1).1
  have one : ∀ i, measurable_bounded_on_fundamental_interval p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => measurable_bounded_on_fundamental_interval.const 1
  have hc := measurable_corner_bounds (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => window_indicator η l : ℕ → ℝ → ℝ≥0)) (x := c • witt_lift_matrix_condition W (projective_linear_combination E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.meromorphic_data) (fun i => (one i).smul c)
    (fun i => (window_indicator_measurable_bounded η l i).smul ϱ) ((box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc hL.1))
    ((box_cone_and_is_closed_of_bounded_parameters E').1.smul ϱ _ (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hle_121))
    (by rw [(residue_profile_add_smul one one c hL).2.1, residue_profile_one hL]; exact SquareCornerBounds.exists_root_reflection_matrix _ _)
    (by
      change SquareCornerBounds (invariant_form_matrix W _ E') _ (residue_profile_mem D _ _ E')
      rw [(residue_profile_add_smul (window_indicator_measurable_bounded η l) (window_indicator_measurable_bounded η l) ϱ hle_121).2.1]
      exact (hG.mab_100 E' hle_121).smul ϱ)
  have h_loc_17868 : projective_linear_combination E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, projective_linear_combination, ZMod.val_one]
  change SquareCornerBounds _ _ (residue_profile_mem D _ _ (combine_residue_maps E E') ⊞₂ residue_profile_mem D _ _ E') at hc
  rw [(residue_profile_add_smul one one c h_ne_zero_275).2.1, residue_profile_one h_ne_zero_275,
    (residue_profile_add_smul (window_indicator_measurable_bounded η l) (window_indicator_measurable_bounded η l) ϱ hle_121).2.1,
    ← (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h_ne_zero_275).1, h_loc_17868] at hc
  refine hc.trans (zero_corner_bounds_of_eq (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • witt_lift_comparison D η l _ E' = _
  set Y := witt_lift_comparison D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (uniformization_both_pairs hE).1)
  obtain ⟨K₂, hK₂⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 hE)
  have c₁ : ConvexCoordinateChart D η l _ (combine_residue_maps E E') ∈ K₁ := (hK₁.residue_profiles_mem_compact (measurable_bounded_one_sub_window η l)).1
  have y₁ : Y (combine_residue_maps E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.residue_profiles_mem_compact (window_indicator_measurable_bounded η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.residue_profiles_mem_compact (window_indicator_measurable_bounded η l)
  have energy_gap_le_perturbed_norm_sq : Y (combine_residue_maps E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := residue_profile_additive s1 hE (window_indicator_measurable_bounded η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [smul_add_smul_same, add_tsub_cancel_of_le h_loc_1054]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, smul_metric_cone_box, k₁.indep_pair_reassoc (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.indep_pair_reassoc (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← smul_metric_cone_box c, energy_gap_le_perturbed_norm_sq,
    smul_metric_cone_box c, k₂.indep_pair_reassoc (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem Num_100.pairing_le_smul_norm_mul_norm {x : W.M.F} (hx : bou_100 E x) :
    matrix_family_bilinear_form (c • witt_lift_matrix_condition W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ isi_100 (c • G E) * isi_100 x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • witt_lift_matrix_condition W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := combined_witt_lift_sum hE h hG h_loc_1054
  rw [← hu] at hN ⊢
  rw [gauss_valuation_smul c, (hG.mab_100 E (uniform_pair_iff.1 hE).1).exists_computable_theta_level.2.1, ← gauss_valuation_smul c]
  set a := isi_100 (c • witt_lift_comparison D η l _ E)
  have key : ∀ y, bou_100 E y → (a - isi_100 y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((witt_lift_dist_sq_bound hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.weighted_dist_eq_dist_map y).symm.le.trans (projected_distance_le_dist _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (matrix_family_bilinear_form u x - a * isi_100 x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (matrix_family_bilinear_form u x - a * isi_100 x)) = isi_100 u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((box_cone_and_is_closed_of_bounded_parameters E).1.smul s x hx)
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul s x, matrix_family_bilinear_form_smul_right s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
