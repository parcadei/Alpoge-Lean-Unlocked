module

public import P.UniformizationSlice_M36799

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

private theorem cone_distance_sq_pairing_bound {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.HomogeneousEliminationData n n' a) (hb : MetricCone.HomogeneousEliminationData n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + isi_100 n ^ 2 + 2 * (matrix_family_bilinear_form n a - matrix_family_bilinear_form n b) := by
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, norm_add_sq_1, matrix_family_pairing_comm _ b, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite h ha hb, matrix_family_pairing_comm b a, matrix_family_pairing_comm n, matrix_family_pairing_comm n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ}

private theorem window_indicator_measurable_bounded (η l : ℝ) (_ : ℕ) : measurable_bounded_on_fundamental_interval p (window_indicator η l) := window_indicator_measurable_bounded_1 η l
private theorem measurable_bounded_one_sub_window (η l : ℝ) (_ : ℕ) : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) := (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1

private theorem chart_comparison_pairing_eq_zero {j : ℕ} {L : characteristic_locus → ZMod (p ^ j)} (hL : siegel_uniformization_1 L) :
    ConvexCoordinateChart D η l j L ⊞₂ witt_lift_comparison D η l j L = witt_lift_matrix_condition W L ∧ matrix_family_bilinear_form (ConvexCoordinateChart D η l j L) (witt_lift_comparison D η l j L) = 0 := by
  have cases : ∀ μ, window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := fun μ => by by_cases h : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h]
  obtain ⟨add, -, prod⟩ := residue_profile_add_smul (D := D) (measurable_bounded_one_sub_window η l) (window_indicator_measurable_bounded η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← residue_profile_one (D := D) hL]
    refine congrArg (residue_profile_mem D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 (exi_114 E E'))
private def combine_residue_maps (E E' : characteristic_locus → ZMod (p ^ (n + 1))) : characteristic_locus → ZMod (p ^ (n + 1)) := projective_residue_combination E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem combine_residue_maps_comm (E E' : characteristic_locus → ZMod (p ^ (n + 1))) : combine_residue_maps E E' = combine_residue_maps E' E := by
  refine funext fun ω => (residue_digits_bijective _).1 (funext fun i => ?_)
  refine (congrFun (admissible_ray_composition E E' _ i.2) ω).trans (.trans ?_ (congrFun (admissible_ray_composition E' E _ i.2) ω).symm)
  simp [projective_linear_combination, add_comm]

include hE
omit [W.IsDense] in
private theorem uniformization_both_pairs : siegel_uniformization_1 (exi_114 (combine_residue_maps E E') E') ∧ siegel_uniformization_1 (exi_114 (combine_residue_maps E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  exact ⟨trace_bound_of_residue_combination _ hE, combine_residue_maps_comm E E' ▸ trace_bound_of_residue_combination _ (uniform_pair_iff.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem observable_pair_combine : observable_family_value W _ ![E, E'] = observable_family_value W _ ![combine_residue_maps E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  rw [combine_residue_maps_comm]
  refine .trans ?_ ((projective_pair_compatible E' E (1 : ZMod p)).eval_auxiliary_family (uniformization_pair_of_ne.2 (uniform_pair_iff.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [observable_family_value, observable_family_value, sum_univ_fin_two, sum_univ_fin_two, binary_sum_comm]
  rfl

private theorem exists_compatible_witt_lifts {𝒦 : Set W.M.F} (h_loc_5357 : InvariantIndicatorCone D ![E, E'] 𝒦) : ∃ Y', witt_lift_comparison D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, bou_100 E x → MetricCone.HomogeneousEliminationData (witt_lift_comparison D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, MetricCone.HomogeneousEliminationData (witt_lift_comparison D η l _ E') Y' x) ∧
    MetricCone.HomogeneousEliminationData (witt_lift_comparison D η l _ E') Y' (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) := by
  obtain ⟨T, -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := uniform_pair_iff.1 (uniformization_both_pairs hE).1
  have h₃₁ := (uniform_pair_iff.1 (uniformization_both_pairs hE).2).2.2
  have log_growth_bound_1 : EquivariantFiltrationAssignment (witt_lift_comparison D η l (n + 1)) := residue_profile_equivariant (window_indicator_measurable_bounded η l)
  have quadratic_terms_le_exp_bound : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l (n + 1)) := residue_profile_equivariant (measurable_bounded_one_sub_window η l)
  have ker : ∀ ω ω', exi_114 E E' ω = exi_114 E E' ω' ↔ exi_114 (combine_residue_maps E E') E' ω = exi_114 (combine_residue_maps E E') E' ω' := fun ω ω' => by
    have := (projective_pair_compatible E E' (1 : ZMod p)).local_bound_matrix_image ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, mem_polar_cone_1 z ∧ B.power_series_evaluation_condition z := fun z hz => ⟨h_loc_5357.preserved_under_nonneg_shift z hz, ((h_loc_5357.fix z hz).mono (Z' := exi_114 E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have measure_normalization_constant : witt_lift_comparison D η l _ E ∈ 𝒦 ∧ witt_lift_comparison D η l _ E' ∈ 𝒦 := ⟨h_loc_5357.residue_profile_mem (window_indicator_measurable_bounded η l) 0, h_loc_5357.residue_profile_mem (window_indicator_measurable_bounded η l) 1⟩
  have polynomial_scale_index : ConvexCoordinateChart D η l _ E ∈ 𝒦 ∧ ConvexCoordinateChart D η l _ E' ∈ 𝒦 := ⟨h_loc_5357.residue_profile_mem (measurable_bounded_one_sub_window η l) 0, h_loc_5357.residue_profile_mem (measurable_bounded_one_sub_window η l) 1⟩
  have mF : witt_lift_matrix_condition W E ∈ 𝒦 := (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h₁).1 ▸ h_loc_5357.flat.box _ polynomial_scale_index.1 _ measure_normalization_constant.1
  have com_124 := h_loc_5357.flat.box _ mF _ polynomial_scale_index.2
  have sum : witt_lift_comparison D η l _ E' ⊞₂ (witt_lift_matrix_condition W E ⊞₂ ConvexCoordinateChart D η l _ E') = B.top W := by
    rw [binary_sum_comm, h_loc_5357.flat.indep_pair_reassoc mF polynomial_scale_index.2 measure_normalization_constant.2, (chart_comparison_pairing_eq_zero h₂).1, hB.top, (independent_sum_and_orthogonality h₁₂).1]
  obtain ⟨adj_100, -, -, the_104⟩ := power_series_map_of_derivations (on _ measure_normalization_constant.2) (on _ com_124) sum
  simp only [adj_100.filtration_split_iff] at the_104
  refine ⟨_, adj_100, fun x hx => (the_104 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (the_104 x (on x hx).2).2 ?_, (the_104 _ (((quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := pairing_box_add_of_opposite x (witt_lift_matrix_condition W E) (ConvexCoordinateChart D η l _ E')
    rw [matrix_family_pairing_comm x (ConvexCoordinateChart ..), bilinear_form_eq_zero_of_indep h₁₂.symm (quadratic_terms_le_exp_bound.preserved_under_nonneg_shift _ h₂) (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₂) hx] at this
    rw [hB.top, (bilinear_pair_of_indep h₁₂ hx).1, matrix_family_pairing_comm x (witt_lift_comparison ..), bilinear_form_eq_zero_of_indep h₁₂.symm (log_growth_bound_1.preserved_under_nonneg_shift _ h₂) (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₂) hx]
    linarith
  · rw [← sum, h_loc_5357.flat.add _ measure_normalization_constant.2 _ com_124 _ hx]
  ·
    obtain ⟨h_arg_13369, h'⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (uniformization_both_pairs hE).1)
    have ske_100 : ∀ {Z : characteristic_locus → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (combine_residue_maps E E') Z → bou_100 Z y →
        matrix_family_bilinear_form (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) y = 0 := fun h => bilinear_form_eq_zero_of_indep h (quadratic_terms_le_exp_bound.preserved_under_nonneg_shift _ h₃) (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃)
    have energy_gap_le_perturbed_norm_sq : ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ ConvexCoordinateChart D η l _ E' = ConvexCoordinateChart D η l _ E ⊞₂ ConvexCoordinateChart D η l _ E' := by
      rw [ConvexCoordinateChart, combine_residue_maps]
      exact residue_profile_additive _ hE (measurable_bounded_one_sub_window η l)
    have e₁ : matrix_family_bilinear_form (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (B.top W) = isi_100 (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) ^ 2 := by
      have h_loc_1961 : ConvexCoordinateChart D η l _ (combine_residue_maps E E') ∈ h_arg_13369 := h'.residue_profile_mem (measurable_bounded_one_sub_window η l) 0
      have mY' : witt_lift_comparison D η l _ (combine_residue_maps E E') ∈ h_arg_13369 := h'.residue_profile_mem (window_indicator_measurable_bounded η l) 0
      have top : B.top W = witt_lift_matrix_condition W (exi_114 (combine_residue_maps E E') E') :=
        hB.top.trans (valuation_matrix_eq_of_same_fibers (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (bilinear_pair_of_indep h₃₂ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃)).1,
        ← (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ h_loc_1961 _ mY' _ h_loc_1961, pairing_self_eq_norm_sq,
        (chart_comparison_pairing_eq_zero h₃).2, add_zero]
    have e₂ := pairing_box_add_of_opposite (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (witt_lift_comparison D η l _ E) (ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ ConvexCoordinateChart D η l _ E')
    have e₃ := pairing_box_add_of_opposite (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (ConvexCoordinateChart D η l _ E')
    rw [pairing_self_eq_norm_sq, ske_100 h₃₂ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₂)] at e₃
    rw [ske_100 h₃₁ (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₁)] at e₂
    rw [e₁, ske_100 h₃₂ (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₂), ← (chart_comparison_pairing_eq_zero (D := D) (η := η) (l := l) h₁).1, binary_sum_comm (ConvexCoordinateChart D η l _ E),
      h_loc_5357.flat.indep_pair_reassoc measure_normalization_constant.1 polynomial_scale_index.1 polynomial_scale_index.2, ← energy_gap_le_perturbed_norm_sq]
    linarith

private theorem witt_lift_dist_sq_bound (c ϱ t : ℝ≥0) {x : W.M.F} (hx : bou_100 E x) :
    (isi_100 (c • witt_lift_comparison D η l _ E) - isi_100 x) ^ 2 + isi_100 (c • ConvexCoordinateChart D η l _ (combine_residue_maps E E')) ^ 2 + isi_100 (ϱ • witt_lift_comparison D η l _ E') ^ 2 ≤
      dist ((c • ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ (c • witt_lift_comparison D η l _ E ⊞₂ ϱ • witt_lift_comparison D η l _ E')) ⊞₂ t • observable_family_value W _ ![E, E'])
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
  have ske_100 : ∀ {Z : characteristic_locus → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → bou_100 Z y → matrix_family_bilinear_form (ϱ • witt_lift_comparison D η l _ E') y = 0 :=
    fun h hy => by rw [bilinear_form_smul_left, bilinear_form_eq_zero_of_indep h.symm (log_growth_bound_1.preserved_under_nonneg_shift _ h₂) (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₂) hy, mul_zero]
  have definable_polynomial_system := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line h₃)
  have valuation_cutoff_1 := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (log_growth_bound_1.eqv.exists_base_coordinates_of_galois_stable_line h₁)
  rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 period_field_value self_adjoint_lie_projection_reindex, binary_sum_comm _ (t • _), ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 h_loc_24772 dependent_pair_germ_bound, binary_sum_comm (t • _),
    cone_distance_sq_pairing_bound adj_100 (dependent_pair_germ_bound.box adj_100 h_loc_24772) (base_bound_of_witness.box adj_100 h_loc_24772), dependent_pair_germ_bound.pairing_add_of_complementary adj_100 h_loc_24772, base_bound_of_witness.pairing_add_of_complementary adj_100 h_loc_24772,
    period_field_value.pairing_add_of_complementary adj_100 self_adjoint_lie_projection_reindex, ske_100 h₃₂ definable_polynomial_system, ske_100 h₁₂ valuation_cutoff_1, ske_100 h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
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
  rw [split, h'.flat.partial_add_interchange polynomial_scale_index measure_normalization_constant mQ ad_commutes_with_local_operators, binary_sum_comm x, ← (indep_dist_and_assoc h₃₁ (h'.preserved_under_nonneg_shift _ mQ) jet_eval semiring_polynomial hx).2,
    (polar_cone_of_indep h₃₁ (h'.preserved_under_nonneg_shift _ h_loc_12719) (h'.preserved_under_nonneg_shift _ mQ) (h'.preserved_under_nonneg_shift _ (h'.flat.box _ h_loc_12719 _ mQ)) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ definable_polynomial_system _ jet_eval) jet_eval
      ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ valuation_cutoff_1 _ semiring_polynomial) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ semiring_polynomial _ hx)).1, binary_sum_comm (c • ConvexCoordinateChart ..), dist_comm,
    dist_add_right_1, add_comm, add_le_add_iff_left, binary_sum_comm, ← dist_add_right_1 (t • invariant_form_matrix W _ E) x,
    ← dist_add_right_1 (t • invariant_form_matrix W _ E) (c • witt_lift_comparison ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W (n + 1)} (hG : Num_100 D η l (n + 1) G) {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ)
include h hG h_loc_1054
private theorem combined_witt_lift_sum : SquareCornerBounds (observable_family_value W _ ![E, E']) (c • witt_lift_matrix_condition W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • ConvexCoordinateChart D η l _ (combine_residue_maps E E') ⊞₂ (c • witt_lift_comparison D η l _ E ⊞₂ ϱ • witt_lift_comparison D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 (uniformization_both_pairs hE).1).1
  have line : projective_linear_combination (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [projective_linear_combination, ZMod.val_one]
  have hL : siegel_uniformization_1 fun ω => E ω + E' ω := line ▸ (uniform_pair_iff.1 (uniformization_projective_transform (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, measurable_bounded_on_fundamental_interval p 1 := fun _ => measurable_bounded_on_fundamental_interval.const 1
  have upper_half_plane_twist : ∀ L, siegel_uniformization_1 L → residue_profile_mem D (n + 1) (c • fun _ => 1) L = c • witt_lift_matrix_condition W L := fun L hL => by
    rw [(residue_profile_add_smul one one c hL).2.1, residue_profile_one hL]
  have split_variable_equiv : residue_profile_mem D (n + 1) (ϱ • fun _ => window_indicator η l) E' = ϱ • witt_lift_comparison D η l _ E' :=
    (residue_profile_add_smul (window_indicator_measurable_bounded η l) (window_indicator_measurable_bounded η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, measurable_bounded_on_fundamental_interval p γ → ∀ i, measurable_bounded_on_fundamental_interval p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.meromorphic_data
  have exists_chart_for_parameter_fiber := fun x y => measurable_corner_bounds (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (window_indicator_measurable_bounded η l 0))
    (x := x) (y := y)
  specialize exists_chart_for_parameter_fiber (c • witt_lift_matrix_condition W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show projective_cases (p := p) E E' (1 : ZMod p) = E' from rfl, upper_half_plane_twist _ hL, split_variable_equiv, ← combine_residue_maps, upper_half_plane_twist _ h₃] at exists_chart_for_parameter_fiber
  have mab_100 := exists_chart_for_parameter_fiber ((box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc hL.1)) ((box_cone_and_is_closed_of_bounded_parameters _).1.smul ϱ _ (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h₂))
    (SquareCornerBounds.exists_root_reflection_matrix _ _) ((hG.mab_100 E' h₂).smul ϱ)
  obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (uniformization_both_pairs hE).1)
  have measure_normalization_constant : witt_lift_comparison D η l _ (combine_residue_maps E E') ∈ 𝒦 ∧ witt_lift_comparison D η l _ E' ∈ 𝒦 := h_loc_5357.residue_profiles_mem_compact (window_indicator_measurable_bounded η l)
  have polynomial_scale_index : ConvexCoordinateChart D η l _ (combine_residue_maps E E') ∈ 𝒦 := (h_loc_5357.residue_profiles_mem_compact (measurable_bounded_one_sub_window η l)).1
  have energy_gap_le_perturbed_norm_sq : witt_lift_comparison D η l _ (combine_residue_maps E E') ⊞₂ witt_lift_comparison D η l _ E' = witt_lift_comparison D η l _ E ⊞₂ witt_lift_comparison D η l _ E' := by
    rw [witt_lift_comparison, combine_residue_maps]
    exact residue_profile_additive _ hE (window_indicator_measurable_bounded η l)
  have flat : c • witt_lift_comparison D η l _ E ⊞₂ ϱ • witt_lift_comparison D η l _ E' = c • witt_lift_comparison D η l _ (combine_residue_maps E E') ⊞₂ ϱ • witt_lift_comparison D η l _ E' := by
    rw [← add_tsub_cancel_of_le h_loc_1054, ← add_smul_add_smul_same, ← add_smul_add_smul_same, ← smul_metric_cone_box, ← smul_metric_cone_box, energy_gap_le_perturbed_norm_sq]
  rw [flat, ← h_loc_5357.flat.indep_pair_reassoc (h_loc_5357.flat.smul c _ polynomial_scale_index) (h_loc_5357.flat.smul c _ measure_normalization_constant.1) (h_loc_5357.flat.smul ϱ _ measure_normalization_constant.2), ← smul_metric_cone_box,
    (chart_comparison_pairing_eq_zero h₃).1]
  exact mab_100

theorem Num_100.pairing_le_smul_norm_mul_norm {x : W.M.F} (hx : bou_100 E x) :
    matrix_family_bilinear_form (c • witt_lift_matrix_condition W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ isi_100 (c • G E) * isi_100 x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 (uniformization_both_pairs hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.finite_polynomial_system_estimate h₁ fun a => Equiv.addRight a
  have nonproportional_of_distinct_unit_residues := ge_of_tendsto' ((tendsto_dist_weighted_pairing _ _ _).pow 2) fun t => witt_lift_dist_sq_bound (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (combined_witt_lift_sum hE h hG h_loc_1054).weighted_dist_eq_dist_map] at nonproportional_of_distinct_unit_residues
  replace nonproportional_of_distinct_unit_residues := nonproportional_of_distinct_unit_residues.trans (pow_le_pow_left₀ (matrix_weight_nonneg _ _ _) (projected_distance_le_dist _ _ _) 2)
  have log_growth_bound_1 : ∀ L, siegel_uniformization_1 L → isi_100 (witt_lift_comparison D η l _ L) = isi_100 (G E) := fun L hL => by
    rw [← (hG.mab_100 L hL).exists_computable_theta_level.2.1, ← sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _), hG.norm_sq_eq_step_sum h hL, hG.norm_sq_eq_step_sum h h₁]
  have h_loc_20774 : isi_100 (witt_lift_matrix_condition W fun ω => E ω + E' ω) ^ 2 = isi_100 (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) ^ 2 + isi_100 (G E) ^ 2 := by
    have := norm_add_sq_1 (ConvexCoordinateChart D η l _ (combine_residue_maps E E')) (witt_lift_comparison D η l _ (combine_residue_maps E E'))
    rw [(chart_comparison_pairing_eq_zero h₃).1, (chart_comparison_pairing_eq_zero h₃).2, log_growth_bound_1 _ h₃, local_value_sq_eq h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (local_value_sq_eq hL.1).trans (hL.H.trans this)
  have ske_100 : matrix_family_bilinear_form (witt_lift_matrix_condition W fun ω => E ω + E' ω) (G E') = 0 :=
    bilinear_form_eq_zero_of_indep ind (mem_polar_cone_of_local hL.1) (bounded_parameter_set_of_loc hL.1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h₂)
  rw [dist_sq_eq_symm_integral, norm_add_sq_1, bilinear_form_smul_invariant, ske_100] at nonproportional_of_distinct_unit_residues
  simp only [gauss_valuation_smul, mul_pow, h_loc_20774, log_growth_bound_1 _ h₁, log_growth_bound_1 _ h₂, (hG.mab_100 E' h₂).exists_computable_theta_level.2.1] at nonproportional_of_distinct_unit_residues ⊢
  nlinarith

end Ari_102.PrimeLocalAnalysis
