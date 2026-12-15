module

public import P.UniformizationSlice_M36799
public import P.SquareCornerFamilyBound_M25964

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l : ℝ}

theorem window_indicator_eq_zero_or_one (η l μ : ℝ) : window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := by
  by_cases h : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h]
theorem window_complement_measurable_bounded (η l : ℝ) : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) := (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.computable_ite {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : measurable_bounded_on_fundamental_interval p γ) (c : Prop) [Decidable c] :
    measurable_bounded_on_fundamental_interval p (if c then γ else 0) := by
  split_ifs
  exacts [h, measurable_bounded_on_fundamental_interval.const 0]
private def nonnegative_scale_weight (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then window_indicator η l else 0
private def window_weight_sequence (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - window_indicator η l) else 0) + fun i => if i = j then γ * window_indicator η l else 0
private theorem measurable_bounded_low (j i : ℕ) : measurable_bounded_on_fundamental_interval p (nonnegative_scale_weight η l j i) := (window_indicator_measurable_bounded_1 η l).computable_ite _
private theorem bounded_measurable_transform {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (window_weight_sequence η l j γ i) :=
  ((hγ.mul (window_complement_measurable_bounded η l)).computable_ite _).add ((hγ.mul (window_indicator_measurable_bounded_1 η l)).computable_ite _)
private theorem localized_weight_eq_add_smul (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    localized_weight_1 η l j ϱ γ = window_weight_sequence η l j γ + ϱ • nonnegative_scale_weight η l j := by
  funext i
  simp only [localized_weight_1, window_weight_sequence, nonnegative_scale_weight, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem localized_weight_zero (j : ℕ) (ϱ : ℝ≥0) : localized_weight_1 η l j ϱ 0 = ϱ • nonnegative_scale_weight η l j := by
  funext i
  simp [localized_weight_eq_add_smul, window_weight_sequence]
private theorem scale_weight_mul_cutoff_eq_zero (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : nonnegative_scale_weight η l j i μ * window_weight_sequence η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [nonnegative_scale_weight, window_weight_sequence, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases window_indicator_eq_zero_or_one η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [nonnegative_scale_weight, h.not_gt]
private theorem scale_weight_add_complement (j : ℕ) : (nonnegative_scale_weight η l j + fun i => 1 - nonnegative_scale_weight η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [nonnegative_scale_weight]
  split_ifs
  · rcases window_indicator_eq_zero_or_one η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem residue_profile_single {n k : ℕ} (hk : k < n) {L : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 L) (γ : ℝ → ℝ≥0) :
    residue_profile_mem D n (fun i => if i = k then γ else 0) L = D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p k ∘ L) := by
  have := (additive_pairing_cone_pair (D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p k ∘ L)) 0).sum_character_eq_single
    (u := fun i => D.indicator_transform_at_six (if i = k then γ else 0) (admissible_ray_of_local_bounds p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.exists_bounded_local_ideal_expansion (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
private def projective_profile (D : CommonMeasureFamily W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := residue_profile_mem D _ (window_weight_sequence η l j γ) (projective_residue_combination E₁ E₂ v)
include hE

private theorem residue_test_eq_indicator_transform {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (v) : projective_profile D η l γ E₁ E₂ v =
    D.indicator_transform_at_six (γ * (1 - window_indicator η l)) (projective_linear_combination (admissible_ray_of_local_bounds p 0 ∘ E₁) (admissible_ray_of_local_bounds p 0 ∘ E₂) v) ⊞₂
      D.indicator_transform_at_six (γ * window_indicator η l) (projective_linear_combination (admissible_ray_of_local_bounds p j ∘ E₁) (admissible_ray_of_local_bounds p j ∘ E₂) v) := by
  have eventually_norm_sub_fderiv_le_second_variable := (uniform_pair_iff.1 (trace_bound_of_residue_combination v hE)).1
  rw [projective_profile, window_weight_sequence, (residue_profile_add_smul (fun _ => (hγ.mul (window_complement_measurable_bounded η l)).computable_ite _)
    (fun _ => (hγ.mul (window_indicator_measurable_bounded_1 η l)).computable_ite _) 0 eventually_norm_sub_fderiv_le_second_variable).1, residue_profile_single j.succ_pos eventually_norm_sub_fderiv_le_second_variable,
    residue_profile_single j.lt_succ_self eventually_norm_sub_fderiv_le_second_variable, admissible_ray_composition _ _ _ j.succ_pos, admissible_ray_composition _ _ _ j.lt_succ_self]

private theorem residue_profile_decomposition (v) : residue_pair_measure D η l j E₁ E₂ =
    residue_profile_mem D _ (nonnegative_scale_weight η l j) (projective_residue_combination E₁ E₂ v) ⊞₂ residue_profile_mem D _ (nonnegative_scale_weight η l j) (projective_cases E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  rw [residue_profile_additive v hE (measurable_bounded_low j), residue_pair_measure, witt_lift_comparison, residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) h₁,
    residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) h₂]
  rfl

private theorem weighted_matrix_condition_residue_pair {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) : ∃ V', Mri_100.compatible_ring_filtrations (residue_pair_measure D η l j E₁ E₂) V' ∧
    (mem_polar_cone_1 (residue_pair_measure D η l j E₁ E₂) ∧ is_admissible_point (residue_pair_measure D η l j E₁ E₂)) ∧ (mem_polar_cone_1 V' ∧ is_admissible_point V') ∧
    ∀ v, Mri_100.weighted_witt_matrix_condition (residue_pair_measure D η l j E₁ E₂) V' (projective_profile D η l γ E₁ E₂ v) ∧
      matrix_family_bilinear_form (residue_pair_measure D η l j E₁ E₂) (projective_profile D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  have low := measurable_bounded_low (p := p) (η := η) (l := l) j
  have compl : ∀ i, measurable_bounded_on_fundamental_interval p (1 - nonnegative_scale_weight η l j i) := fun i => (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (low i).1
  choose 𝒦 h_loc_5357 using fun v => exists_common_uniform_family D (uniformization_pair_of_ne.2 (trace_bound_of_residue_combination v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, mem_polar_cone_1 z ∧ B.power_series_evaluation_condition z := fun v z hz => ⟨(h_loc_5357 v).preserved_under_nonneg_shift z hz, (((h_loc_5357 v).fix z hz).mono
    (Z' := exi_114 E₁ E₂) fun ω ω' e => ((projective_pair_compatible E₁ E₂ v).local_bound_matrix_image ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have energy_gap_le_perturbed_norm_sq : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) → ∀ v, residue_profile_mem D _ δ E₁ ⊞₂ residue_profile_mem D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← residue_profile_additive v hE hδ]
      exact (h_loc_5357 v).flat.box _ ((h_loc_5357 v).residue_profiles_mem_compact hδ).1 _ ((h_loc_5357 v).residue_profiles_mem_compact hδ).2
  have polynomial_eval_at_point : residue_pair_measure D η l j E₁ E₂ = _ := (residue_profile_decomposition hE OnePoint.infty).trans (residue_profile_additive _ hE low)
  have mem_range_iff_mul_vec_eq : ∀ v, residue_pair_measure D η l j E₁ E₂ ∈ 𝒦 v := fun v => polynomial_eval_at_point ▸ energy_gap_le_perturbed_norm_sq low v
  have sum : residue_pair_measure D η l j E₁ E₂ ⊞₂ (residue_profile_mem D _ (fun i => 1 - nonnegative_scale_weight η l j i) E₁ ⊞₂
      residue_profile_mem D _ (fun i => 1 - nonnegative_scale_weight η l j i) E₂) = B.top W := by
    obtain ⟨h_arg_13431, h₀⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 hE)
    rw [polynomial_eval_at_point, h₀.flat.partial_add_interchange (h₀.residue_profiles_mem_compact low).1 (h₀.residue_profiles_mem_compact low).2 (h₀.residue_profiles_mem_compact compl).1
      (h₀.residue_profiles_mem_compact compl).2,
      hB.top, (independent_sum_and_orthogonality h₁₂).1, ← residue_profile_one (D := D) h₁, ← residue_profile_one (D := D) h₂, ← scale_weight_add_complement (η := η) (l := l),
      (residue_profile_add_smul low compl 0 h₁).1, (residue_profile_add_smul low compl 0 h₂).1]
  obtain ⟨adj_100, preserved_under_nonneg_shift, finset_condition_4, the_104⟩ := power_series_map_of_derivations (on _ _ (mem_range_iff_mul_vec_eq OnePoint.infty)) (on _ _ (energy_gap_le_perturbed_norm_sq compl OnePoint.infty)) sum
  refine ⟨_, adj_100, (on _ _ (mem_range_iff_mul_vec_eq OnePoint.infty)).imp_right FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc, ⟨preserved_under_nonneg_shift, finset_condition_4.parameter_condition_of_loc⟩, fun v => ⟨?_, ?_⟩⟩
  · have prime_ideal_matrix_lift : projective_profile D η l γ E₁ E₂ v ∈ 𝒦 v := (h_loc_5357 v).residue_profile_mem (bounded_measurable_transform hγ j) 0
    rw [the_104 _ (on v _ prime_ideal_matrix_lift).2, ← sum, (h_loc_5357 v).flat.add _ (mem_range_iff_mul_vec_eq v) _ (energy_gap_le_perturbed_norm_sq compl v) _ prime_ideal_matrix_lift]
  · obtain ⟨u₁, finite_index_system_data, u₁₂⟩ := uniform_pair_iff.1 (trace_bound_of_residue_combination v hE)
    have zero : ∀ i μ, (nonnegative_scale_weight η l j i μ * window_weight_sequence η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast scale_weight_mul_cutoff_eq_zero j γ i μ
    rw [residue_profile_decomposition hE v, matrix_family_pairing_comm, projective_profile, (h_loc_5357 v).flat.add _ ((h_loc_5357 v).residue_profiles_mem_compact low).1 _ ((h_loc_5357 v).residue_profiles_mem_compact low).2 _
      ((h_loc_5357 v).residue_profiles_mem_compact (bounded_measurable_transform hγ j)).1, matrix_family_pairing_comm]
    refine (congrArg₂ (· + ·) (residue_profile_add_smul low (bounded_measurable_transform hγ j) 0 u₁).2.2 (bilinear_form_eq_zero_of_indep u₁₂
      ((residue_profile_equivariant (bounded_measurable_transform hγ j)).preserved_under_nonneg_shift _ u₁) ((residue_profile_equivariant (bounded_measurable_transform hγ j)).eqv.exists_base_coordinates_of_galois_stable_line u₁)
      ((residue_profile_equivariant low).eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data))).trans ?_
    simp [zero]

private theorem integral_residue_pair_sq (h : HomogeneousEliminationData p η l) : isi_100 (residue_pair_measure D η l j E₁ E₂) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  have low := measurable_bounded_low (p := p) (η := η) (l := l) j
  have sq : ∀ L, siegel_uniformization_1 L → isi_100 (residue_profile_mem D (j + 1) (nonnegative_scale_weight η l j) L) ^ 2 = j * det_scaled_evaluations_eq_smul η := fun L hL => by
    simpa [coefficient_bound_of_algebraic_independence, localized_weight_zero, pairing_self_eq_norm_sq] using
      pairing_same_level (D := D) h (ϱ := 1) (h_loc_11591 := 1) (γ := 0) (γ' := 0) (measurable_bounded_on_fundamental_interval.const 0) (measurable_bounded_on_fundamental_interval.const 0) hL
  rw [residue_profile_decomposition hE OnePoint.infty, residue_profile_additive _ hE low, norm_add_sq_1, sq _ h₁, sq _ h₂,
    bilinear_form_eq_zero_of_indep h₁₂ ((residue_profile_equivariant low).preserved_under_nonneg_shift _ h₁) ((residue_profile_equivariant low).eqv.exists_base_coordinates_of_galois_stable_line h₁) ((residue_profile_equivariant low).eqv.exists_base_coordinates_of_galois_stable_line h₂)]
  ring

private theorem integral_projective_average_sq {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    real_place_factor p C (projective_profile D η l γ E₁ E₂) s = projective_average_term D η l j γ C E₁ E₂ s ∧ mem_polar_cone_1 (projective_average_term D η l j γ C E₁ E₂ s) ∧
      isi_100 (projective_average_term D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (window_indicator_measurable_bounded_1 η l)
  have hC := hγ.mul (window_complement_measurable_bounded η l)
  have first := uniformization_digit hE j.succ_pos
  have last := uniformization_digit hE j.lt_succ_self
  rw [real_place_factor_congr_1 (fun v _ => residue_test_eq_indicator_transform hE hγ v), projective_average_term]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - window_indicator η l) + γ * window_indicator η l = γ := funext fun μ => by
      rcases window_indicator_eq_zero_or_one η l μ with e | e <;> simp [e]
    rw [← real_place_factor_add D first hC C s hA fun μ => by rcases window_indicator_eq_zero_or_one η l μ with e | e <;> simp [e],
      real_place_factor_congr_1 fun v _ => (D.add hC hA (uniform_pair_iff.1 (uniformization_projective_transform first v).1).1).symm, sum]
    exact ⟨rfl, real_place_factor_mem_polar D first hγ C s, integral_square_identity D first hγ C s⟩
  · have ind : Indep (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E₁) (admissible_ray_of_local_bounds p 0 ∘ E₂)) (exi_114 (admissible_ray_of_local_bounds p j ∘ E₁) (admissible_ray_of_local_bounds p j ∘ E₂)) :=
      indep_coordinate_of_not_mem (siegel_uniformization_digits (uniformization_pair_of_ne.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have preserved_under_nonneg_shift := real_place_factor_mem_polar D first hC C s
    have fix := bounded_projective_combination_1 D first hC C s
    have fix' := bounded_projective_combination_1 D last hA C s
    obtain ⟨entry_condition, int, -⟩ := (exists_integrable_majorant C).choose_spec
    refine ⟨D.bounded_parameter_restriction first ind hC C _ (fun v _ => bounded_projective_indicator D last hA v) s,
      (indep_sum_polar_properties ind preserved_under_nonneg_shift fix fix').2 (real_place_factor_mem_polar D last hA C s), ?_⟩
    rw [norm_add_sq_1, bilinear_form_eq_zero_of_indep ind preserved_under_nonneg_shift fix fix', integral_square_identity D first hC, integral_square_identity D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.fundamental_measure_spec.1 D.fundamental_measure_spec.2.1) (int _ hA _ D.fundamental_measure_spec.1 D.fundamental_measure_spec.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases window_indicator_eq_zero_or_one η l μ with e | e <;> simp [e, entry_condition]

theorem uniform_coefficient_control (h : HomogeneousEliminationData p η l) {ϱ : ℝ≥0} {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {q y : ReductionCompatible W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (quadratic_forms_eq_sum_embeddings : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ L))
    (ny : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (y L) (coefficient_bound_of_algebraic_independence D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ≤
        isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ ⊞₂ projective_average_term D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, mem_polar_cone_1 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s ⊞₂ t • observable_family_value W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.meromorphic_data
  have low := measurable_bounded_low (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := exists_independent_subset_rank_bound Unit (uniformization_pair_of_ne.2 hE).1
  obtain ⟨B, hB, -⟩ := (uniformization_pair_of_ne.2 hE).periodic_relation_of_coefficients ind.symm
  obtain ⟨h_arg_3910, adj_100, h_loc_13316, h_arg_11462, -, keep⟩ := observable_family_polar_bounds (W := W) (uniformization_pair_of_ne.2 hE) hB
  obtain ⟨V', h_loc_15728, h_ne_212, h_loc_3513, step_split_measurable_cell⟩ := weighted_matrix_condition_residue_pair (D := D) (η := η) (l := l) hE hγ
  obtain ⟨has_100, preserved_under_nonneg_shift, h_arg_9204⟩ := integral_projective_average_sq (D := D) (η := η) (l := l) hE hγ C s
  have mab_100 : ∀ v ∈ C, SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (scaled_pair_sum q y E₁ E₂ v)
      (projective_profile D η l γ E₁ E₂ v ⊞₂ ϱ • residue_pair_measure D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, finite_index_system_data, -⟩ := uniform_pair_iff.1 (uniformization_projective_transform hE v).1
    obtain ⟨w₁, w₂, -⟩ := uniform_pair_iff.1 (trace_bound_of_residue_combination v hE)
    obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (trace_bound_of_residue_combination v hE))
    have := measurable_corner_bounds v hE hp (measurable_bounded_transform hγ) (measurable_bounded_transform (γ := 0) (measurable_bounded_on_fundamental_interval.const 0)) (hq.exists_base_coordinates_of_galois_stable_line u₁) (hy.exists_base_coordinates_of_galois_stable_line finite_index_system_data)
      (quadratic_forms_eq_sum_embeddings _ u₁) (ny _ finite_index_system_data)
    rw [localized_weight_eq_add_smul, localized_weight_zero,
      (residue_profile_add_smul (γ' := ϱ • nonnegative_scale_weight η l j) (bounded_measurable_transform hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (residue_profile_add_smul low low ϱ w₁).2.1, (residue_profile_add_smul low low ϱ w₂).2.1] at this
    rwa [residue_profile_decomposition hE v, smul_metric_cone_box, ← h_loc_5357.flat.indep_pair_reassoc (x := projective_profile D η l γ E₁ E₂ v) (h_loc_5357.residue_profiles_mem_compact (bounded_measurable_transform hγ j)).1
      (h_loc_5357.flat.smul ϱ _ (h_loc_5357.residue_profiles_mem_compact low).1) (h_loc_5357.flat.smul ϱ _ (h_loc_5357.residue_profiles_mem_compact low).2)]
  have cone := (weighted_matrix_closed_cone W.mass adj_100).cone
  have local_derivation_defect_le : ∀ v ∈ C, Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 (projective_profile D η l γ E₁ E₂ v ⊞₂ ϱ • residue_pair_measure D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, observable_relation (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) fun ω α => admissible_ray_of_local_bounds p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) → ∀ v, residue_profile_mem D _ δ (projective_residue_combination E₁ E₂ v) ∈
        {x | Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 x} := fun hδ v => cone.prime_power_fiber_scaling_finset_sum fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [admissible_ray_composition _ _ _ hi]
      exact keep i hi _ ((bounded_projective_indicator D (uniformization_digit hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (bounded_measurable_transform hγ j) v) _ (cone.smul _ _ ?_)
    rw [residue_profile_decomposition hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.prime_power_fiber_scaling_finset_sum fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).exists_base_coordinates_of_galois_stable_line ((uniform_pair_iff.1 hE).1.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : real_place_factor p C (fun v => projective_profile D η l γ E₁ E₂ v ⊞₂ ϱ • residue_pair_measure D η l j E₁ E₂) s =
      projective_average_term D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ := by
    rw [real_place_factor_update h_loc_15728 fun v _ => (step_split_measurable_cell v).1, has_100]
  have sq : isi_100 (projective_average_term D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p := by
    have ske_100 : matrix_family_bilinear_form (projective_average_term D η l j γ C E₁ E₂ s) (residue_pair_measure D η l j E₁ E₂) = 0 := by
      rw [← has_100, matrix_family_pairing_comm, bilinear_real_place_factor_eq_sum h_loc_15728 fun v _ => (step_split_measurable_cell v).1]
      exact Finset.sum_eq_zero fun v _ => (step_split_measurable_cell v).2
    rw [norm_add_sq_1, matrix_family_bilinear_form_smul_right, ske_100, h_arg_9204, gauss_valuation_smul, mul_pow, integral_residue_pair_sq hE h, D.measure_eq_real_line hp]
    push_cast
    ring
  obtain ⟨le, valuation_aeval_lt_one_iff_specialize⟩ := square_corner_family_bound adj_100 C local_derivation_defect_le mab_100 s
  have h_loc_21452 := real_place_factor_matrix_condition adj_100 local_derivation_defect_le s
  rw [eq] at le valuation_aeval_lt_one_iff_specialize h_loc_21452
  rw [← sq, binary_sum_comm (_ • _)]
  refine ⟨pow_le_pow_left₀ (matrix_norm_nonneg _) le 2, fun ge h3 hs => ?_⟩
  have h_le_1625 := valuation_aeval_lt_one_iff_specialize ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 ge) h3 hs
  refine ⟨h_le_1625, h_le_1625.preserved_under_nonneg_shift adj_100 h_loc_21452 (polar_cone_add_smul_pair h_loc_15728 h_ne_212 h_loc_3513 preserved_under_nonneg_shift (has_100 ▸ real_place_factor_matrix_condition h_loc_15728 (fun v _ => (step_split_measurable_cell v).1) s) _).1
    fun u hu => ?_⟩
  exact (exists_common_orthogonal_point adj_100 (h_loc_13316.imp_right FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc) (h_arg_11462.imp_right FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc) hu).imp_right And.left

end Ari_102.PrimeLocalAnalysis
