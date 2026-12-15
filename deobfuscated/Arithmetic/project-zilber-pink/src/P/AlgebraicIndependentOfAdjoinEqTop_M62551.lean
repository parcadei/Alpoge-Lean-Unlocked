module

public import P.AdjointRelationOfTraceSqEq_M88747

public import P.SquareCornerBounds_M41576

import P.BoundedRatioOfSubspaceCondition_M65132

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average {x : W.M.F} (h : mem_polar_cone_1 x) : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := polar_projection_eq_zero h

theorem mem_polar_cone_of_eventual_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : mem_polar_cone_1 (W.F x) := polar_of_residue_model h

theorem mem_polar_cone_of_local {Z : characteristic_locus → Γ} (h : Loc Z) : mem_polar_cone_1 (witt_lift_matrix_condition W Z) := polar_of_residue_model (eventual_residue_model_of_local h)

theorem FilteredNilpotentGenerators.preserved_under_nonneg_shift (B : FilteredNilpotentGenerators) : mem_polar_cone_1 (B.top W) ∧ mem_polar_cone_1 (B.exi_106 W) := by
  have hloc := FiniteMeasureModels.loc_finite_coordinate_projection B.I
  have h_loc_6181 : (configuration_space.finite_family_element ⊤ B.I).EventualResidueModel := ⟨B.I, configuration_space.finite_filtration_of_relation le_top⟩
  refine ⟨?_, show mem_polar_cone_1 (B.g • finite_coordinate_element _ B.I) from ?_⟩
  · rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, smul_local_observable _ hloc]; exact mem_polar_cone_of_local (Loc.prime_power_lift_condition_reindex hloc _)
  · rw [finite_coordinate_element, smul_eq_move_of_eventual_residue_model _ h_loc_6181]
    exact mem_polar_cone_of_eventual_residue_model (eventual_residue_model_closure.move h_loc_6181 B.g.property)


set_option linter.unusedVariables false in
theorem polar_cone_smul_add {x x' : W.M.F} (h : mem_polar_cone_1 x) (h' : mem_polar_cone_1 x') (h'' : mem_polar_cone_1 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, admissible_point p → matrix_family_bilinear_form x p = 0 ∧ matrix_family_bilinear_form x' p = 0) (a b : ℝ≥0) :
    mem_polar_cone_1 (a • x ⊞₂ b • x') := fun p hp => by
  rw [MetricCone.matrix_family_pairing_comm]
  refine (bilinear_form_combination_eq_zero ?_ ?_ ?_ a b).le <;> rw [MetricCone.matrix_family_pairing_comm]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem pairing_add_smul_right_2 {n n' x z : W.M.F} (h : Mri_100.compatible_ring_filtrations n n') (hx : Mri_100.weighted_witt_matrix_condition n n' x)
    (hz : Mri_100.weighted_witt_matrix_condition n n' z)
    (t : ℝ≥0) : matrix_family_bilinear_form z (x ⊞₂ t • n) = matrix_family_bilinear_form z x + t * matrix_family_bilinear_form z n := by
  have ht : Mri_100.compatible_ring_filtrations (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← MetricCone.smul_metric_cone_box, show n ⊞₂ n' = 0 from h, MetricCone.smul_zero_1]
  have k : ∀ y, Mri_100.weighted_witt_matrix_condition n n' y → Mri_100.weighted_witt_matrix_condition (t • n) (t • n') y := fun y hy => by
    rw [Mri_100.compatible_ring_filtrations.filtration_split_iff ht, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right, ← mul_add,
      (Mri_100.compatible_ring_filtrations.filtration_split_iff h y).1 hy, mul_zero]
  rw [Mri_100.compatible_ring_filtrations.pairing_box_add_of_opposite ht (k x hx) (k z hz), MetricCone.matrix_family_bilinear_form_smul_right]

theorem SquareCornerBounds.preserved_under_nonneg_shift {Ξ h_arg_3910 x y : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (h : SquareCornerBounds Ξ x y)
    (hN : mem_polar_cone_1 y) (hk : ∀ p : W.M.F, admissible_point p → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 p ∧ matrix_family_bilinear_form Ξ p = 0) (t : ℝ≥0) :
    mem_polar_cone_1 (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := tendsto_dist_weighted_pairing Ξ (MetricCone.box x (t • Ξ)) (MetricCone.box y (t • Ξ))
  simp only [add_smul_add_smul_same] at hlim
  have hle := bilinear_pairing_le_of_weighted h_loc_23822 (x := MetricCone.box x (t • Ξ))
    ((Mri_100.compatible_ring_filtrations.weighted_matrix_condition_add_2 h_loc_23822) hy ((Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_2 h_loc_23822) (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_self h_loc_23822) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (tendsto_dist_weighted_pairing Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    MetricCone.matrix_family_pairing_comm (MetricCone.box y _), pairing_add_smul_right_2 h_loc_23822 hy (hk p hp).1 t, MetricCone.matrix_family_pairing_comm p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, MetricCone.matrix_family_pairing_comm p y]


variable [W.IsDense]

theorem algebraic_independent_of_adjoin_eq_top {I : Finset prime_measure_index} {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : finite_prime_integrability_condition W I S) :
    Fin_101.eta_100 (M := W.M) (S ⊓ int_102.Sub.pow ι U) = Fin_101.eta_100 S * Fin_101.eta_100 U :=
  bounded_ratio_of_subspace_condition hU hS

theorem bilinear_form_eq_zero_of_polar_1 {B : FilteredNilpotentGenerators} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) : matrix_family_bilinear_form x y = 0 :=
  bilinear_form_smul_invariant_1 B.g⁻¹ x y ▸ bilinear_form_eq_zero_of_support (mem_polar_cone_1.g hN _) hx hy

theorem bilinear_eq_zero_of_disjoint_support {I I' : Finset prime_measure_index} (hd : Disjoint I I') {x y : W.M.F} (hN : mem_polar_cone_1 x)
    (hx : supported_on_variables I x) (hy : supported_on_variables I' y) : matrix_family_bilinear_form x y = 0 :=
  bilinear_form_eq_zero_of_support hN hx (supported_on_variables.exists_common_exceptional_integer hy hd)

private theorem evaluation_of_filtered_generators {Γ : Type} {Z : characteristic_locus → Γ} {x : W.M.F} (hx : bou_100 Z x) {B : FilteredNilpotentGenerators}
    (hB : B.filtered_generator_condition_1 Z) : B.power_series_evaluation_condition x := by
  have h_loc_8305 := FiniteMeasureModels.filtered_generator_condition_move hB B.g⁻¹
  rw [FiniteMeasureModels.move_inverse_eq_indices] at h_loc_8305
  have h_linIndep_45 : DependsOn (prime_power_lift_condition_reindex B.g⁻¹ Z) ↑B.I := depends_on_iff_kernel_condition.2 (by
    simpa [FilteredNilpotentGenerators.filtered_generator_condition_1, FilteredNilpotentGenerators.exists_complex_lattice_realization, FilteredNilpotentGenerators.extract_weighted_indices, RelationTerm.move_one, RelationTerm.power_series_evaluation_condition] using h_loc_8305)
  have hc := fixed_points_box_cone_is_closed (X := W.M.F) {g | prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex B.g⁻¹ Z) = prime_power_lift_condition_reindex B.g⁻¹ Z}
  have h : filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := Had_100.pro_108
    (BoxCone.clo_100 hc.1 hc.2) (fun g hg => bou_100.smul hx B.g⁻¹ g hg)
  exact (h ▸ bounded_filtration_map_supported h_linIndep_45 (B.g⁻¹ • x) : supported_on_variables B.I (B.g⁻¹ • x))

theorem bilinear_form_eq_zero_of_indep {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) : matrix_family_bilinear_form x y = 0 :=
  let ⟨_, h_mem_1067, residue_pair_value_1⟩ := Indep.periodic_relation_of_coefficients h
  bilinear_form_eq_zero_of_polar_1 hN (evaluation_of_filtered_generators hx h_mem_1067) (bou_100.exists_common_exceptional_integer hy residue_pair_value_1)

private theorem prime_support_of_admissible {p : W.M.F} (hp : admissible_point p) (I : Finset prime_measure_index) : finite_prime_integrable_all_steps W I p :=
  supported_on_variables.exists_common_exceptional_integer (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem mem_polar_cone_1.bilinear_form_eq_zero_of_polar {x p : W.M.F} (hN : mem_polar_cone_1 x) (hx : is_admissible_point x) (hp : admissible_point p) : matrix_family_bilinear_form x p = 0 :=
  bilinear_form_eq_zero_of_support hN hx.choose_spec (prime_support_of_admissible hp _)

private theorem orthogonal_box_dist_sq {B : FilteredNilpotentGenerators} {x x' y y' : W.M.F} (hx : mem_polar_cone_1 x) (hxB : B.power_series_evaluation_condition x)
    (hx' : x' = x ∨ x' = 0) (hy : FilteredNilpotentGenerators.uniform_polynomial_criterion W B y) (hy' : FilteredNilpotentGenerators.uniform_polynomial_criterion W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : BoxCone {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (MetricCone.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, zero_box_add_1] using add_smul_add_smul_same 0 x a b⟩ }
  refine dist_add_le_on_compact hcone (FilteredNilpotentGenerators.polynomial_criterion_closed_box_cone B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [bilinear_form_smul_left, bilinear_form_eq_zero_of_polar_1 hx hxB hz, mul_zero]

theorem dist_translate_and_assoc {B : FilteredNilpotentGenerators} {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y)
    (hy' : B.uniform_polynomial_criterion W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (orthogonal_box_dist_sq hN hx (Or.inl rfl) hy hy').1
  · simpa only [zero_box_add_1, box_zero_eq_top] using (orthogonal_box_dist_sq hN hx (Or.inr rfl) hy hy').2.2.symm

theorem indep_dist_and_assoc {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : mem_polar_cone_1 x)
    (hx : bou_100 Z x) (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, h_mem_1067, residue_pair_value_1⟩ := Indep.periodic_relation_of_coefficients h
  dist_translate_and_assoc hN (evaluation_of_filtered_generators hx h_mem_1067) (bou_100.exists_common_exceptional_integer hy residue_pair_value_1) (bou_100.exists_common_exceptional_integer hy' residue_pair_value_1)

theorem polar_add_1 {B : FilteredNilpotentGenerators} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : B.power_series_evaluation_condition x) (hy : B.uniform_polynomial_criterion W y) (hN' : mem_polar_cone_1 y) :
    mem_polar_cone_1 (x ⊞₂ y) := fun p hp => by
  have e := (orthogonal_box_dist_sq hN hx (Or.inr rfl) hy (y' := p) <| by
    show finite_prime_integrable_all_steps W B.I (B.g⁻¹ • p); rw [hp]; exact prime_support_of_admissible hp _).2.1
  rw [zero_box_add_1, bilinear_form_zero_right, zero_add] at e
  exact e ▸ hN' p hp

theorem dist_sum_sq_eq_of_box_cone {B : FilteredNilpotentGenerators} {𝒦 : Set W.M.F} (h_loc_5357 : BoxCone 𝒦) (hN : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.uniform_polynomial_criterion W y) (hy' : B.uniform_polynomial_criterion W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_add_le_on_compact h_loc_5357 (FilteredNilpotentGenerators.polynomial_criterion_closed_box_cone B).1 (fun u hu _ wed_100 => bilinear_form_eq_zero_of_polar_1 (hN u hu).1 (hN u hu).2 wed_100)
    hx hx' hy hy'

theorem polar_cone_of_indep {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : mem_polar_cone_1 x)
    (hN' : mem_polar_cone_1 x') (h_loc_21775 : mem_polar_cone_1 (x ⊞₂ x')) (hx : bou_100 Z x) (hx' : bou_100 Z x') (hy : bou_100 Z' y)
    (hy' : bou_100 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have exists_chain_preimage := additive_pairing_cone_pair x x'
  have height_bound_scaled_monomial : bou_100 Z (x ⊞₂ x') := (box_cone_and_is_closed_of_bounded_parameters Z).1.box _ hx _ hx'
  refine dist_add_le_on_compact ⟨exists_chain_preimage.zero, exists_chain_preimage.smul, exists_chain_preimage.box⟩ (box_cone_and_is_closed_of_bounded_parameters Z').1 ?_
    ⟨1, 0, by rw [one_smul, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top]⟩
    ⟨0, 1, by rw [one_smul, MetricCone.nnreal_zero_smul, MetricCone.zero_box_add_1]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [MetricCone.matrix_family_pairing_comm]
  refine bilinear_form_combination_eq_zero ?_ ?_ ?_ a b <;> rw [MetricCone.matrix_family_pairing_comm]
  exacts [bilinear_form_eq_zero_of_indep h hN hx hu, bilinear_form_eq_zero_of_indep h hN' hx' hu, (bilinear_form_eq_zero_of_indep h h_loc_21775 height_bound_scaled_monomial hu).le]

theorem indep_sum_polar_properties {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : mem_polar_cone_1 x)
    (hx : bou_100 Z x) (hy : bou_100 Z' y) : exi_148 (x ⊞₂ y) = exi_148 y ∧ (mem_polar_cone_1 y → mem_polar_cone_1 (x ⊞₂ y)) := by
  have hip : ∀ p, admissible_point p → matrix_family_bilinear_form (x ⊞₂ y) p = matrix_family_bilinear_form y p := fun p hp => by
    have e := (polar_cone_of_indep h hN (fun q _ => (MetricCone.bilinear_form_zero_left q).le)
      (by rwa [MetricCone.box_zero_eq_top]) hx (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hy (admissible_point.exists_base_coordinates_of_galois_stable_line hp Z')).2.1
    rwa [MetricCone.zero_box_add_1, MetricCone.bilinear_form_zero_right, zero_add] at e
  have hinv := fixed_points_box_cone_is_closed (X := W.M.F) Set.univ
  exact ⟨projection_eq_of_pairings_eq (𝒦 := {p | admissible_point p}) (by simpa [admissible_point] using hinv.1)
    (by simpa [admissible_point] using hinv.2) hip, fun h_le_2894 p hp => (hip p hp).trans_le (h_le_2894 p hp)⟩

section
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, characteristic_locus → Γ α}
private noncomputable def list_aggregate (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem list_fold_mem_box {K : Set X} (hK : BoxCone K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → list_aggregate l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (list_fold_mem_box hK fun i hi => h i (by simp [hi]))

private theorem bounded_parameter_set_list {u : σ → W.M.F} (hu : ∀ α, bou_100 (Z α) (u α)) (l : List σ) :
    bou_100 (fun ω (β : {β // β ∈ l}) => Z β ω) (list_aggregate l u) :=
  list_fold_mem_box (fixed_points_box_cone_is_closed _).1 fun β hβ =>
    bou_100.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem indep_list_of_not_mem [Fintype σ] (h : joint_observable_condition Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, disjoint_span_image_1, dep⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies h
  have key : Indep (prime_power_lift_condition_reindex g (Z a)) (prime_power_lift_condition_reindex g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    indep_of_disjoint_supports (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        disjoint_span_image_1 fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [prime_power_lift_condition_reindex, Function.comp_def, Equiv.Perm.inv_def] using Indep.prime_power_lift_condition_reindex key g⁻¹

private theorem independent_configuration_comparison [W.IsDense] [Fintype σ] (h : joint_observable_condition Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, BoxCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      mem_polar_cone_1 (list_aggregate l x) ∧ mem_polar_cone_1 (list_aggregate l x') ∧
      dist (list_aggregate l x) (list_aggregate l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      matrix_family_bilinear_form (list_aggregate l x) (list_aggregate l x') = (l.map fun α => matrix_family_bilinear_form (x α) (x' α)).sum ∧
      box (list_aggregate l x) (list_aggregate l x') = list_aggregate l (fun α => box (x α) (x' α))
  | [], _ => by simp [list_aggregate, box_zero_eq_top, mem_polar_cone_1, bilinear_form_zero_left]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := independent_configuration_comparison h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := indep_list_of_not_mem h (List.nodup_cons.1 hl).1
    have f := bounded_parameter_set_list (fun α => (hN α _ (hx α)).2) l
    have f' := bounded_parameter_set_list (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨nonarchimedean_sum_le_one_mul, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := polar_cone_of_indep ind nonarchimedean_sum_le_one_mul na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(indep_sum_polar_properties ind nonarchimedean_sum_le_one_mul ha f).2 n, (indep_sum_polar_properties ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [list_aggregate, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem independent_box_cone_estimate {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} {Z' : characteristic_locus → Δ}
    (h : joint_observable_condition Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h_loc_5357 : ∀ α, BoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, mem_polar_cone_1 x ∧ bou_100 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ x) ∧
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ y) (prime_power_fiber_scaling_finset_sum Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ y) (prime_power_fiber_scaling_finset_sum Finset.univ x' ⊞₂ y') = ∑ α, matrix_family_bilinear_form (x α) (x' α) + matrix_family_bilinear_form y y' ∧
    prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ x' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := independent_configuration_comparison h h_loc_5357 hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → bou_100 (fun ω α => Z α ω) (prime_power_fiber_scaling_finset_sum .univ u) :=
    fun u hu => bou_100.mono (bounded_parameter_set_list (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (h_loc_5357 α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := polar_cone_of_indep h' n n' (b ▸ (independent_configuration_comparison h h_loc_5357 hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type}
private theorem smul_list_box (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • list_aggregate l u = list_aggregate l (fun i => c • u i)
  | [] => MetricCone.smul_zero_1 c
  | _ :: l => (MetricCone.smul_metric_cone_box ..).trans (congrArg _ (smul_list_box c u l))

private theorem map_fold_eq_list_sum [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → list_aggregate l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [list_aggregate, List.map_cons, List.foldr_cons, ← list_aggregate,
      map_fold_eq_list_sum hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [box_zero_eq_top, binary_sum_comm (0 : X), eq_comm]

end

theorem exists_pairing_cone_subset_polar {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z)
    {x : σ → W.M.F} (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, mem_polar_cone_1 y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := independent_configuration_comparison h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ smul_add_smul_same a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (MetricCone.bilinear_form_smul_left ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have height_bound_scaled_monomial (c d : σ → ℝ≥0) : box (list_aggregate l fun α => c α • x α) (list_aggregate l fun α => d α • x α) =
      list_aggregate l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, smul_add_smul_same, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = list_aggregate l fun α => c α • x α},
    ⟨⟨0, ((smul_list_box 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (smul_list_box a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ height_bound_scaled_monomial c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [height_bound_scaled_monomial, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, MetricCone.bilinear_form_smul_left, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [map_fold_eq_list_sum (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem exists_common_bilinear_zero {a a' y : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (hy : matrix_family_bilinear_form a y = 0)
    (hy' : matrix_family_bilinear_form a' y = 0) :
    Mri_100.weighted_witt_matrix_condition a a' y ∧ matrix_family_bilinear_form a y = 0 ∧ matrix_family_bilinear_form a' y = 0 :=
  ⟨(Mri_100.compatible_ring_filtrations.filtration_split_iff h y).2 (by rw [MetricCone.matrix_family_pairing_comm y a, MetricCone.matrix_family_pairing_comm y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem pair_vanishing_of_compatible {B : FilteredNilpotentGenerators} {a a' y : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ B.power_series_evaluation_condition a)
    (ha' : mem_polar_cone_1 a' ∧ B.power_series_evaluation_condition a') (hy : B.uniform_polynomial_criterion W y) : Mri_100.weighted_witt_matrix_condition a a' y ∧ matrix_family_bilinear_form a y = 0 ∧ matrix_family_bilinear_form a' y = 0 :=
  exists_common_bilinear_zero h (bilinear_form_eq_zero_of_polar_1 ha.1 ha.2 hy) (bilinear_form_eq_zero_of_polar_1 ha'.1 ha'.2 hy)

theorem exists_common_orthogonal_point {a a' p : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ is_admissible_point a) (ha' : mem_polar_cone_1 a' ∧ is_admissible_point a')
    (hp : admissible_point p) : Mri_100.weighted_witt_matrix_condition a a' p ∧ matrix_family_bilinear_form a p = 0 ∧ matrix_family_bilinear_form a' p = 0 :=
  exists_common_bilinear_zero h (mem_polar_cone_1.bilinear_form_eq_zero_of_polar ha.1 ha.2 hp) (mem_polar_cone_1.bilinear_form_eq_zero_of_polar ha'.1 ha'.2 hp)

private theorem add_smul_mem_polar [W.IsDense] {a a' x : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ is_admissible_point a)
    (ha' : mem_polar_cone_1 a' ∧ is_admissible_point a') (hx : mem_polar_cone_1 x) (hk : Mri_100.weighted_witt_matrix_condition a a' x) (c : ℝ≥0) :
    mem_polar_cone_1 (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨valuation_specialization_of_integral_generator, hap, -⟩ := exists_common_orthogonal_point h ha ha' hp
  rw [MetricCone.matrix_family_pairing_comm, pairing_add_smul_right_2 h hk valuation_specialization_of_integral_generator c, MetricCone.matrix_family_pairing_comm p x, MetricCone.matrix_family_pairing_comm p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem polar_cone_add_smul_pair {a a' x : W.M.F} (h : Mri_100.compatible_ring_filtrations a a') (ha : mem_polar_cone_1 a ∧ is_admissible_point a)
    (ha' : mem_polar_cone_1 a' ∧ is_admissible_point a')
    (hx : mem_polar_cone_1 x) (hk : Mri_100.weighted_witt_matrix_condition a a' x) (c : ℝ≥0) : mem_polar_cone_1 (x ⊞₂ c • a) ∧ mem_polar_cone_1 (x ⊞₂ c • a') :=
  ⟨add_smul_mem_polar h ha ha' hx hk c, add_smul_mem_polar (Mri_100.compatible_ring_filtrations.symm h) ha' ha hx hk.symm c⟩

theorem power_series_map_of_derivations {B : FilteredNilpotentGenerators} {x definable_exists_of_reindexing : W.M.F} (hx : mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x) (hxc : mem_polar_cone_1 definable_exists_of_reindexing ∧ B.power_series_evaluation_condition definable_exists_of_reindexing)
    (h : x ⊞₂ definable_exists_of_reindexing = B.top W) :
    Mri_100.compatible_ring_filtrations x (definable_exists_of_reindexing ⊞₂ B.exi_106 W) ∧ mem_polar_cone_1 (definable_exists_of_reindexing ⊞₂ B.exi_106 W) ∧ B.power_series_evaluation_condition (definable_exists_of_reindexing ⊞₂ B.exi_106 W) ∧
    ∀ u, B.power_series_evaluation_condition u → (Mri_100.weighted_witt_matrix_condition x (definable_exists_of_reindexing ⊞₂ B.exi_106 W) u ↔ matrix_family_bilinear_form u (B.top W) ≤ matrix_family_bilinear_form u x + matrix_family_bilinear_form u definable_exists_of_reindexing) := by
  have h_loc_8599 := (FilteredNilpotentGenerators.adj_100 (W := W) B).symm
  have dot_product_ad_eq := (FilteredNilpotentGenerators.weighted_condition_of_power_series hxc.2).symm
  have adj_100 : Mri_100.compatible_ring_filtrations x (box definable_exists_of_reindexing (FilteredNilpotentGenerators.exi_106 W B)) := by
    unfold Mri_100.compatible_ring_filtrations
    rw [← Mri_100.compatible_ring_filtrations.independent_sum_assoc h_loc_8599 (FilteredNilpotentGenerators.weighted_condition_of_power_series hx.2).symm dot_product_ad_eq, h]
    exact FilteredNilpotentGenerators.adj_100 B
  have h_loc_4812 := (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).2
  refine ⟨adj_100, fun p hp => ?_, (box_cone_and_is_closed (X := W.M.F) B).1.box _ hxc.2 _ h_loc_4812,
    fun u hu => ?_⟩
  · have hoff : FilteredNilpotentGenerators.uniform_polynomial_criterion W B p := bou_100.exists_common_exceptional_integer (admissible_point.exists_base_coordinates_of_galois_stable_line hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [matrix_family_pairing_comm, Mri_100.compatible_ring_filtrations.pairing_box_add_of_opposite h_loc_8599 dot_product_ad_eq (FilteredNilpotentGenerators.local_affine_relation hoff).symm, matrix_family_pairing_comm p, matrix_family_pairing_comm p]
    linarith [bilinear_form_eq_zero_of_polar_1 hxc.1 hxc.2 hoff, bilinear_form_eq_zero_of_polar_1 (FilteredNilpotentGenerators.preserved_under_nonneg_shift B).2 h_loc_4812 hoff]
  · have e := (Mri_100.compatible_ring_filtrations.filtration_split_iff (FilteredNilpotentGenerators.adj_100 B) u).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hu)
    have le := Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform adj_100 u
    rw [Mri_100.compatible_ring_filtrations.filtration_split_iff adj_100]
    rw [Mri_100.compatible_ring_filtrations.pairing_box_add_of_opposite h_loc_8599 dot_product_ad_eq (FilteredNilpotentGenerators.weighted_condition_of_power_series hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem mem_polar_cone_of_eq_zero (h : configuration_measure_condition_1 configuration_space.EventualResidueModel W.F) {x : W.M.F} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : mem_polar_cone_1 x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε := fun S =>
    (by rw [NormalizedMeasureAction.IsDense.dense]; trivial : S ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale Unit)
  have e : p.exists_maximal_ideal_of_valuation.represents_ultralimit_scalar_action p.mul_volume_ball_le_lintegral_of_circle_average = p := by
    simp only [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_shift_1, neg_add_cancel, Mri_100.scalar_action_zero]
  rw [← e, Mri_100.pairing_translate_right, W.fixed_point_component_zero h dense p fun g => hp g, bilinear_form_zero_right, hx,
    mul_zero, add_zero]


end Ari_102.PrimeLocalAnalysis
