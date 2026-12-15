module
public import P.FamilyBoundSmul_M19925

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasureEstimates_2
open com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone.PrimeMeasures_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}


omit [W.IsDense] in
private theorem action_maps_cone (g : residue_coordinate_space) (y : W.M.F) :
    g • y = Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (fun A => W.ratio_multiplier_eq g Unit A) y := by
  show W.aeval_preserves_congruence g y = _
  apply Mri_100.ext
  funext a
  rw [Fin_101.map_filtration_step_2, NormalizedMeasureAction.action_step]

omit [W.IsDense] in
private theorem smul_finite_point_modification (g : residue_coordinate_space) (N' : Finset (OnePoint (padic_matrix_set_transform p))) (z : OnePoint (padic_matrix_set_transform p) → W.M.F)
    (s : OnePoint (padic_matrix_set_transform p)) : g • finite_point_modification p N' z s = finite_point_modification p N' (fun v => g • z v) s := by
  simp only [action_maps_cone]
  rw [measure_hom_of_singleton_bounds]

omit [W.IsDense] in
private theorem residue_smul_add (g : residue_coordinate_space) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.action_map_add g x y

omit [W.IsDense] in
private theorem residue_smul_comm_1 (g : residue_coordinate_space) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.permutation_smul g c x

omit [W.IsDense] in
private theorem projective_direction_combination (hn : 1 ≤ n) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') : projective_direction_relation E₁ E₂ w (projective_linear_combination E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := siegel_uniformization_1.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := siegel_uniformization_1.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, admissible_ray_of_local_bounds p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [admissible_ray_zero_eq_cast, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, admissible_ray_of_local_bounds p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have exists_normalized_moment_derivative : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [admissible_ray_zero_eq_cast, map_one]
  have has_matrix_derivative_at_ratio : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [admissible_ray_zero_eq_cast, map_zero]
  refine ⟨Matrix.of ![projective_linear_combination (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [is_unit_iff_reduction_ne_zero, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), admissible_ray_of_local_bounds p 0 (x - y) = admissible_ray_of_local_bounds p 0 x - admissible_ray_of_local_bounds p 0 y := by
      intro x y
      simp only [admissible_ray_zero_eq_cast, map_sub]
    rw [hsub, residue_zero_mul, residue_zero_mul, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [projective_linear_combination, a₁, b₁, exists_normalized_moment_derivative, has_matrix_derivative_at_ratio]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [projective_linear_combination, b₁, b₂, exists_normalized_moment_derivative, has_matrix_derivative_at_ratio, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [projective_linear_combination, a₁, b₁, a₂, b₂, exists_normalized_moment_derivative, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [polynomial_expression_bound_map_of_monomials, projective_linear_combination, Fin.sum_univ_two]
    | coe s' => simp [polynomial_expression_bound_map_of_monomials, projective_linear_combination, Fin.sum_univ_two]

private theorem projective_weight_bound (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_arg_8347 : ∀ μ ∈ ima_100 p, b 0 μ ≤ ϱ)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : characteristic_locus → ZMod (p ^ n)}
    (hF : projective_direction_relation E₁ E₂ v L L') {M : ℕ} {Z : characteristic_locus → Fin M → ZMod (p ^ n)} (hT : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) Z))
    (σ : residue_coordinate_space) (h_loc_13210 : prime_power_lift_condition_reindex σ L = L) (h_loc_12784 : prime_power_lift_condition_reindex σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_loc_23703 : prime_power_lift_condition_reindex σ (projective_linear_combination E₁ E₂ w) = fun ω => projective_linear_combination E₁ E₂ w ω + κ (Z ω)) :
    σ • (projective_residue_weight S n b e E₁ E₂ w ⊞₂ ϱ • witt_lift_matrix_condition W Z) = projective_residue_weight S n b e E₁ E₂ w ⊞₂ ϱ • witt_lift_matrix_condition W Z := by
  have h_loc_4252 := projective_direction_combination hn hE hvw hF
  have h_le_3843 : siegel_uniformization_1 (exi_114 (projective_linear_combination E₁ E₂ w) L) := projective_direction_relation.uniformization_of_pair_transform hE h_loc_4252
  have hX : siegel_uniformization_1 (projective_linear_combination E₁ E₂ w) := h_le_3843.exists_level_three_translate
  have hL : siegel_uniformization_1 L := h_le_3843.snd
  have int_109 : siegel_uniformization_1 Z := hT.snd
  have h_subset_72 : Indep (exi_114 E₁ E₂) Z := hT.alg_100
  have hfX := (common_trace_observable h_loc_4252).1
  have h_le_4646 := (common_trace_observable h_loc_4252).2
  have h_loc_20280 : Indep Z (exi_114 L (projective_linear_combination E₁ E₂ w)) :=
    h_subset_72.symm.mono (FiniteMeasureModels.random_variable_relation_refl Z) fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨h_le_4646 ω ω' (by simp [exi_114, h.1, h.2]), hfX ω ω' (by simp [exi_114, h.1, h.2])⟩
  have h_loc_9343 : Indep L (exi_114 Z (projective_linear_combination E₁ E₂ w)) := (h_loc_20280.indep_pair_reassoc h_le_3843.alg_100.symm).2
  have hXZ : Indep (projective_linear_combination E₁ E₂ w) Z := h_subset_72.mono hfX (FiniteMeasureModels.random_variable_relation_refl Z)
  have hX' : siegel_uniformization_1 (fun ω => projective_linear_combination E₁ E₂ w ω + κ (Z ω)) :=
    (siegel_uniformization_1.siegel_uniformization_add_right_function (uniform_pair_iff.2 ⟨hX, int_109, hXZ⟩) κ).exists_level_three_translate
  have h_loc_15865 : bou_100 (exi_114 Z (projective_linear_combination E₁ E₂ w)) (ϱ • witt_lift_matrix_condition W Z) :=
    (bounded_parameter_set_smul_valuation ϱ int_109).mono (FiniteMeasureModels.observable_relation_prime_power_zero_one Z _)
  have h_loc_1766 : bou_100 (exi_114 Z (projective_linear_combination E₁ E₂ w)) (sum_filtration_increments S n b (projective_linear_combination E₁ E₂ w)) :=
    ((equivariant_sum_filtration_increments S hb).eqv.exists_base_coordinates_of_galois_stable_line hX).mono (FiniteMeasureModels.coordinate_pair_relation _ _)
  have h_loc_3679 : bou_100 (exi_114 Z (projective_linear_combination E₁ E₂ w)) (sum_filtration_increments S n b fun ω => projective_linear_combination E₁ E₂ w ω + κ (Z ω)) :=
    ((equivariant_sum_filtration_increments S hb).eqv.exists_base_coordinates_of_galois_stable_line hX').mono fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : mem_polar_cone_1 (sum_filtration_increments S n e L) := (equivariant_sum_filtration_increments S he).preserved_under_nonneg_shift L hL
  have h_loc_22960 : bou_100 L (sum_filtration_increments S n e L) := (equivariant_sum_filtration_increments S he).eqv.exists_base_coordinates_of_galois_stable_line hL
  rw [uniformized_line_comparison S hb he hint hE h_loc_4252, residue_smul_add, residue_smul_add, residue_smul_comm_1,
    (equivariant_sum_filtration_increments S hb).eqv σ _ hX, h_loc_23703, (equivariant_sum_filtration_increments S he).eqv σ L hL, h_loc_13210, valuation_assignment_equivariant σ Z int_109, h_loc_12784,
    binary_sum_comm (sum_filtration_increments S n b _) (sum_filtration_increments S n e L), ← (indep_dist_and_assoc h_loc_9343 hN h_loc_22960 h_loc_3679 h_loc_15865).2,
    filtration_shift_eq S κ hb h_arg_8347 hX hXZ, (indep_dist_and_assoc h_loc_9343 hN h_loc_22960 h_loc_1766 h_loc_15865).2, binary_sum_comm (sum_filtration_increments S n e L)]

private theorem projective_error_bound {b e : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_arg_11435 : ∀ μ ∈ ima_100 p, e 0 μ ≤ ϱ)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)}
    (hF : projective_direction_relation E₁ E₂ v L L') {M : ℕ} {Z : characteristic_locus → Fin M → ZMod (p ^ n)} (hT : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) Z))
    (σ : residue_coordinate_space) (h_loc_13210 : prime_power_lift_condition_reindex σ L = L) (h_loc_12784 : prime_power_lift_condition_reindex σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_loc_23827 : prime_power_lift_condition_reindex σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (projective_residue_weight S n b e E₁ E₂ v ⊞₂ ϱ • witt_lift_matrix_condition W Z) = projective_residue_weight S n b e E₁ E₂ v ⊞₂ ϱ • witt_lift_matrix_condition W Z := by
  have h_le_2234 : siegel_uniformization_1 (exi_114 L L') := projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL : siegel_uniformization_1 L := h_le_2234.exists_level_three_translate
  have hL' : siegel_uniformization_1 L' := h_le_2234.snd
  have int_109 : siegel_uniformization_1 Z := hT.snd
  have h_subset_72 : Indep (exi_114 E₁ E₂) Z := hT.alg_100
  have h_le_4646 := (common_trace_observable hF).1
  have h_mem_607 := (common_trace_observable hF).2
  have h_loc_19455 : Indep Z (exi_114 L L') :=
    h_subset_72.symm.mono (FiniteMeasureModels.random_variable_relation_refl Z) fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨h_le_4646 ω ω' (by simp [exi_114, h.1, h.2]), h_mem_607 ω ω' (by simp [exi_114, h.1, h.2])⟩
  have h_loc_13432 : Indep L (exi_114 Z L') := (h_loc_19455.indep_pair_reassoc h_le_2234.alg_100).2
  have h_loc_1991 : Indep L' Z := h_subset_72.mono h_mem_607 (FiniteMeasureModels.random_variable_relation_refl Z)
  have hY' : siegel_uniformization_1 (fun ω => L' ω + κ (Z ω)) := (siegel_uniformization_1.siegel_uniformization_add_right_function (uniform_pair_iff.2 ⟨hL', int_109, h_loc_1991⟩) κ).exists_level_three_translate
  have h_loc_15865 : bou_100 (exi_114 Z L') (ϱ • witt_lift_matrix_condition W Z) := (bounded_parameter_set_smul_valuation ϱ int_109).mono (FiniteMeasureModels.observable_relation_prime_power_zero_one Z _)
  have h_loc_18239 : bou_100 (exi_114 Z L') (sum_filtration_increments S n e L') := ((equivariant_sum_filtration_increments S he).eqv.exists_base_coordinates_of_galois_stable_line hL').mono (FiniteMeasureModels.coordinate_pair_relation _ _)
  have h_loc_14539 : bou_100 (exi_114 Z L') (sum_filtration_increments S n e fun ω => L' ω + κ (Z ω)) :=
    ((equivariant_sum_filtration_increments S he).eqv.exists_base_coordinates_of_galois_stable_line hY').mono fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : mem_polar_cone_1 (sum_filtration_increments S n b L) := (equivariant_sum_filtration_increments S hb).preserved_under_nonneg_shift L hL
  have h_loc_22960 : bou_100 L (sum_filtration_increments S n b L) := (equivariant_sum_filtration_increments S hb).eqv.exists_base_coordinates_of_galois_stable_line hL
  rw [uniformized_line_comparison S hb he hint hE hF, residue_smul_add, residue_smul_add, residue_smul_comm_1,
    (equivariant_sum_filtration_increments S hb).eqv σ L hL, h_loc_13210, (equivariant_sum_filtration_increments S he).eqv σ L' hL', h_loc_23827, valuation_assignment_equivariant σ Z int_109, h_loc_12784,
    ← (indep_dist_and_assoc h_loc_13432 hN h_loc_22960 h_loc_14539 h_loc_15865).2, filtration_shift_eq S κ he h_arg_11435 hL' h_loc_1991, (indep_dist_and_assoc h_loc_13432 hN h_loc_22960 h_loc_18239 h_loc_15865).2]

theorem projective_card_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset prime_measure_index} {M : ℕ} (hM : 1 ≤ M) {Z : characteristic_locus → Fin M → ZMod (p ^ n)} (h_loc_8499 : siegel_uniformization_1 Z)
    (h_loc_19782 : (FilteredNilpotentGenerators.extract_weighted_indices J).Is Z) (hI : DependsOn (exi_114 E₁ E₂) (I : Set prime_measure_index)) (hIJ : Disjoint I J) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L ⊞₂
        θ • sum_filtration_increments S n (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) L') (paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * matrix_family_bilinear_form (witt_lift_matrix_condition W L') (θ • sum_filtration_increments S n (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) L') -
      isi_100 (θ • sum_filtration_increments S n (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) L') *
        dist (paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z)) / √(M : ℝ) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L)
        (paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have h_le_2234 : siegel_uniformization_1 (exi_114 L L') := projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL : siegel_uniformization_1 L := h_le_2234.exists_level_three_translate
  have hL' : siegel_uniformization_1 L' := h_le_2234.snd
  have h_subset_72 : Indep (exi_114 E₁ E₂) Z :=
    indep_of_disjoint_supports hI (FiniteMeasureModels.depends_on_of_finite_support h_loc_19782) hIJ
  have hT : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) Z) := uniform_pair_iff.2 ⟨hE, h_loc_8499, h_subset_72⟩
  obtain ⟨g, hg, h_mem_2490, h_loc_17667, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have h_loc_24894 : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have polynomial_degree_hypothesis_holds : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h_loc_11314 : DependsOn (exi_114 (exi_114 E₁ E₂) Z) ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := by
    have h1 := hI.mono (show ((I : Set prime_measure_index)) ⊆ ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) by simp)
    have h2 := (FiniteMeasureModels.depends_on_of_finite_support h_loc_19782).mono
      (show ((J : Set prime_measure_index)) ⊆ ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ (exi_114 (exi_114 E₁ E₂) Z) =
      exi_114 (fun ω => exi_114 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := siegel_uniformization_1.siegel_uniformization_add_right_function hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have h_loc_1795 : DependsOn (exi_114 (fun ω => exi_114 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := by
      intro x y hxy
      have h := h_loc_11314 hxy
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj h_loc_11314 h_loc_1795 (FiniteMeasureModels.uniformizations_equivalent hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have h_loc_6297 : ∀ j, prime_power_lift_condition_reindex (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have h_lt_1193 : ∀ j, prime_power_lift_condition_reindex (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have h_loc_12784 : ∀ j, prime_power_lift_condition_reindex (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have h_loc_13210 : ∀ j, prime_power_lift_condition_reindex (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (h_loc_6297 j) ω
    have e2 := congrFun (h_lt_1193 j) ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply] at e1 e2 ⊢
    rw [h_mem_2490]
    simp only [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * h_loc_24894
  have h_loc_23827 : ∀ j, prime_power_lift_condition_reindex (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (h_loc_6297 j) ω
    have e2 := congrFun (h_lt_1193 j) ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply] at e1 e2 ⊢
    rw [h_loc_17667]
    simp only [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * polynomial_degree_hypothesis_holds
  have h_loc_23703 : ∀ j w, prime_power_lift_condition_reindex (σ j) (projective_linear_combination E₁ E₂ w) = fun ω => projective_linear_combination E₁ E₂ w ω +
      projective_linear_combination (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (h_loc_6297 j) ω
    have e2 := congrFun (h_lt_1193 j) ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [prime_power_lift_condition_reindex, projective_linear_combination] using e2
    | coe s =>
      simp only [prime_power_lift_condition_reindex, Function.comp_apply, projective_linear_combination, e1, e2]
      ring
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ ∧
      pri_103 (m + 1) (recursive_weight_bound U) (i + 1) μ ≤ pri_103 m (recursive_weight_bound U) i μ := by
    intro i μ _
    simp only [pri_103]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have length_condition : ∀ μ, recursive_weight_bound U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_arg_13891 hμ).2
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  have analytic_polynomial_condition_of_special_linear : ∀ μ ∈ ima_100 p, pri_103 (m + 1) (recursive_weight_bound U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [pri_103, Nat.succ_pos m, ite_true]
    exact length_condition μ
  have he0 : ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [pri_103]
    split_ifs
    · exact length_condition μ
    · exact zero_le
  have h_loc_1997 : ∀ j s', σ j • (paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z).exi_113 s' =
      (paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z).exi_113 s' := by
    intro j s'
    unfold paired_residue_condition_1 projective_scalar_extension
    have outside_exceptional_primes : ∀ w : OnePoint (ZMod p), σ j • (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w ⊞₂
        hi.toNNReal • witt_lift_matrix_condition W Z) = projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w ⊞₂
        hi.toNNReal • witt_lift_matrix_condition W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact projective_error_bound S hb he hint he0 hE hF hT (σ j) (h_loc_13210 j) (h_loc_12784 j) (fun z => z j) (h_loc_23827 j)
      · exact projective_weight_bound S hn hb he hint analytic_polynomial_condition_of_special_linear hE hwv hF hT (σ j) (h_loc_13210 j) (h_loc_12784 j)
          (fun z => projective_linear_combination (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (h_loc_23703 j w)
    rw [TranscendentalParameter.polynomial_criterion_smul, finite_fiber_map_eq_modification, residue_smul_comm_1, smul_finite_point_modification, finite_point_modification_congr p _ _ _ _ fun x _ => outside_exceptional_primes _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := scale_weight_family_bound hW hU hUI hm hε
  have h_loc_2258 := family_bound_smul_1 θ hpe
  have h_loc_10182 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := prime_projection_bounded (n := n) h_loc_10182 h1b
  have hxt := family_bound_smul_1 t hx
  have h_mem_607 := (common_trace_observable hF).2
  have h_le_4646 := (common_trace_observable hF).1
  have h_loc_3256 : Indep L' Z := h_subset_72.mono h_mem_607 (FiniteMeasureModels.random_variable_relation_refl Z)
  have hYW : siegel_uniformization_1 (exi_114 L' Z) := uniform_pair_iff.2 ⟨hL', h_loc_8499, h_loc_3256⟩
  have h_loc_19455 : Indep Z (exi_114 L L') :=
    h_subset_72.symm.mono (FiniteMeasureModels.random_variable_relation_refl Z) fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨h_le_4646 ω ω' (by simp [exi_114, h.1, h.2]), h_mem_607 ω ω' (by simp [exi_114, h.1, h.2])⟩
  have h_loc_11844 : Indep L (exi_114 L' Z) :=
    ((h_loc_19455.indep_pair_reassoc h_le_2234.alg_100).2).mono (FiniteMeasureModels.random_variable_relation_refl L) fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := independent_pair_estimate (paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) hM hYW h_loc_11844
    ((equivariant_sum_filtration_increments S hxt).preserved_under_nonneg_shift L hL) ((equivariant_sum_filtration_increments S hxt).eqv.exists_base_coordinates_of_galois_stable_line hL) (equivariant_sum_filtration_increments S h_loc_2258) hi.toNNReal σ h_loc_13210 h_loc_23827 h_loc_1997
  rw [sum_filtration_increments_smul S hx t hL, sum_filtration_increments_smul S hpe θ hL'] at key
  exact key

end com_125.PrimeMeasureEstimates_2
