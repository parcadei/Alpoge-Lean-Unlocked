module

public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem uniform_comp_bijective [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    siegel_uniformization_1 (f ∘ E) :=
  h.comp (uniform_fibers_of_equiv (Equiv.ofBijective f hf))
theorem observable_relation_comp_1 (Z : characteristic_locus → Γ) (f : Γ → Δ) : observable_relation (f ∘ Z) Z :=
  FiniteMeasureModels.observable_relation_comp_1 Z f
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') :=
  FiniteMeasureModels.observable_relation_prime_power_zero_one Z Z'
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') :=
  FiniteMeasureModels.coordinate_pair_relation Z Z'
theorem is_comp_injective {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [FilteredNilpotentGenerators.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem filtered_generator_of_observable_relation {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : B.Is Z) (h' : observable_relation Z' Z) :
    B.filtered_generator_condition_1 Z' := by
  rw [FilteredNilpotentGenerators.filtered_generator_condition_1, ← h]
  exact ker_le_of_observable_relation h'
theorem evaluation_of_bounded_parameters {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) {y : W.M.F} (hy : bou_100 Z y) : B.power_series_evaluation_condition y :=
  hy.on h.ge
structure GeneralPosition_1 [Fintype Γ] (I : Finset prime_measure_index) (e : characteristic_locus → Γ) : Prop where
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 e
  is : (FilteredNilpotentGenerators.extract_weighted_indices I).Is e

namespace GeneralPosition_1
variable [Fintype Γ] [Fintype Δ] {I J : Finset prime_measure_index} {e : characteristic_locus → Γ} {w : characteristic_locus → Δ}
theorem exists_polynomial_relation_of_finrank_lt (h : GeneralPosition_1 I e) : DependsOn e (I : Set prime_measure_index) :=
  FiniteMeasureModels.depends_on_of_finite_support h.is
theorem alg_100 (h : GeneralPosition_1 I e) (h' : GeneralPosition_1 J w) (hd : Disjoint I J) : Indep e w :=
  indep_of_disjoint_supports h.exists_polynomial_relation_of_finrank_lt h'.exists_polynomial_relation_of_finrank_lt hd
theorem exi_114 (h : GeneralPosition_1 I e) (h' : GeneralPosition_1 J w) (hd : Disjoint I J) : GeneralPosition_1 (I ∪ J) (exi_114 e w) :=
  ⟨uniform_pair_iff.2 ⟨h.eventually_norm_sub_fderiv_le_second_variable, h'.eventually_norm_sub_fderiv_le_second_variable, h.alg_100 h' hd⟩, by
    rw [FiniteMeasureModels.is_iff_ker_eq, ker_pair_eq_inf, FiniteMeasureModels.is_iff_ker_eq.1 h.is,
      FiniteMeasureModels.is_iff_ker_eq.1 h'.is, integral_bound_meet]⟩
theorem bijective_smul_differential_pow (h : GeneralPosition_1 I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition_1 I (f ∘ e) :=
  ⟨uniform_comp_bijective h.eventually_norm_sub_fderiv_le_second_variable hf, is_comp_injective h.is hf.injective⟩
theorem supported_on_of_depends_on (h : GeneralPosition_1 I e) {y : W.M.F} (hy : bou_100 e y) : supported_on_variables I y :=
  hy.supported_on_of_depends_on h.exists_polynomial_relation_of_finrank_lt
theorem finite_coordinate_union_eq (h' : GeneralPosition_1 J w) (hd : Disjoint I J) : finite_coordinate_element W I = witt_lift_matrix_condition W w ⊞₂ finite_coordinate_element W (I ∪ J) := by
  rw [Ari_102.PrimeLocalAnalysis.finite_coordinate_union_eq hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [FiniteMeasureModels.is_iff_ker_eq.1 h'.is]
  rfl
end GeneralPosition_1

private theorem filtered_generators_of_fixed {S : Finset prime_measure_index} {z : characteristic_locus → Γ} (hz : (FilteredNilpotentGenerators.extract_weighted_indices S).Is z) {g : residue_coordinate_space}
    (hg : prime_power_lift_condition_reindex g z = z) : (FilteredNilpotentGenerators.mk g S).Is z := by
  show Setoid.ker z = RelationTerm.move g.1 (exists_integral_tuple_of_valuation_bound S)
  rw [← FiniteMeasureModels.is_iff_ker_eq.1 hz, ← ker_reindex_eq_move, hg]

private theorem reindex_coordinate_pair [Fintype Δ] {S₁ S₂ S : Finset prime_measure_index} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : residue_coordinate_space} (hg : Renaming g.1 S) {z : characteristic_locus → Δ} (hz : GeneralPosition_1 S₂ z) :
    (FilteredNilpotentGenerators.mk g S₁).exi_106 W = witt_lift_matrix_condition W (prime_power_lift_condition_reindex g z) ⊞₂ finite_coordinate_element W S := by
  have hn : g • finite_coordinate_element W S = finite_coordinate_element W S :=
    (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨g, S⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices S) hg.move_prefix_image.2).trans (one_smul _ _)
  show g • finite_coordinate_element W S₁ = _
  rw [hz.finite_coordinate_union_eq hd, hS, smul_box_add, smul_local_observable g hz.eventually_norm_sub_fderiv_le_second_variable.1, hn]

private theorem exists_chart_for_parameter_fiber [Fintype Δ] {S : Finset prime_measure_index} {Z : characteristic_locus → Δ} (h : GeneralPosition_1 S Z) (F : Δ ≃ Δ) :
    ∃ g : residue_coordinate_space, Renaming g.1 S ∧ prime_power_lift_condition_reindex g Z = F ∘ Z :=
  PrimeLocalAnalysis.conj h.exists_polynomial_relation_of_finrank_lt (FiniteMeasureModels.depends_on_of_observable h.exists_polynomial_relation_of_finrank_lt (FiniteMeasureModels.observable_relation_comp_1 Z F))
    (FiniteMeasureModels.uniformizations_equivalent h.eventually_norm_sub_fderiv_le_second_variable (h.eventually_norm_sub_fderiv_le_second_variable.comp (uniform_fibers_of_equiv F)))

variable [W.IsDense]

theorem trace_bound_combination {B : FilteredNilpotentGenerators} {z : characteristic_locus → Γ} {z' : characteristic_locus → Δ} (h : Indep z z') (hz : B.filtered_generator_condition_1 z)
    (hz' : B.filtered_generator_condition_1 z') :
    witt_lift_matrix_condition W z ⊞₂ (witt_lift_matrix_condition W z' ⊞₂ B.exi_106 W) = witt_lift_matrix_condition W (exi_114 z z') ⊞₂ B.exi_106 W := by
  rw [(independent_sum_and_orthogonality h).1, MetricCone.HomogeneousEliminationData.indep_pair_reassoc (boundary_add_top_eq_zero B) (elimination_of_disjoint ((bounded_parameter_set_of_loc h.1).on hz)).symm
    (elimination_of_disjoint ((bounded_parameter_set_of_loc h.2.1).on hz')).symm]
theorem scaled_add_assoc {B : FilteredNilpotentGenerators} {x y : W.M.F} (hx : B.power_series_evaluation_condition x) (hy : B.power_series_evaluation_condition y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.exi_106 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.exi_106 W := by
  rw [smul_metric_cone_box]
  exact (MetricCone.HomogeneousEliminationData.indep_pair_reassoc (MetricCone.compatible_pair_smul_1 (boundary_add_top_eq_zero B) θ) ((elimination_of_disjoint hx).symm.bilinear_rat_smul_left θ)
    (((elimination_of_disjoint hy).symm.smul θ).bilinear_rat_smul_left θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure EquivariantFiltrationPair (θ : ℝ≥0) (M P : (characteristic_locus → Γ) → W.M.F) : Prop where
  valuation_prime_pow_mul_le : EquivariantFiltrationAssignment M
  prime_measure_cutoff : EquivariantFiltrationAssignment P
  sum : ∀ e, siegel_uniformization_1 e → P e ⊞₂ M e = θ • witt_lift_matrix_condition W e
  le : Le M fun e => θ • witt_lift_matrix_condition W e
  neg : ∀ e, siegel_uniformization_1 e → M (fun ω => -e ω) = M e

def finite_measure_expression (W : NormalizedMeasureAction K) (I : Finset prime_measure_index) (e w : characteristic_locus → Γ) : W.M.F :=
  witt_lift_matrix_condition W (fun ω => e ω + w ω) ⊞₂ finite_coordinate_element W I

variable {θ : ℝ≥0} {M P : (characteristic_locus → Γ) → W.M.F} {I J J' : Finset prime_measure_index} {e w w' : characteristic_locus → Γ}

omit [W.IsDense] in
private theorem supported_on_union_add (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    supported_on_variables (I ∪ J) (witt_lift_matrix_condition W fun ω => e ω + w ω) :=
  have f := FiniteMeasureModels.observable_relation_comp_1 (exi_114 e w) fun p : Γ × Γ => p.1 + p.2
  (he.exi_114 hw hd).supported_on_of_depends_on ((bounded_parameter_set_of_loc ((he.exi_114 hw hd).eventually_norm_sub_fderiv_le_second_variable.1.smooth_curve_pair_function f)).mono f)

private theorem reindex_add_error (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hw' : GeneralPosition_1 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (blo_104 : Disjoint J J') {g : residue_coordinate_space} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : prime_power_lift_condition_reindex g e = fun ω => e ω + w ω + w' ω) (h_loc_11595 : prime_power_lift_condition_reindex g w' = w') :
    (FilteredNilpotentGenerators.mk g J).exi_106 W = finite_measure_expression W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', blo_104⟩
  rw [reindex_coordinate_pair (Finset.disjoint_union_right.2 ⟨hd.symm, blo_104⟩) (by ext; simp; tauto) hg
    (he.exi_114 hw' hd')]
  show witt_lift_matrix_condition W (exi_114 (prime_power_lift_condition_reindex g e) (prime_power_lift_condition_reindex g w')) ⊞₂ _ = _
  rw [ge, h_loc_11595, finite_measure_expression, GeneralPosition_1.finite_coordinate_union_eq hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_symm (finite_coordinate_compatible_pair _))
      (elimination_data_of_compatible_pair (finite_coordinate_compatible_pair _) ((supported_on_union_add he hw hd).mono ?_).the_104).symm
      (elimination_data_of_compatible_pair (finite_coordinate_compatible_pair _) ((hw'.supported_on_of_depends_on (bounded_parameter_set_of_loc hw'.eventually_norm_sub_fderiv_le_second_variable.1)).mono ?_).the_104).symm,
    ← (independent_sum_and_orthogonality (((he.exi_114 hw hd).alg_100 hw' h₂).mono
      (FiniteMeasureModels.observable_relation_comp_1 _ fun p : Γ × Γ => p.1 + p.2) (FiniteMeasureModels.random_variable_relation_refl _))).1]
  · congr 1
    exact valuation_matrix_eq_of_same_fibers (FiniteMeasureModels.observable_relation_comp_1 (exi_114 _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [exi_114, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem exists_bound_union (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    ∃ B : FilteredNilpotentGenerators, B.Is e ∧ B.exi_106 W = finite_measure_expression W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := exists_chart_for_parameter_fiber (he.exi_114 hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, filtered_generators_of_fixed he.is (congrArg (Prod.fst ∘ ·) h),
    (reindex_coordinate_pair hd rfl hg hw).trans
      (congrArg (witt_lift_matrix_condition W · ⊞₂ finite_coordinate_element W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem measure_union_of_general_position (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    (∃ B : FilteredNilpotentGenerators, B.Is e ∧ B.exi_106 W = finite_measure_expression W (I ∪ J) e w) ∧
      ∃ B : FilteredNilpotentGenerators, B.Is w ∧ B.exi_106 W = finite_measure_expression W (I ∪ J) e w := by
  refine ⟨exists_bound_union he hw hd, ?_⟩
  simpa only [finite_measure_expression, add_comm (w _), Finset.union_comm J I] using exists_bound_union (W := W) hw he hd.symm
omit [W.IsDense] in
theorem supported_on_union_of_general_position (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    supported_on_variables (I ∪ J) (finite_measure_expression W (I ∪ J) e w) :=
  (supported_box_cone_and_closed (I ∪ J)).1.box _ (supported_on_union_add he hw hd) _ (supported_of_finite_filtration (configuration_space.finite_filtration_of_relation le_top))
theorem EquivariantFiltrationPair.swap (h : EquivariantFiltrationPair θ M P) (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • finite_measure_expression W (I ∪ J) e w = M w ⊞₂ θ • finite_measure_expression W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.exi_114 hw hd).eventually_norm_sub_fderiv_le_second_variable.comp
    (uniform_fibers_of_equiv (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.eventually_norm_sub_fderiv_le_second_variable] at k
  unfold finite_measure_expression
  rw [← extract_coordinates_eq, scaled_add_assoc
    (eval_condition_iff_supported.2 ((he.supported_on_of_depends_on (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line he.eventually_norm_sub_fderiv_le_second_variable)).mono Finset.subset_union_left))
    (eval_condition_iff_supported.2 (supported_on_union_add he hw hd)), scaled_add_assoc
    (eval_condition_iff_supported.2 ((hw.supported_on_of_depends_on (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line hw.eventually_norm_sub_fderiv_le_second_variable)).mono Finset.subset_union_right))
    (eval_condition_iff_supported.2 (supported_on_union_add he hw hd)), ← k]
theorem EquivariantFiltrationPair.adj_100 (h : EquivariantFiltrationPair θ M P) (hw : siegel_uniformization_1 w) {B : FilteredNilpotentGenerators} (hB : B.Is w) :
    (M w ⊞₂ θ • B.exi_106 W) ⊞₂ P w = 0 ∧ mem_polar_cone_1 (M w ⊞₂ θ • B.exi_106 W) ∧ B.power_series_evaluation_condition (M w ⊞₂ θ • B.exi_106 W) := by
  have pri_108 := MetricCone.compatible_pair_smul_1 (boundary_add_top_eq_zero (W := W) B) θ
  have map_matrix_mul_compat := (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.exi_106 W) ⊞₂ P w = 0 := by
    rw [binary_sum_comm _ (P w), ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc pri_108
      ((elimination_of_disjoint ((h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line hw).on hB.ge)).symm.bilinear_rat_smul_left θ) ((elimination_of_disjoint map_matrix_mul_compat).symm.bilinear_rat_smul_left θ),
      h.sum w hw, ← hB.top (W := W), binary_sum_comm, pri_108]
  refine ⟨h₀, fun p hp => ?_,
    (box_cone_and_is_closed B).1.box _ map_matrix_mul_compat _ ((box_cone_and_is_closed B).1.smul θ _ (FilteredNilpotentGenerators.power_series_evaluation_conditions B).2)⟩
  simpa [h₀, matrix_family_pairing_comm p, (h.prime_measure_cutoff.preserved_under_nonneg_shift w hw).bilinear_form_eq_zero_of_polar ((h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line hw).parameter_condition_of_loc hw.1) hp] using
    pairing_box_add_of_opposite p (M w ⊞₂ θ • B.exi_106 W) (P w)
theorem EquivariantFiltrationPair.ske_100 (h : EquivariantFiltrationPair θ M P) (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hw' : GeneralPosition_1 J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (blo_104 : Disjoint J J') :
    matrix_family_bilinear_form (M e ⊞₂ θ • finite_measure_expression W (I ∪ J') e w') (M e ⊞₂ θ • finite_measure_expression W (I ∪ J) e w) = 0 ∧
      matrix_family_bilinear_form (M e ⊞₂ θ • finite_measure_expression W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := exists_chart_for_parameter_fiber ((hw.exi_114 hw' blo_104).exi_114 he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : prime_power_lift_condition_reindex g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have exists_simultaneous_valuation_decomposition : prime_power_lift_condition_reindex g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have h_loc_11595 : prime_power_lift_condition_reindex g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← reindex_add_error he hw hw' hd hd' blo_104 hg ge h_loc_11595,
    ← reindex_add_error he hw' hw hd' hd blo_104.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) exists_simultaneous_valuation_decomposition]
  have o := h.adj_100 hw.eventually_norm_sub_fderiv_le_second_variable (filtered_generators_of_fixed hw.is exists_simultaneous_valuation_decomposition)
  have o' := h.adj_100 hw'.eventually_norm_sub_fderiv_le_second_variable (filtered_generators_of_fixed hw'.is h_loc_11595)
  have sp := (adjoint_spectral_condition_of_disjoint g blo_104).symm
  exact ⟨bilinear_form_eq_zero_of_polar_1 o'.2.1 o'.2.2 (sp.uniform_criterion_of_series_eval o.2.2),
    bilinear_form_eq_zero_of_polar_1 o'.2.1 o'.2.2 (sp.uniform_criterion_of_series_eval ((h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line hw.eventually_norm_sub_fderiv_le_second_variable).on (filtered_generators_of_fixed hw.is exists_simultaneous_valuation_decomposition).ge))⟩
theorem EquivariantFiltrationPair.disjoint_average_norm_dist_bounds (h : EquivariantFiltrationPair θ M P) (he : GeneralPosition_1 I e) {J : ℕ → Finset prime_measure_index} {w : ℕ → characteristic_locus → Γ}
    (hw : ∀ i, GeneralPosition_1 (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (blo_104 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : bou_100 e ξ) (hip : θ * matrix_family_bilinear_form ξ (witt_lift_matrix_condition W e) ≤ matrix_family_bilinear_form ξ (M e)) (n : ℕ) :
    isi_100 (disjoint_average_norm_dist_bounds (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) n) ^ 2 ≤
            isi_100 ξ ^ 2 + isi_100 (P e) ^ 2 / (n + 1) ∧
      dist (disjoint_average_norm_dist_bounds (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        isi_100 (P e) ^ 2 / (n + 1) := by
  have h_loc_8599 : ∀ i, (M e ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (measure_union_of_general_position (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.adj_100 (hw i).eventually_norm_sub_fderiv_le_second_variable hB).1
  have hP : ∀ i, matrix_family_bilinear_form ξ (P (w i)) = 0 := fun i => (matrix_family_pairing_comm _ _).trans (bilinear_form_eq_zero_of_indep
    (he.alg_100 (hw i) (hd i)).symm (h.prime_measure_cutoff.preserved_under_nonneg_shift _ (hw i).eventually_norm_sub_fderiv_le_second_variable) (h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line (hw i).eventually_norm_sub_fderiv_le_second_variable) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) ∧
        0 ≤ matrix_family_bilinear_form ξ (M e ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (measure_union_of_general_position (W := W) he (hw i) (hd i)).1
    have pri_108 := MetricCone.compatible_pair_smul_1 (boundary_add_top_eq_zero (W := W) B) θ
    have h_loc_13856 := (elimination_of_disjoint (hξ.on hB.ge)).symm.bilinear_rat_smul_left θ
    have pM := (elimination_of_disjoint ((h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line he.eventually_norm_sub_fderiv_le_second_variable).on hB.ge)).symm.bilinear_rat_smul_left θ
    have e₁ := h_loc_13856.symm
    rw [MetricCone.HomogeneousEliminationData, matrix_family_bilinear_form_smul_right, hB.top] at e₁
    rw [← hn, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite pri_108 pM h_loc_13856]
    exact ⟨MetricCone.HomogeneousEliminationData.indep_pair_reassoc pri_108 h_loc_13856 pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine orthogonal_family_estimate (P := fun i => P (w i)) h_loc_8599 (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' eva_108 => h.ske_100 he (hw i) (hw i') (hd i) (hd i') (blo_104 i i' (Ne.symm eva_108)))
    (fun i => ?_) n
  · have h₁ := pairing_box_add_of_opposite ξ (M e ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) (P (w i))
    rw [h_loc_8599 i, hP i, bilinear_form_zero_right] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.eventually_norm_sub_fderiv_le_second_variable.1 (hw i).eventually_norm_sub_fderiv_le_second_variable.1
      (FiniteMeasureModels.uniformizations_equivalent he.eventually_norm_sub_fderiv_le_second_variable (hw i).eventually_norm_sub_fderiv_le_second_variable)
    rw [← (MetricCone.norm_pairing_dist_of_sum_eq_zero (h_loc_8599 i)).1, ← hg, ← h.prime_measure_cutoff.eqv g e he.eventually_norm_sub_fderiv_le_second_variable, isi_100, isi_100,
      ← dist_smul g (P e) 0, pri_109]
end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
