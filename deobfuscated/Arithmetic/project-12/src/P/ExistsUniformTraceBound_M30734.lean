module

public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem uniform_comp_bijective [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) {f : Γ → Δ} (hf : Function.Bijective f) :
    siegel_uniformization_1 (f ∘ E) := h.comp (uniform_fibers_of_equiv (Equiv.ofBijective f hf))
theorem observable_relation_comp_1 (Z : characteristic_locus → Γ) (f : Γ → Δ) : observable_relation (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem is_comp_injective {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [FilteredNilpotentGenerators.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem filtered_generator_of_observable_relation {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : B.Is Z) (h' : observable_relation Z' Z) : B.filtered_generator_condition_1 Z' := by
  rw [FilteredNilpotentGenerators.filtered_generator_condition_1, ← h]
  exact fun a b e => h' a b e
theorem evaluation_of_bounded_parameters {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) {y : W.M.F} (hy : bou_100 Z y) : B.power_series_evaluation_condition y :=
  hy.on (filtered_generator_of_observable_relation h fun _ _ e => e)

structure GeneralPosition_1 [Fintype Γ] (I : Finset prime_measure_index) (e : characteristic_locus → Γ) : Prop where
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 e
  is : (FilteredNilpotentGenerators.extract_weighted_indices I).Is e

namespace GeneralPosition_1
variable [Fintype Γ] [Fintype Δ] {I J : Finset prime_measure_index} {e : characteristic_locus → Γ} {w : characteristic_locus → Δ}
theorem exists_polynomial_relation_of_finrank_lt (h : GeneralPosition_1 I e) : DependsOn e (I : Set prime_measure_index) := depends_on_iff_kernel_condition.2 h.is.ge
theorem alg_100 (h : GeneralPosition_1 I e) (h' : GeneralPosition_1 J w) (hd : Disjoint I J) : Indep e w := indep_of_disjoint_supports h.exists_polynomial_relation_of_finrank_lt h'.exists_polynomial_relation_of_finrank_lt hd
theorem exi_114 (h : GeneralPosition_1 I e) (h' : GeneralPosition_1 J w) (hd : Disjoint I J) : GeneralPosition_1 (I ∪ J) (exi_114 e w) :=
  ⟨uniform_pair_iff.2 ⟨h.eventually_norm_sub_fderiv_le_second_variable, h'.eventually_norm_sub_fderiv_le_second_variable, h.alg_100 h' hd⟩, by
    rw [FilteredNilpotentGenerators.Is, ker_pair_eq_inf, h.is, h'.is]; exact (integral_bound_meet I J).symm⟩
theorem bijective_smul_differential_pow (h : GeneralPosition_1 I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition_1 I (f ∘ e) :=
  ⟨uniform_comp_bijective h.eventually_norm_sub_fderiv_le_second_variable hf, is_comp_injective h.is hf.1⟩
theorem supported_on_of_depends_on (h : GeneralPosition_1 I e) {y : W.M.F} (hy : bou_100 e y) : supported_on_variables I y := hy.supported_on_of_depends_on h.exists_polynomial_relation_of_finrank_lt
theorem finite_coordinate_union_eq (h' : GeneralPosition_1 J w) (hd : Disjoint I J) : finite_coordinate_element W I = witt_lift_matrix_condition W w ⊞₂ finite_coordinate_element W (I ∪ J) := by
  have := (adjoint_spectral_condition_of_disjoint 1 hd).level_seven_fiber_relations (W := W) |>.2.2
  rwa [← FilteredNilpotentGenerators.extract_weighted_indices, ← FilteredNilpotentGenerators.extract_weighted_indices, ← FilteredNilpotentGenerators.extract_weighted_indices, extract_coordinates_eq, extract_coordinates_eq, h'.is.top] at this
end GeneralPosition_1

variable [W.IsDense]
theorem trace_bound_combination {B : FilteredNilpotentGenerators} {z : characteristic_locus → Γ} {z' : characteristic_locus → Δ} (h : Indep z z') (hz : B.filtered_generator_condition_1 z) (hz' : B.filtered_generator_condition_1 z') :
    witt_lift_matrix_condition W z ⊞₂ (witt_lift_matrix_condition W z' ⊞₂ B.exi_106 W) = witt_lift_matrix_condition W (exi_114 z z') ⊞₂ B.exi_106 W := by
  rw [(independent_sum_and_orthogonality h).1, MetricCone.HomogeneousEliminationData.indep_pair_reassoc (boundary_add_top_eq_zero B) (elimination_of_disjoint ((bounded_parameter_set_of_loc h.1).on hz)).symm
    (elimination_of_disjoint ((bounded_parameter_set_of_loc h.2.1).on hz')).symm]

theorem scaled_add_assoc {B : FilteredNilpotentGenerators} {x y : W.M.F} (hx : B.power_series_evaluation_condition x) (hy : B.power_series_evaluation_condition y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.exi_106 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.exi_106 W := by
  rw [smul_metric_cone_box, MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 (boundary_add_top_eq_zero B) θ) ((elimination_of_disjoint hx).symm.bilinear_rat_smul_left θ)
    ((elimination_of_disjoint ((box_cone_and_is_closed B).1.smul θ _ hy)).symm.bilinear_rat_smul_left θ)]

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
theorem measure_union_of_general_position (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    (∃ B : FilteredNilpotentGenerators, B.Is e ∧ B.exi_106 W = finite_measure_expression W (I ∪ J) e w) ∧ ∃ B : FilteredNilpotentGenerators, B.Is w ∧ B.exi_106 W = finite_measure_expression W (I ∪ J) e w := by
  have g₁ := (he.exi_114 hw hd).bijective_smul_differential_pow (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.exi_114 hw hd).bijective_smul_differential_pow (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := FilteredNilpotentGenerators.exists_uniform_indep_residue_pair (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := FilteredNilpotentGenerators.exists_uniform_indep_residue_pair (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.eventually_norm_sub_fderiv_le_second_variable
  exact ⟨⟨B₁, b₁, by rw [s.level_seven_fiber_relations.2.2, b₂.top, extract_coordinates_eq, finite_measure_expression]⟩, B₃, b₃, by
    rw [s'.level_seven_fiber_relations.2.2, b₄.top, extract_coordinates_eq, finite_measure_expression]⟩

omit [W.IsDense] in
theorem supported_on_union_of_general_position (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    supported_on_variables (I ∪ J) (finite_measure_expression W (I ∪ J) e w) := by
  have g := he.exi_114 hw hd
  have f : observable_relation (fun ω => e ω + w ω) (exi_114 e w) := observable_relation_comp_1 (exi_114 e w) fun x => x.1 + x.2
  refine (supported_box_cone_and_closed _).1.box _ (g.supported_on_of_depends_on ((bounded_parameter_set_of_loc (g.eventually_norm_sub_fderiv_le_second_variable.1.smooth_curve_pair_function f)).mono f)) _ ?_
  rw [← extract_coordinates_eq]
  exact eval_condition_iff_supported.1 (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2

theorem EquivariantFiltrationPair.swap (h : EquivariantFiltrationPair θ M P) (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • finite_measure_expression W (I ∪ J) e w = M w ⊞₂ θ • finite_measure_expression W (I ∪ J) e w := by
  have g := he.exi_114 hw hd
  have f : observable_relation (fun ω => e ω + w ω) (exi_114 e w) := observable_relation_comp_1 (exi_114 e w) fun x => x.1 + x.2
  have u := uniform_pair_iff.1 (uniform_comp_bijective g.eventually_norm_sub_fderiv_le_second_variable (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    siegel_uniformization_1 (exi_114 (fun ω => -w ω) fun ω => e ω + w ω))
  have inu_100 := independent_shift_identity h.valuation_prime_pow_mul_le.eqv h.le u.1 u.2.2 id
  have on := evaluation_of_bounded_parameters g.is ((bounded_parameter_set_of_loc (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at inu_100
  rw [finite_measure_expression, ← extract_coordinates_eq, scaled_add_assoc (evaluation_of_bounded_parameters g.is ((h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line he.eventually_norm_sub_fderiv_le_second_variable).mono (observable_relation_prime_power_zero_one e w))) on,
    scaled_add_assoc (evaluation_of_bounded_parameters g.is ((h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line hw.eventually_norm_sub_fderiv_le_second_variable).mono (coordinate_pair_relation e w))) on, ← h.neg w hw.eventually_norm_sub_fderiv_le_second_variable, ← inu_100]

theorem EquivariantFiltrationPair.adj_100 (h : EquivariantFiltrationPair θ M P) (hw : siegel_uniformization_1 w) {B : FilteredNilpotentGenerators} (hB : B.Is w) :
    (M w ⊞₂ θ • B.exi_106 W) ⊞₂ P w = 0 ∧ mem_polar_cone_1 (M w ⊞₂ θ • B.exi_106 W) ∧ B.power_series_evaluation_condition (M w ⊞₂ θ • B.exi_106 W) := by
  have h_loc_14723 := evaluation_of_bounded_parameters hB (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line hw)
  have h_loc_7324 := evaluation_of_bounded_parameters hB (h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line hw)
  refine ⟨?_, (polar_cone_add_smul_pair B.adj_100 ⟨B.preserved_under_nonneg_shift.1, B.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩ ⟨B.preserved_under_nonneg_shift.2, B.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩ (h.valuation_prime_pow_mul_le.preserved_under_nonneg_shift w hw)
    (FilteredNilpotentGenerators.weighted_condition_of_power_series h_loc_14723) θ).2, (box_cone_and_is_closed B).1.box _ h_loc_14723 _ ((box_cone_and_is_closed B).1.smul θ _ B.power_series_evaluation_conditions.2)⟩
  rw [binary_sum_comm, ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 (boundary_add_top_eq_zero B) θ) ((elimination_of_disjoint h_loc_7324).symm.bilinear_rat_smul_left θ)
    ((elimination_of_disjoint h_loc_14723).symm.bilinear_rat_smul_left θ), h.sum w hw, ← hB.top]
  exact compatible_pair_smul_1 B.adj_100 θ

theorem EquivariantFiltrationPair.ske_100 (h : EquivariantFiltrationPair θ M P) (he : GeneralPosition_1 I e) (hw : GeneralPosition_1 J w) (hw' : GeneralPosition_1 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (blo_104 : Disjoint J J') :
    matrix_family_bilinear_form (M e ⊞₂ θ • finite_measure_expression W (I ∪ J') e w') (M e ⊞₂ θ • finite_measure_expression W (I ∪ J) e w) = 0 ∧
      matrix_family_bilinear_form (M e ⊞₂ θ • finite_measure_expression W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', blo_104⟩
  have h_loc_10942 : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, blo_104.symm⟩
  constructor
  · let x : characteristic_locus → Γ := fun ω => e ω + w ω + w' ω
    have g : GeneralPosition_1 (I ∪ J ∪ J') (exi_114 w (exi_114 w' x)) := ((he.exi_114 hw hd).exi_114 hw' d₃).bijective_smul_differential_pow
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨distinguished_exponent_value, mem_of_differential_valuation, differential_subsystem_condition⟩ := uniform_pair_iff.1 g.eventually_norm_sub_fderiv_le_second_variable
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := FilteredNilpotentGenerators.exists_uniform_indep_residue_pair g.is g.eventually_norm_sub_fderiv_le_second_variable
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := FilteredNilpotentGenerators.exists_uniform_indep_residue_pair b₂ mem_of_differential_valuation
    have witt_linear_map := observable_relation_prime_power_zero_one w (exi_114 w' x)
    have fw' : observable_relation w' (exi_114 w (exi_114 w' x)) := observable_relation_comp_1 (exi_114 w (exi_114 w' x)) fun y => y.2.1
    have fx : observable_relation x (exi_114 w (exi_114 w' x)) := observable_relation_comp_1 (exi_114 w (exi_114 w' x)) fun y => y.2.2
    have norm_kronecker_eq_mul : ∀ {J J' : Finset prime_measure_index} {w w' : characteristic_locus → Γ}, GeneralPosition_1 J w → GeneralPosition_1 J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        finite_measure_expression W (I ∪ J) e w = witt_lift_matrix_condition W (exi_114 (fun ω => e ω + w ω + w' ω) w') ⊞₂ finite_coordinate_element W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.exi_114 hw hd).exi_114 hw' d₃
      have f : observable_relation (fun ω => e ω + w ω) (exi_114 e w) := observable_relation_comp_1 (exi_114 e w) fun x => x.1 + x.2
      rw [finite_measure_expression, hw'.finite_coordinate_union_eq d₃, ← extract_coordinates_eq, trace_bound_combination (((he.exi_114 hw hd).alg_100 hw' d₃).mono f fun _ _ e => e)
        (filtered_generator_of_observable_relation g.is fun a b e => f a b (observable_relation_prime_power_zero_one _ _ a b e)) (filtered_generator_of_observable_relation g.is (coordinate_pair_relation _ _))]
      congr 1
      refine valuation_matrix_eq_of_same_fibers (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.exi_106 W = finite_measure_expression W (I ∪ J) e w := by
      rw [s.level_seven_fiber_relations.2.2, b₂.top, extract_coordinates_eq, norm_kronecker_eq_mul hw hw' hd d₃]
      congr 1
      exact valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 _ Prod.swap) (observable_relation_comp_1 _ Prod.swap)
    have n₃ : B₃.exi_106 W = finite_measure_expression W (I ∪ J') e w' := by
      rw [s'.level_seven_fiber_relations.2.2, b₄.top, s.symm.level_seven_fiber_relations.2.2, b₁.top,
        trace_bound_combination (differential_subsystem_condition.symm.mono (coordinate_pair_relation w' x) fun _ _ e => e) (filtered_generator_of_observable_relation g.is fx) (filtered_generator_of_observable_relation g.is witt_linear_map),
        norm_kronecker_eq_mul hw' hw hd' h_loc_10942, extract_coordinates_eq, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, matrix_family_pairing_comm]
    exact bilinear_form_eq_zero_of_polar_1 (h.adj_100 distinguished_exponent_value b₁).2.1 (h.adj_100 distinguished_exponent_value b₁).2.2 (s.uniform_criterion_of_series_eval (s'.on (h.adj_100 hw'.eventually_norm_sub_fderiv_le_second_variable b₃).2.2))
  · rw [matrix_family_pairing_comm]
    exact bilinear_eq_zero_of_disjoint_support h_loc_10942.symm (h.prime_measure_cutoff.preserved_under_nonneg_shift w hw.eventually_norm_sub_fderiv_le_second_variable) (hw.supported_on_of_depends_on (h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line hw.eventually_norm_sub_fderiv_le_second_variable))
      ((supported_box_cone_and_closed _).1.box _ ((he.supported_on_of_depends_on (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line he.eventually_norm_sub_fderiv_le_second_variable)).mono Finset.subset_union_left) _
        ((supported_box_cone_and_closed _).1.smul θ _ (supported_on_union_of_general_position he hw' hd')))

theorem EquivariantFiltrationPair.disjoint_average_norm_dist_bounds (h : EquivariantFiltrationPair θ M P) (he : GeneralPosition_1 I e) {J : ℕ → Finset prime_measure_index} {w : ℕ → characteristic_locus → Γ}
    (hw : ∀ i, GeneralPosition_1 (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (blo_104 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : bou_100 e ξ) (hip : θ * matrix_family_bilinear_form ξ (witt_lift_matrix_condition W e) ≤ matrix_family_bilinear_form ξ (M e)) (n : ℕ) :
    isi_100 (disjoint_average_norm_dist_bounds (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) n) ^ 2 ≤ isi_100 ξ ^ 2 + isi_100 (P e) ^ 2 / (n + 1) ∧
      dist (disjoint_average_norm_dist_bounds (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ isi_100 (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, bou_100 e y → MetricCone.HomogeneousEliminationData (finite_measure_expression W (I ∪ J i) e (w i)) (witt_lift_matrix_condition W e) y ∧
      finite_measure_expression W (I ∪ J i) e (w i) ⊞₂ witt_lift_matrix_condition W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (measure_union_of_general_position (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(elimination_of_disjoint (evaluation_of_bounded_parameters hB hy)).symm, boundary_add_top_eq_zero B⟩
  have adj_100 : ∀ i, (M e ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (measure_union_of_general_position (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.adj_100 (hw i).eventually_norm_sub_fderiv_le_second_variable hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • finite_measure_expression W (I ∪ J i) e (w i)) :=
    fun i => MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 (par i hξ).2 θ) ((par i hξ).1.bilinear_rat_smul_left θ)
      ((par i (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line he.eventually_norm_sub_fderiv_le_second_variable)).1.bilinear_rat_smul_left θ)
  simp only [assoc]
  refine orthogonal_family_estimate adj_100 (fun i => ?_) (fun i i' hi => h.ske_100 he (hw i) (hw i') (hd i) (hd i') (blo_104 i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : matrix_family_bilinear_form ξ (P (w i)) = 0 := by
      rw [matrix_family_pairing_comm]
      exact bilinear_form_eq_zero_of_indep ((hw i).alg_100 he (hd i).symm) (h.prime_measure_cutoff.preserved_under_nonneg_shift _ (hw i).eventually_norm_sub_fderiv_le_second_variable) (h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line (hw i).eventually_norm_sub_fderiv_le_second_variable) hξ
    have h₂ := bilinear_add_nonpos_of_sum_zero (adj_100 i) ξ
    have h₃ := pairing_box_add_of_opposite ξ (M e) (θ • finite_measure_expression W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [matrix_family_bilinear_form_smul_right] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.eventually_norm_sub_fderiv_le_second_variable.1 (hw i).eventually_norm_sub_fderiv_le_second_variable.1 fun c => (he.eventually_norm_sub_fderiv_le_second_variable.2 c).trans ((hw i).eventually_norm_sub_fderiv_le_second_variable.2 c).symm
    rw [← (norm_pairing_dist_of_sum_eq_zero (adj_100 i)).1, ← hg, ← h.prime_measure_cutoff.eqv g e he.eventually_norm_sub_fderiv_le_second_variable, ← pairing_self_eq_norm_sq, bilinear_form_smul_invariant_1, pairing_self_eq_norm_sq]

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
