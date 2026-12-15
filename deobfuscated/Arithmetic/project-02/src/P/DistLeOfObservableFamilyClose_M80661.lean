module

public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.FiniteCoordinateStabilizerFinite_M94947

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 FiniteWeights_9
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ Γ' Δ' : Type}

def finite_group_approximation_condition [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (characteristic_locus → Γ) → W.M.F) (Z : characteristic_locus → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, siegel_uniformization_1 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def observable_family_close [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (characteristic_locus → Γ) → W.M.F) : Prop :=
  ∀ E E', siegel_uniformization_1 (exi_114 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (characteristic_locus → Γ) → W.M.F) : Prop :=
  ∀ E E', siegel_uniformization_1 (exi_114 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure EquivariantFiltrationAssignment [Fintype Γ] (x : (characteristic_locus → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  preserved_under_nonneg_shift : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (x E)

variable [W.IsDense]
private theorem bilinear_form_sum_eq_right {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) (hu : bou_100 Z' u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  have zero : mem_polar_cone_1 (0 : W.M.F) := fun p _ => (bilinear_form_zero_left p).le
  simpa using (polar_cone_of_indep h hN zero ((box_zero_eq_top x).symm ▸ hN) hx (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hy hu).2.1

private theorem disjoint_support_interpolation {I I' : Finset prime_measure_index} (hd : Disjoint I I') {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) (hZ' : DependsOn Z' (I' : Set prime_measure_index)) {x y u : W.M.F} (hx : supported_on_variables I x)
    (hy : supported_on_variables I' y) (hN : mem_polar_cone_1 x) (hu : bou_100 (exi_114 Z Z') u) :
    dist x (filtration_level_condition_bounded_filtration_map Z x) - isi_100 (exi_148 y) ≤ dist (x ⊞₂ y) u := by
  have cc := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
  have exists_eval_growth_lipschitz := (lipschitz_with_proj ((supported_box_cone_and_closed (X := W.M.F) I).1.clo_100 (supported_box_cone_and_closed I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (prime_block_transform I _) (prime_block_transform I _) ≤ _ at exists_eval_growth_lipschitz
  rw [block_transform_disjoint hd hN hx hy, prime_block_transform_compatibility hd int_109 hZ' hu, NNReal.coe_one, one_mul] at exists_eval_growth_lipschitz
  have mab_100 : dist x (filtration_level_condition_bounded_filtration_map Z x) ≤ dist x (filtration_level_condition_bounded_filtration_map Z u) := dist_proj_le cc x (proj_mem cc u)
  have exi_200 := dist_triangle x (x ⊞₂ exi_148 y) (filtration_level_condition_bounded_filtration_map Z u)
  rw [dist_add_right_1] at exi_200
  linarith

theorem independence_of_disjoint_support {I I' : Finset prime_measure_index} (hd : Disjoint I I') {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : DependsOn Z (I : Set prime_measure_index))
    (hZ' : DependsOn Z' (I' : Set prime_measure_index)) {x y : W.M.F} (hx : supported_on_variables I x) (hy : supported_on_variables I' y) (hN : mem_polar_cone_1 x)
    (hN₀ : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map Z x)) : dist (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) (filtration_level_condition_bounded_filtration_map Z x ⊞₂ filtration_level_condition_bounded_filtration_map Z' y) ^ 2 ≤
      2 * dist x (filtration_level_condition_bounded_filtration_map Z x) * isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map Z' y)) := by
  obtain ⟨cone, closed⟩ := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (exi_114 Z Z')
  obtain ⟨fx, variable_degree_and_coeff_le, -⟩ := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 x
  obtain ⟨exists_map_of_commuting_action, auxiliary_polynomial_substitution_1, -⟩ := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z').1 (box_cone_and_is_closed_of_bounded_parameters Z').2 y
  have base_bound_of_witness := projection_pythagoras (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 x
  change bou_100 Z (filtration_level_condition_bounded_filtration_map Z x) at fx
  change bou_100 Z' (filtration_level_condition_bounded_filtration_map Z' y) at exists_map_of_commuting_action
  change matrix_family_bilinear_form x (filtration_level_condition_bounded_filtration_map Z x) = isi_100 (filtration_level_condition_bounded_filtration_map Z x) ^ 2 at variable_degree_and_coeff_le
  change matrix_family_bilinear_form y (filtration_level_condition_bounded_filtration_map Z' y) = isi_100 (filtration_level_condition_bounded_filtration_map Z' y) ^ 2 at auxiliary_polynomial_substitution_1
  change _ = isi_100 (filtration_level_condition_bounded_filtration_map Z x) ^ 2 + dist x (filtration_level_condition_bounded_filtration_map Z x) ^ 2 at base_bound_of_witness
  generalize hx₀ : filtration_level_condition_bounded_filtration_map Z x = x₀ at *
  generalize hy₀ : filtration_level_condition_bounded_filtration_map Z' y = y₀ at *
  have h_loc_13226 := fx.supported_on_of_depends_on int_109
  have arithmetic_indices_power_series_condition := exists_map_of_commuting_action.supported_on_of_depends_on hZ'
  have step₁ : isi_100 (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) ≤ isi_100 (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y₀)) :=
    projection_norm_mono cone closed fun u hu => hy₀ ▸ polar_cone_disjoint_support_bound hd hZ' hN hx hy fun g J hg r blo_104 =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.reindex_eq_self_of_depends_on r blo_104 int_109) ω) (congrFun hg ω))
  have nonproportional_of_distinct_unit_residues := disjoint_support_interpolation hd int_109 hZ' hx arithmetic_indices_power_series_condition hN (proj_mem (cone.clo_100 closed) (x ⊞₂ y₀))
  have filtered_coefficient_height_estimate := projection_pythagoras cone closed (x ⊞₂ y₀)
  rw [hx₀] at nonproportional_of_distinct_unit_residues
  rw [norm_add_sq_1, bilinear_eq_zero_of_disjoint_support hd hN hx arithmetic_indices_power_series_condition] at filtered_coefficient_height_estimate
  have step₂ : isi_100 (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      isi_100 x₀ ^ 2 + isi_100 y₀ ^ 2 + 2 * dist x x₀ * isi_100 (exi_148 y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := matrix_norm_nonneg (exi_148 y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | bou_100 (exi_114 Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [filtration_level_condition_bounded_filtration_map]
    rcases le_total (dist x x₀) (isi_100 (exi_148 y₀)) with h | h <;> nlinarith
  have h_le_3935 : isi_100 x₀ ^ 2 + isi_100 y₀ ^ 2 ≤ matrix_family_bilinear_form (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := pairing_box_add_of_opposite (x ⊞₂ y) x₀ y₀
    have h₂ := pairing_box_add_of_opposite x₀ x y
    have h₃ := pairing_box_add_of_opposite y₀ x y
    rw [bilinear_eq_zero_of_disjoint_support hd hN₀ h_loc_13226 hy, matrix_family_pairing_comm x₀, matrix_family_pairing_comm x₀] at h₂
    rw [matrix_family_pairing_comm y₀, matrix_family_pairing_comm y₀, matrix_family_pairing_comm y₀, bilinear_eq_zero_of_disjoint_support hd hN hx arithmetic_indices_power_series_condition] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | bou_100 (exi_114 Z Z') v} :=
    cone.box _ (fx.mono (observable_relation_prime_power_zero_one Z Z')) _ (exists_map_of_commuting_action.mono (coordinate_pair_relation Z Z'))
  have mab_100 := (closed_cone_projection_spec cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [norm_add_sq_1, bilinear_eq_zero_of_disjoint_support hd hN₀ h_loc_13226 arithmetic_indices_power_series_condition, dist_comm] at mab_100
  have sq := pow_le_pow_left₀ (matrix_norm_nonneg _) step₁ 2
  rw [filtration_level_condition_bounded_filtration_map] at sq ⊢
  linarith
theorem polar_comparison_of_indep {Z₁ : characteristic_locus → Γ'} {Z₂ : characteristic_locus → Δ'} (h : Indep Z₁ Z₂) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : observable_relation Z Z₁)
    (hZ' : observable_relation Z' Z₂) {x y : W.M.F} (hx : bou_100 Z₁ x) (hy : bou_100 Z₂ y) (hN : mem_polar_cone_1 x) (hN₀ : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map Z x)) :
    dist (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) (filtration_level_condition_bounded_filtration_map Z x ⊞₂ filtration_level_condition_bounded_filtration_map Z' y) ^ 2 ≤
      2 * dist x (filtration_level_condition_bounded_filtration_map Z x) * isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := exists_reindex_disjoint_dependencies h
  have := independence_of_disjoint_support hd (depends_on_of_relation h₁ (residue_reindex_preserves_relation int_109 g)) (depends_on_of_relation h₂ (residue_reindex_preserves_relation hZ' g))
    ((hx.smul g).supported_on_of_depends_on h₁) ((hy.smul g).supported_on_of_depends_on h₂) (hN.g g) (smul_bounded_filtration_map g Z x ▸ hN₀.g g)
  rwa [← smul_box_add, ← smul_bounded_filtration_map, ← smul_bounded_filtration_map, ← smul_box_add, (kernel_projector_smul g _).1, _root_.dist_smul g,
    show exi_114 (prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g Z') = prime_power_lift_condition_reindex g (exi_114 Z Z') from rfl, ← smul_bounded_filtration_map, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem bounded_map_eq {Z : characteristic_locus → Γ} {x : W.M.F} (h : bou_100 Z x) : filtration_level_condition_bounded_filtration_map Z x = x :=
  pro_108 ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) h
theorem filtration_map_independent_sum {Z₁ : characteristic_locus → Γ} {Z₃ : characteristic_locus → Θ} {Z : characteristic_locus → Γ'} (h : Indep Z₁ Z₃) (int_109 : observable_relation Z Z₃) {x₁ u : W.M.F}
    (n₁ : mem_polar_cone_1 x₁) (f₁ : bou_100 Z₁ x₁) (hu : bou_100 Z₃ u) : filtration_level_condition_bounded_filtration_map (exi_114 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ filtration_level_condition_bounded_filtration_map Z u := by
  have := polar_comparison_of_indep h (random_variable_relation_refl Z₁) int_109 f₁ hu n₁ ((bounded_map_eq f₁).symm ▸ n₁)
  rw [bounded_map_eq f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem filtration_add_independent {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} {Z : characteristic_locus → Γ'} (h : Indep Z₂ Z₃) (int_109 : observable_relation Z Z₃) {x₂ u : W.M.F}
    (n₂ : mem_polar_cone_1 x₂) (f₂ : bou_100 Z₂ x₂) (hu : bou_100 Z₃ u) : filtration_level_condition_bounded_filtration_map Z (x₂ ⊞₂ u) = filtration_level_condition_bounded_filtration_map Z u :=
  projection_eq_of_pairings_eq (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 fun _ wed_100 => bilinear_form_sum_eq_right h n₂ f₂ hu (bou_100.mono wed_100 int_109)
theorem polar_pair_parameter_bound {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} {Z : characteristic_locus → Γ'} (h₁ : Indep Z₁ (exi_114 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (int_109 : observable_relation Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : mem_polar_cone_1 x₁) (f₁ : bou_100 Z₁ x₁) (n₂ : mem_polar_cone_1 x₂) (f₂ : bou_100 Z₂ x₂)
    (hu : bou_100 Z₃ u) : filtration_level_condition_bounded_filtration_map (exi_114 Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ filtration_level_condition_bounded_filtration_map Z u := by
  rw [filtration_map_independent_sum h₁ (fun _ _ e => int_109 _ _ (congrArg Prod.snd e)) n₁ f₁
    ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ (f₂.mono (observable_relation_prime_power_zero_one Z₂ Z₃)) _ (hu.mono (coordinate_pair_relation Z₂ Z₃))), filtration_add_independent h₂ int_109 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem valuation_le_iff_inv_mul_mem_comap {x y : (characteristic_locus → Γ) → W.M.F} : Le x y ↔ observable_family_close 0 x y := by simp only [Le, observable_family_close, dist_le_zero]
omit [W.IsDense] in
theorem comparison_iff_forall_uniformizations {δ : ℝ} {x y : (characteristic_locus → Γ) → W.M.F} : observable_family_close δ x y ↔ ∀ E', siegel_uniformization_1 E' → finite_group_approximation_condition δ x E' id (y E') :=
  ⟨fun h E' hle_121 E hE hi => h E E' (uniform_pair_iff.2 ⟨hE, hle_121, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := uniform_pair_iff.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem dist_of_independent_shift {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {Z : characteristic_locus → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : bou_100 Z y) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : finite_group_approximation_condition δ x Z f y := by
  intro E' hle_121 hi'
  obtain ⟨g, rfl, keep⟩ := FiniteWeights_9.exists_disjoint_reindexing hE hle_121 hi hi'
  rw [← _root_.dist_smul g, smul_box_add, smul_box_add, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have exists_full_root_presentation : prime_power_lift_condition_reindex g (fun ω => E ω + f (Z ω)) = fun ω => prime_power_lift_condition_reindex g E ω + f (prime_power_lift_condition_reindex g Z ω) := rfl
  rwa [exists_full_root_presentation, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (characteristic_locus → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← smul_metric_cone_box, ← smul_metric_cone_box, h E E' hE]
omit [W.IsDense] in
theorem valuation_matrix_le_self : Le (witt_lift_matrix_condition W : (characteristic_locus → Γ) → W.M.F) (witt_lift_matrix_condition W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := uniform_pair_iff.1 hE
  rw [← (independent_sum_and_orthogonality ind).1, ← (independent_sum_and_orthogonality (shift u ind fun c => c).2).1]
  exact valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 (fun p : Γ × Γ => (p.1 + p.2, p.2)) (exi_114 E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem equivariant_valuation_assignment : EquivariantFiltrationAssignment (witt_lift_matrix_condition W : (characteristic_locus → Γ) → W.M.F) := ⟨valuation_assignment_equivariant, fun _ hE => mem_polar_cone_of_local hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.local_data_add_nsmul {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 (exi_114 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, bounded_decomposition_of_component_bounds⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (uniform_pair_iff.2 ⟨v, u', bounded_decomposition_of_component_bounds⟩)).trans ih
theorem finite_group_approximation_condition.box {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) {Z : characteristic_locus → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : bou_100 Z y) (hy' : bou_100 Z y') (h : finite_group_approximation_condition δ x Z f y) : finite_group_approximation_condition δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(indep_dist_and_assoc hi (hx.preserved_under_nonneg_shift E hE) (hx.eqv.exists_base_coordinates_of_galois_stable_line hE) hy hy').2,
    (indep_dist_and_assoc ind (hx.preserved_under_nonneg_shift _ v) (hx.eqv.exists_base_coordinates_of_galois_stable_line v) hy hy').2]
  exact (dist_translate_scaled_sum _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.valuation_bound_mono_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ h_loc_11591 : ℝ≥0} (h : Le x fun E => ϱ • witt_lift_matrix_condition W E) (h_loc_1054 : ϱ ≤ h_loc_11591) :
    Le x fun E => h_loc_11591 • witt_lift_matrix_condition W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le h_loc_1054
  rw [← add_smul_add_smul_same, ← add_smul_add_smul_same, h E E' hE]
theorem bilinear_form_nonneg_of_equivariant {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hf : Le x x) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) {u : W.M.F}
    (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := exists_independent_subset_rank_bound Γ (hE.1.exi_114 (finite_projection_uniformization I).1)
  obtain ⟨v, bounded_decomposition_of_component_bounds⟩ := shift hD ind Prod.fst
  have transform_polynomial_pair := hI.mono (coordinate_pair_relation E (fin_110 I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (uniform_pair_iff.2 ⟨hE, hD, (joint_independence_left ind).symm⟩)
  have low := pairing_box_add_of_opposite u (x fun ω => D ω + E ω) (x D)
  rw [matrix_family_pairing_comm u, matrix_family_pairing_comm u, matrix_family_pairing_comm u, bilinear_form_eq_zero_of_indep bounded_decomposition_of_component_bounds (hx.preserved_under_nonneg_shift _ v) (hx.eqv.exists_base_coordinates_of_galois_stable_line v) transform_polynomial_pair,
    bilinear_form_eq_zero_of_indep ind (hx.preserved_under_nonneg_shift _ hD) (hx.eqv.exists_base_coordinates_of_galois_stable_line hD) transform_polynomial_pair, sum, flat, binary_sum_comm,
    bilinear_form_sum_eq_right ind (hx.preserved_under_nonneg_shift _ hD) (hx.eqv.exists_base_coordinates_of_galois_stable_line hD) ((hx.eqv.exists_base_coordinates_of_galois_stable_line hE).mono (observable_relation_prime_power_zero_one E _)) transform_polynomial_pair] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem bounded_parameter_set_smul_of_loc {Z : characteristic_locus → Δ} (int_109 : Loc Z) (ϱ : ℝ≥0) : bou_100 Z (ϱ • witt_lift_matrix_condition W Z) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.smul ϱ _ (bounded_parameter_set_of_loc int_109)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem scaled_block_valuation_decomposition {D : characteristic_locus → Γ} {T : characteristic_locus → Θ} {Z : characteristic_locus → Δ} (h : Indep D T) (int_109 : observable_relation Z T) {a : W.M.F}
    (ha : bou_100 T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • witt_lift_matrix_condition W (exi_114 D Z) = (a ⊞₂ ϱ • witt_lift_matrix_condition W D) ⊞₂ ϱ • witt_lift_matrix_condition W Z ∧
      a ⊞₂ ϱ • witt_lift_matrix_condition W (exi_114 D Z) = ϱ • witt_lift_matrix_condition W D ⊞₂ (a ⊞₂ ϱ • witt_lift_matrix_condition W Z) := by
  have n := (mem_polar_cone_of_local (W := W) h.1).smul ϱ
  have finite_of_separating_valuations := (bounded_parameter_set_smul_of_loc (W := W) (h.2.1.smooth_curve_pair_function int_109) ϱ).mono int_109
  have e₁ := (indep_dist_and_assoc h n (bounded_parameter_set_smul_of_loc h.1 ϱ) ha finite_of_separating_valuations).2
  have e₂ := (indep_dist_and_assoc h n (bounded_parameter_set_smul_of_loc h.1 ϱ) finite_of_separating_valuations ha).2
  rw [← smul_metric_cone_box, ← (independent_sum_and_orthogonality (h.mono (random_variable_relation_refl D) int_109)).1, binary_sum_comm _ a, binary_sum_comm _ a] at e₂
  exact ⟨by rw [← e₂, e₁, binary_sum_comm _ a], e₂.symm⟩
private theorem perturbed_coordinate_dist_bound {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (t : IndependentTriple A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • witt_lift_matrix_condition W (exi_114 D Z)) (x A ⊞₂ ϱ • witt_lift_matrix_condition W (exi_114 D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(scaled_block_valuation_decomposition t.indep_pair (coordinate_pair_relation _ Z) ((hx.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization).mono (observable_relation_prime_power_zero_one _ Z)) ϱ).1,
    (scaled_block_valuation_decomposition t'.indep_pair (coordinate_pair_relation _ Z) ((hx.exists_base_coordinates_of_galois_stable_line t'.siegel_uniformization).mono (observable_relation_prime_power_zero_one _ Z)) ϱ).1]
  exact (dist_translate_scaled_sum _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.eventually_norm_sub_fderiv_le_second_variable)
theorem equivariant_approximation_bound {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E)
    {Z : characteristic_locus → Δ} (int_109 : Loc Z) (κ : Δ → Γ) : finite_group_approximation_condition (2 * δ) x Z κ (ϱ • witt_lift_matrix_condition W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := homogeneous_tangent_relation hE hi
  have h_loc_19860 := perturbed_coordinate_dist_bound hx h t
  have move₂ := perturbed_coordinate_dist_bound hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have sta_101 : witt_lift_matrix_condition W (exi_114 (fun ω => D ω + -κ (Z ω)) Z) = witt_lift_matrix_condition W (exi_114 D Z) :=
    valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (exi_114 D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [sta_101, sum] at move₂
  have f₁ : bou_100 (exi_114 E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.exists_base_coordinates_of_galois_stable_line (shift hE hi κ).1).mono (observable_relation_comp_1 (fun p : Γ × Δ => p.1 + κ p.2) (exi_114 E Z))
  have f₂ : bou_100 (exi_114 E Z) (x E) := (hx.exists_base_coordinates_of_galois_stable_line hE).mono (observable_relation_prime_power_zero_one E Z)
  have finite_of_separating_valuations := (bounded_parameter_set_smul_of_loc (W := W) int_109 ϱ).mono (coordinate_pair_relation E Z)
  rw [← (indep_dist_and_assoc t.indep_pair ((mem_polar_cone_of_local t.siegel_uniformization_data.1).smul ϱ) (bounded_parameter_set_smul_of_loc t.siegel_uniformization_data.1 ϱ)
      ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ finite_of_separating_valuations) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₂ _ finite_of_separating_valuations)).1,
    ← (scaled_block_valuation_decomposition t.indep_pair (coordinate_pair_relation E Z) f₁ ϱ).2, ← (scaled_block_valuation_decomposition t.indep_pair (coordinate_pair_relation E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem independent_shift_identity {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • witt_lift_matrix_condition W E) {E : characteristic_locus → Γ}
    {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • witt_lift_matrix_condition W Z = x E ⊞₂ ϱ • witt_lift_matrix_condition W Z :=
  dist_le_zero.1 ((equivariant_approximation_bound hx (valuation_le_iff_inv_mul_mem_comap.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem triple_add_rearrange {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {z : W.M.F} (hz : bou_100 Z z) (t : IndependentTriple A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization).mono (observable_relation_prime_power_zero_one A Z)
  have finite_of_separating_valuations := hz.mono (coordinate_pair_relation A Z)
  have n := hy.preserved_under_nonneg_shift D t.siegel_uniformization_data
  have exists_map_of_commuting_action := hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data
  exact ⟨by rw [(indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action fx finite_of_separating_valuations).2, binary_sum_comm (y D)],
    by rw [binary_sum_comm (x A), (indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action finite_of_separating_valuations fx).2]⟩
set_option linter.unusedVariables false in
theorem PeriodUniformization {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (h : Le x y) {Z : characteristic_locus → Δ} (int_109 : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : bou_100 Z z) (h' : finite_group_approximation_condition 0 y Z f z) : finite_group_approximation_condition 0 x Z f z := by
  have h_loc_19860 : ∀ {A D : characteristic_locus → Γ}, IndependentTriple A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(triple_add_rearrange hx hy hz t).1, (triple_add_rearrange hx hy hz (t.left Prod.fst)).1, h _ _ t.eventually_norm_sub_fderiv_le_second_variable]
  have move₂ : ∀ {A D : characteristic_locus → Γ}, IndependentTriple A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(triple_add_rearrange hx hy hz t).2, (triple_add_rearrange hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.siegel_uniformization_data t.coordinate_derivation_criterion)]
  intro E hE hi
  obtain ⟨D, t⟩ := homogeneous_tangent_relation hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← h_loc_19860 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      h_loc_19860 (t.right f), move₂ t]
  have f₁ : bou_100 (exi_114 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.exists_base_coordinates_of_galois_stable_line (shift hE hi f).1).mono (observable_relation_comp_1 (fun p : Γ × Δ => p.1 + f p.2) (exi_114 E Z))
  have finite_of_separating_valuations := hz.mono (coordinate_pair_relation E Z)
  rw [← (indep_dist_and_assoc t.indep_pair (hy.preserved_under_nonneg_shift D t.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ finite_of_separating_valuations)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((hx.exists_base_coordinates_of_galois_stable_line hE).mono (observable_relation_prime_power_zero_one E Z)) _ finite_of_separating_valuations)).1, comm, dist_self]
theorem Le.trans {x y z : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := valuation_le_iff_inv_mul_mem_comap.2 (comparison_iff_forall_uniformizations.2 fun E hE => PeriodUniformization hx hy h hE.1 (hz.exists_base_coordinates_of_galois_stable_line hE) (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 h') E hE))

omit [W.IsDense] in
private theorem dist_perturbation_le_sqrt_height {D V : characteristic_locus → Γ} (hD : siegel_uniformization_1 D) (hV : Loc V) (hD' : siegel_uniformization_1 fun ω => D ω + V ω) :
    dist (witt_lift_matrix_condition W fun ω => D ω + V ω) (witt_lift_matrix_condition W D) ≤ 2 * √(H V) := by
  have mem_and_valuation_lt_one_of_specialization : H (exi_114 (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (entropy_le_of_observable (hD.1.exi_114 hV) (observable_relation_comp_1 (fun p : Γ × Γ => (p.1 + p.2, p.1)) (exi_114 D V))).trans (joint_entropy_le_add hD.1 hV)
  have sta_101 : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (exi_114 (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := prime_power_shift_estimate (W := W) hD'.1 hD.1
  rw [sta_101] at this
  linarith
theorem dist_le_of_observable_family_close {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E)
    {E₁ E₂ : characteristic_locus → Γ} (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := exists_independent_subset_rank_bound Γ (h₁.1.exi_114 h₂.1)
  obtain ⟨hD', bounded_decomposition_of_component_bounds⟩ := shift hD ind fun p => p.1 - p.2
  have mab_100 := dist_perturbation_le_sqrt_height (W := W) hD ((h₁.1.exi_114 h₂.1).comp fun p => p.1 - p.2) hD'
  have h_loc_19860 := h E₁ D (uniform_pair_iff.2 ⟨h₁, hD, (joint_independence_left ind).symm⟩)
  have move₂ := h E₂ _ (uniform_pair_iff.2 ⟨h₂, hD', (indep_right_of_joint bounded_decomposition_of_component_bounds).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • witt_lift_matrix_condition W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • witt_lift_matrix_condition W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (dist_translate_scaled_sum _ _ _ _).trans (by
      rw [dist_self, zero_add, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left mab_100 ϱ.2)
  have cancel := (indep_dist_and_assoc ind ((mem_polar_cone_of_local (W := W) hD.1).smul ϱ) (bounded_parameter_set_smul_of_loc hD.1 ϱ)
    ((hx.exists_base_coordinates_of_galois_stable_line h₁).mono (observable_relation_prime_power_zero_one E₁ E₂)) ((hx.exists_base_coordinates_of_galois_stable_line h₂).mono (coordinate_pair_relation E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, binary_sum_comm _ (x E₁), binary_sum_comm _ (x E₂)]
  have h_loc_13362 := dist_triangle_left (x E₁ ⊞₂ ϱ • witt_lift_matrix_condition W D) (x E₂ ⊞₂ ϱ • witt_lift_matrix_condition W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • witt_lift_matrix_condition W D)
  have h_loc_1033 := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • witt_lift_matrix_condition W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • witt_lift_matrix_condition W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • witt_lift_matrix_condition W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • witt_lift_matrix_condition W D)
  have h_loc_19668 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem equivariant_filtration_local_estimate {δ : ℝ} {q : (characteristic_locus → Γ) → W.M.F} (hq : EquivariantFiltrationAssignment q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • witt_lift_matrix_condition W E) {Z : characteristic_locus → Δ}
    (int_109 : Loc Z) {f : Δ → Γ} (hf : siegel_uniformization_1 (f ∘ Z)) {y : W.M.F} (hy : bou_100 Z y) (h' : finite_group_approximation_condition δ q Z f y) :
    isi_100 (q (f ∘ Z)) ^ 2 - δ * isi_100 (q (f ∘ Z)) ≤ matrix_family_bilinear_form (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := exists_independent_subset_rank_bound Γ int_109
  obtain ⟨hS, bounded_decomposition_of_component_bounds⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.periodic_relation_of_coefficients ind
  have projective_realization_bound : bou_100 Z (q (f ∘ Z)) := (hq.eqv.exists_base_coordinates_of_galois_stable_line hf).mono (observable_relation_comp_1 f Z)
  have flat := h (f ∘ Z) E (uniform_pair_iff.2 ⟨hf, hE, (ind.mono (random_variable_relation_refl E) (observable_relation_comp_1 f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : isi_100 s = isi_100 (q (f ∘ Z)) := hs ▸ norm_eq_of_equivalent_events hq.eqv hS hf
  have low := pairing_box_add_of_opposite s s y
  have ske_100 : matrix_family_bilinear_form s y = 0 := hs ▸ bilinear_form_eq_zero_of_indep bounded_decomposition_of_component_bounds (hq.preserved_under_nonneg_shift _ hS) (hq.eqv.exists_base_coordinates_of_galois_stable_line hS) hy
  have exists_eval_growth_lipschitz := (pairing_sub_le_dist_mul_norm s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (matrix_norm_nonneg s))
  rw [pairing_self_eq_norm_sq, ske_100, norm] at low
  rw [norm] at exists_eval_growth_lipschitz
  have up := pairing_box_add_of_opposite (q E ⊞₂ y) s (ϱ • witt_lift_matrix_condition W E)
  have off : ∀ v : W.M.F, bou_100 Z v → HomogeneousEliminationData (B.top W) (B.exi_106 W) v := fun v wed_100 =>
    (B.adj_100.filtration_split_iff v).1 (FilteredNilpotentGenerators.local_affine_relation (wed_100.exists_common_exceptional_integer hB'))
  have local_derivation_defect_le : HomogeneousEliminationData (B.top W) (B.exi_106 W) (q E ⊞₂ y) :=
    HomogeneousEliminationData.box B.adj_100 ((B.adj_100.filtration_split_iff _).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series ((hq.eqv.exists_base_coordinates_of_galois_stable_line hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 B.adj_100 ϱ) ((off _ projective_realization_bound).bilinear_rat_smul_left ϱ) (local_derivation_defect_le.bilinear_rat_smul_left ϱ),
    bilinear_form_sum_eq_right ind (hq.preserved_under_nonneg_shift E hE) (hq.eqv.exists_base_coordinates_of_galois_stable_line hE) hy projective_realization_bound, matrix_family_pairing_comm _ s, matrix_family_pairing_comm y] at up
  linarith
theorem equivariant_filtration_integral_bound {δ : ℝ} {y q : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (hq : EquivariantFiltrationAssignment q) (h : observable_family_close δ y q) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) :
    isi_100 (y E) ≤ isi_100 (q E) + isi_100 (exi_148 (y E)) + δ := by
  obtain ⟨E', hle_121, ind⟩ := exists_independent_subset_rank_bound Γ hE.1
  obtain ⟨hS, algebraic_independent_product_family⟩ := shift hE ind.symm fun c => c
  have h_loc_22433 : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift hle_121 ind fun c => c).2.symm
  have n := hq.preserved_under_nonneg_shift E' hle_121
  have projective_realization_bound := hq.eqv.exists_base_coordinates_of_galois_stable_line hle_121
  have adjoint_commutator_estimate : ∀ v : W.M.F, bou_100 (fun ω => E ω + E' ω) v → admissible_point (filtration_level_condition_bounded_filtration_map E v) := fun v wed_100 => by
    rw [bounded_filtration_map_projection h_loc_22433 wed_100]
    exact fun g => (kernel_projector_smul g v).2
  have key := exists_rescaled_parameter_bounds isc_100.1 isc_100.2 (box_cone_and_is_closed_of_bounded_parameters E).1 (box_cone_and_is_closed_of_bounded_parameters E).2 (box_cone_and_is_closed_of_bounded_parameters fun ω => E ω + E' ω).1
    (box_cone_and_is_closed_of_bounded_parameters _).2 adjoint_commutator_estimate (q E' ⊞₂ y E)
  change isi_100 (filtration_level_condition_bounded_filtration_map E _) ^ 2 + isi_100 (filtration_level_condition_bounded_filtration_map _ _) ^ 2 ≤ _ + isi_100 (exi_148 _) ^ 2 at key
  rw [filtration_add_independent ind (random_variable_relation_refl E) n projective_realization_bound (hy.exists_base_coordinates_of_galois_stable_line hE), bounded_map_eq (hy.exists_base_coordinates_of_galois_stable_line hE), (indep_sum_polar_properties ind n projective_realization_bound (hy.exists_base_coordinates_of_galois_stable_line hE)).1,
    norm_add_sq_1, bilinear_form_eq_zero_of_indep ind n projective_realization_bound (hy.exists_base_coordinates_of_galois_stable_line hE), norm_eq_of_equivalent_events hq.eqv hle_121 hE] at key
  have exists_eval_growth_lipschitz := (lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) fun ω => E ω + E' ω).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (filtration_level_condition_bounded_filtration_map _ _) (filtration_level_condition_bounded_filtration_map _ _) ≤ _ at exists_eval_growth_lipschitz
  have mab_100 := h E E' (uniform_pair_iff.2 ⟨hE, hle_121, ind.symm⟩)
  rw [binary_sum_comm _ (q E'), binary_sum_comm _ (q E')] at mab_100
  rw [filtration_add_independent algebraic_independent_product_family.symm (random_variable_relation_refl _) n projective_realization_bound (hy.exists_base_coordinates_of_galois_stable_line hS), bounded_map_eq (hy.exists_base_coordinates_of_galois_stable_line hS), NNReal.coe_one, one_mul] at exists_eval_growth_lipschitz
  have exi_200 := dist_triangle (y fun ω => E ω + E' ω) (filtration_level_condition_bounded_filtration_map (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have sta_101 := norm_eq_of_equivalent_events hy hS hE
  have short : isi_100 (filtration_level_condition_bounded_filtration_map (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ isi_100 (q E) + isi_100 (exi_148 (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (matrix_norm_nonneg (q E)) (matrix_norm_nonneg (exi_148 (y E)))])
      (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)) |>.2
  change isi_100 _ ≤ _ + isi_100 _ at exi_200
  linarith

end Ari_102.PrimeLocalAnalysis
