module
public import P.ProjectiveResidueClass_M50558
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M01645
public import P.ModularEstimateOfDomination_M58996
public import P.FinsetSumCharacterCongr_M94857
public import P.DistLeOfObservableFamilyClose_M80661
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M50030
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.FiniteCoordinateProjectionDependsOn_M61418
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r κ : ℕ}


private theorem nonnegative_family_bound_add_3 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n (a + b) := by
  obtain ⟨map_tensor_action_1, ⟨A, hA⟩, adjoin_bound_of_polynomial_relation, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨combine_algebra_blocks, ⟨B, hB⟩, pulled_back_operator_condition, analytic_action_of_algebraic_data⟩ := hb
  refine ⟨fun m => (map_tensor_action_1 m).add (combine_algebra_blocks m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (adjoin_bound_of_polynomial_relation m μ) (pulled_back_operator_condition m μ)
  · rw [Pi.add_apply, norm_sub_real_le_one_add_im m hm, analytic_action_of_algebraic_data m hm, add_zero]

private theorem nonnegative_family_bound_zero_1 (n : ℕ) : com_125.nonnegative_function_family_bound n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem nonnegative_family_bound_sum_1 {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, com_125.nonnegative_function_family_bound n (a i)) : com_125.nonnegative_function_family_bound n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegative_family_bound_zero_1 n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact nonnegative_family_bound_add_3 (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem cone_bound_zero {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : characteristic_locus → σ → ZMod (p ^ n))
    (hG : siegel_uniformization_1 G) : com_125.Cone.homogeneous_mem_span_of_degree_gt S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := com_125.Cone.weighted_span_nnreal_smul S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => nonnegative_family_bound_zero_1 n) 0 hG
  rw [zero_smul, MetricCone.zero_smul'] at h
  exact h

private theorem sum_uniform_residue_bound {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, com_125.nonnegative_function_family_bound n (A i q)) {G : characteristic_locus → σ → ZMod (p ^ n)}
    (hG : siegel_uniformization_1 G) (x : W.M.F) :
    ∑ i ∈ s, matrix_family_bilinear_form x (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (A i) G) ≤ matrix_family_bilinear_form x (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cone_bound_zero S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, com_125.nonnegative_function_family_bound n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact nonnegative_family_bound_sum_1 s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      com_125.Cone.weighted_construction_add S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := MetricCone.pairing_box_add_of_opposite x (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (A j) G) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open com_125.Cone Had_100 in
private theorem prime_power_bound_mono {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, com_125.nonnegative_function_family_bound n (A q)) (hB : ∀ q, com_125.nonnegative_function_family_bound n (B q))
    (hAB : ∀ q m, ∀ μ ∈ ima_100 p, A q m μ ≤ B q m μ) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type}
    {V : characteristic_locus → Γ} (hV : Loc V) {Y : W.M.F} (hY : bou_100 V Y) :
    matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A E) Y ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ ima_100 p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := equivariant_of_nonnegative_bounds S hA
  have hy := equivariant_of_nonnegative_bounds S hB
  have hle : Le (homogeneous_mem_span_of_degree_gt S n A) (homogeneous_mem_span_of_degree_gt S n B) := tower_pow_le S hA hB hAB
  have definable_irreducible_chart_criterion : Le (homogeneous_mem_span_of_degree_gt S n B) fun F => ρ • witt_lift_matrix_condition W F := family_le_scaled_matrix S hB hρ
  have h_loc_7969 : Le (homogeneous_mem_span_of_degree_gt S n B) (homogeneous_mem_span_of_degree_gt S n B) := tower_pow_le S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_le_6567 : DependsOn (exi_114 E V) ((I₁ ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union hI₁ hI₂
  obtain ⟨C, J, h_loc_5449, hC, h_le_3681⟩ := finsupp_dual_coordinate_relation (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_loc_21180 : DependsOn C (J : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_le_3681
  have h_loc_12679 : Indep C (exi_114 E V) := indep_of_disjoint_supports h_loc_21180 h_le_6567 h_loc_5449.symm
  have hCE : Indep C E :=
    h_loc_12679.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.observable_relation_prime_power_zero_one E V)
  have h_loc_16063 : Indep C V :=
    h_loc_12679.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.coordinate_pair_relation E V)
  have h_loc_8149 : siegel_uniformization_1 (exi_114 C E) := uniform_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', h_arg_14139⟩ : ∃ A' : characteristic_locus → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : siegel_uniformization_1 (exi_114 A' C) := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_8149.swap (fun c => -c)
    rw [h_arg_14139]
    simpa only [sub_eq_add_neg] using h
  have hA' : siegel_uniformization_1 A' := hAC.exists_level_three_translate
  have h_loc_1434 : Indep A' C := hAC.alg_100
  have h_loc_11892 : Indep E C := hCE.symm
  have h_loc_24948 : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [h_arg_14139]
    exact add_sub_cancel (C ω) (E ω)
  have h_loc_9647 : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [h_arg_14139]
    exact sub_add_cancel (E ω) (C ω)
  have h_loc_14945 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n B A') := hy.preserved_under_nonneg_shift A' hA'
  have h_loc_1680 : bou_100 A' (homogeneous_mem_span_of_degree_gt S n B A') := hy.eqv.exists_base_coordinates_of_galois_stable_line hA'
  have h_loc_49 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n B E) := hy.preserved_under_nonneg_shift E hE
  have h_loc_20365 : bou_100 E (homogeneous_mem_span_of_degree_gt S n B E) := hy.eqv.exists_base_coordinates_of_galois_stable_line hE
  have h_loc_10562 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n A C) := hu.preserved_under_nonneg_shift C hC
  have hfC : bou_100 C (homogeneous_mem_span_of_degree_gt S n A C) := hu.eqv.exists_base_coordinates_of_galois_stable_line hC
  have h_mem_2065 : bou_100 C (ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hC.1) ρ
  have h1 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A E) Y ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A E ⊞₂ homogeneous_mem_span_of_degree_gt S n B A') Y := by
    have hb := MetricCone.pairing_box_add_of_opposite Y (homogeneous_mem_span_of_degree_gt S n A E) (homogeneous_mem_span_of_degree_gt S n B A')
    have hp := bilinear_form_nonneg_of_equivariant hy h_loc_7969 hA' (hY.parameter_condition_of_local ⟨I₂, hI₂⟩)
    rw [MetricCone.matrix_family_pairing_comm Y (homogeneous_mem_span_of_degree_gt S n A E), MetricCone.matrix_family_pairing_comm Y (homogeneous_mem_span_of_degree_gt S n B A'), MetricCone.matrix_family_pairing_comm Y] at hb
    linarith
  have h2 : homogeneous_mem_span_of_degree_gt S n A E ⊞₂ homogeneous_mem_span_of_degree_gt S n B A' = homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B A' := by
    have h := hle C A' hAC.swap
    rw [h_loc_24948] at h
    exact h
  have h0 : matrix_family_bilinear_form (ρ • witt_lift_matrix_condition W C) Y = 0 :=
    bilinear_form_eq_zero_of_indep h_loc_16063 (mem_polar_cone_1.smul (mem_polar_cone_of_local hC.1) ρ) h_mem_2065 hY
  have h3 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B A') Y ≤
      matrix_family_bilinear_form ((homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B A') ⊞₂ ρ • witt_lift_matrix_condition W C) Y := by
    have hb := MetricCone.pairing_box_add_of_opposite Y (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B A') (ρ • witt_lift_matrix_condition W C)
    rw [MetricCone.matrix_family_pairing_comm Y (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B A'), MetricCone.matrix_family_pairing_comm Y (ρ • witt_lift_matrix_condition W C),
      MetricCone.matrix_family_pairing_comm Y] at hb
    linarith
  have e1 : (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ homogeneous_mem_span_of_degree_gt S n B A') ⊞₂ ρ • witt_lift_matrix_condition W C =
      homogeneous_mem_span_of_degree_gt S n A C ⊞₂ (homogeneous_mem_span_of_degree_gt S n B A' ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    rw [MetricCone.binary_sum_comm (homogeneous_mem_span_of_degree_gt S n A C) (homogeneous_mem_span_of_degree_gt S n B A'), ← (indep_dist_and_assoc h_loc_1434 h_loc_14945 h_loc_1680 hfC h_mem_2065).2]
    exact ModularMeasure_3.independent_parameter_bound h_loc_1434 h_loc_14945 h_loc_1680 hfC h_mem_2065
  have e2 : homogeneous_mem_span_of_degree_gt S n B A' ⊞₂ ρ • witt_lift_matrix_condition W C = homogeneous_mem_span_of_degree_gt S n B E ⊞₂ ρ • witt_lift_matrix_condition W C := by
    have h := independent_shift_identity hy.eqv definable_irreducible_chart_criterion hA' h_loc_1434 id
    rw [h_loc_9647] at h
    exact h.symm
  have spe_100 : homogeneous_mem_span_of_degree_gt S n A C ⊞₂ (homogeneous_mem_span_of_degree_gt S n B E ⊞₂ ρ • witt_lift_matrix_condition W C) =
      homogeneous_mem_span_of_degree_gt S n B E ⊞₂ (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C) :=
    (ModularMeasure_3.independent_parameter_bound h_loc_11892 h_loc_49 h_loc_20365 hfC h_mem_2065).symm
  have h_le_5388 : witt_lift_matrix_condition W C = witt_lift_matrix_condition W (fin_110 J) :=
    (FilteredNilpotentGenerators.Is.top h_le_3681).symm.trans
      (FilteredNilpotentGenerators.Is.top ((FiniteMeasureModels.is_iff_ker_eq).2 (ker_finite_coordinate_projection J)))
  have hX : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    have hk := supported_on_variables.the_104 (W := W) (hfC.supported_on_of_depends_on h_loc_21180)
    have h_loc_4997 : is_admissible_point (witt_lift_matrix_condition W (fin_110 J)) :=
      ⟨J, (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection J)).supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on J)⟩
    have h := (polar_cone_add_smul_pair (finite_coordinate_compatible_pair J) ⟨mem_polar_cone_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J), h_loc_4997⟩
      ⟨FiniteWeights_1.finite_coordinate_mem_polar J, ⟨J, FiniteWeights_1.supported_on_finite_coordinates J⟩⟩ h_loc_10562 hk ρ).1
    rw [h_le_5388]
    exact h
  have h_loc_17986 : bou_100 C (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.exists_uniform_witt_bound_1 hfC h_mem_2065
  have h5 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B E ⊞₂ (homogeneous_mem_span_of_degree_gt S n A C ⊞₂ ρ • witt_lift_matrix_condition W C)) Y = matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n B E) Y := by
    rw [MetricCone.binary_sum_comm]
    exact PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_12679 hX h_loc_17986 (h_loc_20365.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one E V))
      (hY.mono (FiniteMeasureModels.coordinate_pair_relation E V))
  rw [h2] at h1
  rw [e1, e2, spe_100, h5] at h3
  linarith

def marked_fiber_measure (n : ℕ) (t : SignOrderData r) (Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : marked_geometric_fiber) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u

def sign_order_of_set (r : ℕ) (U : Set ℝ) : SignOrderData r := fun i => com_125.bal_100 (r - (i : ℕ)) U

def sign_order_data_of_set (r : ℕ) (U : Set ℝ) : SignOrderData r := fun _ => com_125.bal_100 r U


private def augmented_block_matrix_1 (u : marked_geometric_fiber) (t : SignOrderData r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def uncurry_residue_family {n : ℕ} (u : marked_geometric_fiber) (Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    characteristic_locus → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def residue_shift_equiv_1 {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := exists_unique_power_series_lift s
  invFun := exists_unique_power_series_lift (-s)
  left_inv z := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, neg_add_cancel, matrix_factor_zero, Matrix.one_mulVec]
  right_inv z := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

private theorem uniformization_marked_fiber {n : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (u : marked_geometric_fiber) :
    siegel_uniformization_1 (uncurry_residue_family u Z) := by
  cases u with
  | none =>
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 (Equiv.piCongrRight fun _ : Fin κ => residue_shift_equiv_1 r (v : ZMod (p ^ n)))
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem matrix_weight_family_bound {n : ℕ} {t : SignOrderData r} (ht : sign_order_condition_1 n t) (u : marked_geometric_fiber) (q : Fin κ × Fin (r + 1)) :
    com_125.nonnegative_function_family_bound n (augmented_block_matrix_1 u t q) := by
  cases u <;> exact ht _

private theorem homogeneous_matrix_transform {n : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {t : SignOrderData r}
    (ht : sign_order_condition_1 n t) (u : marked_geometric_fiber) :
    marked_fiber_measure S n t Z u = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (augmented_block_matrix_1 u t) (uncurry_residue_family u Z) := by
  classical
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun q ω => uncurry_residue_family u Z ω q) (uniformization_marked_fiber int_109 u)
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  rw [AdditivePairingCone.sum_character_prod_type h_arg_13434 fun q => hmem q _ (com_125.Cone.cone_of_nonnegative_family S (matrix_weight_family_bound ht u q))]
  cases u <;> rfl

theorem family_bound_component {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    com_125.nonnegative_function_family_bound n (com_125.bal_100 m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold com_125.bal_100
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold com_125.bal_100
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold com_125.bal_100
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold com_125.bal_100
    simp [show ¬ j < m by omega]

theorem balanced_indices_estimate_le_one_1 (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : com_125.bal_100 m U j μ ≤ 1 := by
  unfold com_125.bal_100
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem sign_order_condition_sum {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → SignOrderData r} (ht : ∀ i ∈ s, sign_order_condition_1 n (t i)) :
    sign_order_condition_1 n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact nonnegative_family_bound_sum_1 s fun j hj => ht j hj i

theorem sum_marked_fiber_pairing {n : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {ι : Type}
    (s : Finset ι) {t : ι → SignOrderData r} (ht : ∀ i ∈ s, sign_order_condition_1 n (t i)) (u : marked_geometric_fiber) (x : W.M.F) :
    ∑ i ∈ s, matrix_family_bilinear_form x (marked_fiber_measure S n (t i) Z u) ≤ matrix_family_bilinear_form x (marked_fiber_measure S n (∑ i ∈ s, t i) Z u) := by
  have hrows : augmented_block_matrix_1 u (∑ i ∈ s, t i) = ∑ i ∈ s, augmented_block_matrix_1 (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [augmented_block_matrix_1, Finset.sum_apply]
  calc ∑ i ∈ s, matrix_family_bilinear_form x (marked_fiber_measure S n (t i) Z u)
      = ∑ i ∈ s, matrix_family_bilinear_form x (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (augmented_block_matrix_1 u (t i)) (uncurry_residue_family u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [homogeneous_matrix_transform S int_109 (ht i hi) u]
    _ ≤ matrix_family_bilinear_form x (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (∑ i ∈ s, augmented_block_matrix_1 u (t i)) (uncurry_residue_family u Z)) :=
        sum_uniform_residue_bound S s (fun i hi q => matrix_weight_family_bound (ht i hi) u q) (uniformization_marked_fiber int_109 u) x
    _ = matrix_family_bilinear_form x (marked_fiber_measure S n (∑ i ∈ s, t i) Z u) := by
        rw [homogeneous_matrix_transform S int_109 (sign_order_condition_sum s ht) u, hrows]

theorem uniform_weight_comparison {n : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {a b : SignOrderData r}
    (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) (hab : ∀ i j, ∀ μ ∈ ima_100 p, a i j μ ≤ b i j μ) {Γ : Type} {V : characteristic_locus → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : bou_100 V Y) :
    matrix_family_bilinear_form Y (marked_fiber_measure S n a Z (some 0)) ≤ matrix_family_bilinear_form Y (marked_fiber_measure S n b Z (some 0)) := by
  rw [homogeneous_matrix_transform S int_109 ha, homogeneous_matrix_transform S int_109 hb, matrix_family_pairing_comm Y, matrix_family_pairing_comm Y]
  exact prime_power_bound_mono S (matrix_weight_family_bound ha (some 0)) (matrix_weight_family_bound hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (uniformization_marked_fiber int_109 _) hV hY

theorem marked_fiber_weight_bound {n : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {t : SignOrderData r}
    (ht : sign_order_condition_1 n t) {η : ℕ → ℝ → ℝ≥0} (hη : com_125.nonnegative_function_family_bound n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : marked_geometric_fiber)
    {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V) {Y : W.M.F} (hY : bou_100 V Y) :
    matrix_family_bilinear_form Y (marked_fiber_measure S n t Z u) ≤ matrix_family_bilinear_form Y (marked_fiber_measure S n (fun _ => η) Z (some 0)) := by
  have hc : sign_order_condition_1 n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have h_lt_1098 : ∀ k, siegel_uniformization_1 fun ω => Z ω k := fun k =>
    int_109.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have ind_103 : marked_fiber_measure S n (fun _ => η) Z u = marked_fiber_measure S n (fun _ => η) Z (some 0) := by
    unfold marked_fiber_measure
    congr 1
    funext k
    rw [residue_weight_eq_of_constant_order S hc (fun _ => rfl) (h_lt_1098 k) u, residue_weight_eq_of_constant_order S hc (fun _ => rfl) (h_lt_1098 k) (some 0)]
  rw [← ind_103, homogeneous_matrix_transform S int_109 ht, homogeneous_matrix_transform S int_109 hc, matrix_family_pairing_comm Y, matrix_family_pairing_comm Y]
  refine prime_power_bound_mono S (matrix_weight_family_bound ht _) (matrix_weight_family_bound hc _) (fun q m μ _ => ?_) (uniformization_marked_fiber int_109 _) hV hY
  cases u <;> exact hle _ _ _

end ExtendedRiemannHypothesis_1.Filter.NormalizedActionData
