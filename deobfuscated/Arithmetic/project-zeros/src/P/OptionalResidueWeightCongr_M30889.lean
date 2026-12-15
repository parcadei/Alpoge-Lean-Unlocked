module
public import P.NonnegativeBoundProfile_M19487
public import P.PairingResidueWeights_M05742
public import P.MatrixFactorZero_M50049
public import P.ConeOfNonnegativeFamily_M90789
public import P.ModularEstimateOfDomination_M58996
public import P.UniformizationRowSum_M01645
public import P.HomogeneousFormBound_M62594
public import P.FinsetSumCharacterCongr_M50030
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.FiniteCoordinateProjectionDependsOn_M61418
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.OrthogonalCoordinateConditions

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem prime_power_shift_family_bound {u : (characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (u E)) (hfix : ∀ E, siegel_uniformization_1 E → bou_100 E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : nonnegative_function_family_bound n η) {ρ : ℝ≥0} (h_loc_913 : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 (exi_114 E D') →
      u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) D')
    {E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : bou_100 V Y) :
    matrix_family_bilinear_form (u E) Y ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_le_6567 : DependsOn (exi_114 E V) ((I₁ ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union hI₁ hI₂
  obtain ⟨C, J, h_loc_5449, hC, h_le_3681⟩ := finsupp_dual_coordinate_relation (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_loc_21180 : DependsOn C (J : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_le_3681
  have h_loc_12679 : Indep C (exi_114 E V) := indep_of_disjoint_supports h_loc_21180 h_le_6567 h_loc_5449.symm
  have hCE : Indep C E :=
    h_loc_12679.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.observable_relation_prime_power_zero_one E V)
  have h_loc_16063 : Indep C V :=
    h_loc_12679.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.coordinate_pair_relation E V)
  have h_loc_8149 : siegel_uniformization_1 (exi_114 C E) := uniform_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_arg_14139⟩ : ∃ A : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have h_loc_3018 : siegel_uniformization_1 (exi_114 A E) := by
    have h := siegel_uniformization_1.finite_polynomial_system_estimate h_loc_8149 (fun e => Equiv.subLeft e)
    rw [h_arg_14139]
    simpa only [Equiv.subLeft_apply] using h
  have h_loc_3274 : siegel_uniformization_1 (exi_114 E A) := h_loc_3018.swap
  have hAC : siegel_uniformization_1 (exi_114 A C) := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_8149.swap (fun c => -c)
    rw [h_arg_14139]
    simpa only [sub_eq_add_neg] using h
  have hA : siegel_uniformization_1 A := hAC.exists_level_three_translate
  have h_loc_1434 : Indep A C := hAC.alg_100
  have h_loc_11892 : Indep E C := hCE.symm
  have h_loc_9105 : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [h_arg_14139]
    exact sub_sub_cancel (E ω) (C ω)
  have h_loc_9647 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [h_arg_14139]
    exact sub_add_cancel (E ω) (C ω)
  have h_loc_13900 := equivariant_of_nonnegative_bounds S (fun _ : Fin (r + 1) => hη)
  have h_loc_14945 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) := h_loc_13900.preserved_under_nonneg_shift A hA
  have h_loc_1680 : bou_100 A (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) := h_loc_13900.eqv.exists_base_coordinates_of_galois_stable_line hA
  have h_loc_49 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n (fun _ => η) E) := h_loc_13900.preserved_under_nonneg_shift E hE
  have h_loc_20365 : bou_100 E (homogeneous_mem_span_of_degree_gt S n (fun _ => η) E) := h_loc_13900.eqv.exists_base_coordinates_of_galois_stable_line hE
  have h_loc_10562 : mem_polar_cone_1 (u C) := hN C hC
  have hfC : bou_100 C (u C) := hfix C hC
  have h_mem_2065 : bou_100 C (ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hC.1) ρ
  have h_le_2083 : ∀ α, siegel_uniformization_1 fun ω => A ω α :=
    fun α => ((joint_iff_marginals_and_independence (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) Y := by
    rw [MetricCone.matrix_family_pairing_comm]
    refine le_trans ?_ (sum_bilinear_form_le _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [MetricCone.matrix_family_pairing_comm]
    exact pairing_increments_nonneg S hη (h_le_2083 α) (hY.parameter_condition_of_local ⟨I₂, hI₂⟩)
  have h1 : matrix_family_bilinear_form (u E) Y ≤ matrix_family_bilinear_form (u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) Y := by
    have hb := MetricCone.pairing_box_add_of_opposite Y (u E) (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A)
    rw [MetricCone.matrix_family_pairing_comm Y (u E), MetricCone.matrix_family_pairing_comm Y (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A), MetricCone.matrix_family_pairing_comm Y] at hb
    linarith
  have h2 : u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A = u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A := by
    have hd := hshift E A h_loc_3274
    rw [h_loc_9105] at hd
    exact hd
  have h3 : matrix_family_bilinear_form (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) Y ≤
      matrix_family_bilinear_form ((u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) ⊞₂ ρ • witt_lift_matrix_condition W C) Y := by
    have hb := MetricCone.pairing_box_add_of_opposite Y (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) (ρ • witt_lift_matrix_condition W C)
    have h0 : matrix_family_bilinear_form (ρ • witt_lift_matrix_condition W C) Y = 0 := bilinear_form_eq_zero_of_indep h_loc_16063 (mem_polar_cone_1.smul (mem_polar_cone_of_local hC.1) ρ) h_mem_2065 hY
    rw [MetricCone.matrix_family_pairing_comm Y (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A), MetricCone.matrix_family_pairing_comm Y (ρ • witt_lift_matrix_condition W C),
      MetricCone.matrix_family_pairing_comm Y] at hb
    linarith
  have e1 : (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) A) ⊞₂ ρ • witt_lift_matrix_condition W C =
      u C ⊞₂ (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    rw [MetricCone.binary_sum_comm (u C) (homogeneous_mem_span_of_degree_gt S n (fun _ => η) A), ← (indep_dist_and_assoc h_loc_1434 h_loc_14945 h_loc_1680 hfC h_mem_2065).2]
    exact ModularMeasure_3.independent_parameter_bound h_loc_1434 h_loc_14945 h_loc_1680 hfC h_mem_2065
  have e2 : homogeneous_mem_span_of_degree_gt S n (fun _ => η) A ⊞₂ ρ • witt_lift_matrix_condition W C = homogeneous_mem_span_of_degree_gt S n (fun _ => η) E ⊞₂ ρ • witt_lift_matrix_condition W C := by
    have h := family_le_scaled_matrix S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => h_loc_913 0 μ) A C hAC
    rw [h_loc_9647] at h
    exact h.symm
  have spe_100 : u C ⊞₂ (homogeneous_mem_span_of_degree_gt S n (fun _ => η) E ⊞₂ ρ • witt_lift_matrix_condition W C) =
      homogeneous_mem_span_of_degree_gt S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • witt_lift_matrix_condition W C) :=
    (ModularMeasure_3.independent_parameter_bound h_loc_11892 h_loc_49 h_loc_20365 hfC h_mem_2065).symm
  have h_le_5388 : witt_lift_matrix_condition W C = witt_lift_matrix_condition W (fin_110 J) :=
    (FilteredNilpotentGenerators.Is.top h_le_3681).symm.trans
      (FilteredNilpotentGenerators.Is.top ((FiniteMeasureModels.is_iff_ker_eq).2 (ker_finite_coordinate_projection J)))
  have hX : mem_polar_cone_1 (u C ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    have hk := supported_on_variables.the_104 (W := W) (hfC.supported_on_of_depends_on h_loc_21180)
    have h_loc_4997 : is_admissible_point (witt_lift_matrix_condition W (fin_110 J)) :=
      ⟨J, (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection J)).supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on J)⟩
    have h := (polar_cone_add_smul_pair (finite_coordinate_compatible_pair J) ⟨mem_polar_cone_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J), h_loc_4997⟩
      ⟨FiniteWeights_1.finite_coordinate_mem_polar J, ⟨J, FiniteWeights_1.supported_on_finite_coordinates J⟩⟩ h_loc_10562 hk ρ).1
    rw [h_le_5388]
    exact h
  have h_loc_17986 : bou_100 C (u C ⊞₂ ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.exists_uniform_witt_bound_1 hfC h_mem_2065
  have h5 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • witt_lift_matrix_condition W C)) Y = matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => η) E) Y := by
    rw [MetricCone.binary_sum_comm]
    exact PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_12679 hX h_loc_17986 (h_loc_20365.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one E V))
      (hY.mono (FiniteMeasureModels.coordinate_pair_relation E V))
  rw [e1, e2, spe_100, h5] at h3
  rw [h2] at h1
  linarith

def residue_shift_equiv_1 (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := exists_unique_power_series_lift s
  invFun := exists_unique_power_series_lift (-s)
  left_inv x := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, neg_add_cancel, matrix_factor_zero, Matrix.one_mulVec]
  right_inv x := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

theorem siegel_uniformization_of_paired_embeddings (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := siegel_uniformization_1.finite_polynomial_system_estimate h (fun _ => e)
  have h2 := siegel_uniformization_1.finite_polynomial_system_estimate h1.swap (fun _ => e)
  exact h2.swap

theorem optional_residue_weight_congr {t : SignOrderData r} (ht : sign_order_condition_1 n t) {η : ℕ → ℝ → ℝ≥0} (hη : nonnegative_function_family_bound n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : marked_geometric_fiber) (E D' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n))
    (h_le_1681 : siegel_uniformization_1 (exi_114 E D')) :
    optional_residue_weight S n t E v ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) D' =
      optional_residue_weight S n t (fun o => E o - D' o) v ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => η) D' := by
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o => E o - D' o) D') := by
    have h' := siegel_uniformization_1.siegel_uniformization_add_right_function h_le_1681 (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : siegel_uniformization_1 D' := h_loc_7251.swap.exists_level_three_translate
  cases v with
  | none =>
    have hL := tower_pow_le S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ h_loc_7251
    simp only [sub_add_cancel] at hL
    simp only [optional_residue_weight, signed_theta_value]
    exact hL
  | some v =>
    have h_loc_17807 : sign_order_condition_1 n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := residue_weight_eq_of_constant_order S h_loc_17807 (fun _ => rfl) hD (some v)
    have hp := siegel_uniformization_of_paired_embeddings (residue_shift_equiv_1 (r := r) (v : ZMod (p ^ n))) h_loc_7251
    have hL := tower_pow_le S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [residue_shift_equiv_1, Equiv.coe_fn_mk, exists_unique_power_series_lift, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [optional_residue_weight, theta_signed_value, exists_unique_power_series_lift] at hc ⊢
    rw [← hc]
    exact hL

theorem local_parameter_bound (int_109 : siegel_uniformization_1 Z) {t : SignOrderData r} (ht : sign_order_condition_1 n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : com_125.nonnegative_function_family_bound n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : marked_geometric_fiber) {Γ : Type} {V : characteristic_locus → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : bou_100 V Y) :
    matrix_family_bilinear_form (optional_residue_weight S n t Z u) Y ≤ matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact prime_power_shift_family_bound S (u := fun E => optional_residue_weight S n t E u) (fun E hE => residue_weight_mem_polar_cone S ht hE u)
    (fun E hE => bounded_optional_residue_weight S ht hE u) hη hρ (optional_residue_weight_congr S ht hη hle u) int_109 hV hY

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.OrthogonalCoordinateConditions
