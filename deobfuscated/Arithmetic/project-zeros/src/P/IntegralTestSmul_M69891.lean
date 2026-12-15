module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteDistribution_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem integral_test_smul (g : residue_coordinate_space) (x : W.M.F) : isi_100 (g • x) = isi_100 x := by
  unfold isi_100
  conv_lhs => rw [← pri_109 (X := W.M.F) g]
  exact dist_smul g x 0

theorem norm_eq_valuation_matrix_norm {A : characteristic_locus → Γ} {A₀ : characteristic_locus → Δ} (hu : siegel_uniformization_1 (exi_114 A A₀)) :
    ∃ N : W.M.F, witt_lift_matrix_condition W A = witt_lift_matrix_condition W (exi_114 A A₀) ⊞₂ N ∧ isi_100 N = isi_100 (witt_lift_matrix_condition W A₀) := by
  obtain ⟨B, hB⟩ := siegel_uniformization_1.exists_filtered_generators hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := FilteredNilpotentGenerators.exists_uniform_indep_residue_pair hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : witt_lift_matrix_condition W A = g • witt_lift_matrix_condition W (fin_110 I₁) := by
    rw [← h1.top, ← FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := W) (⟨g, I₁⟩ : FilteredNilpotentGenerators)]
    unfold FilteredNilpotentGenerators.top; rw [v1]
  have e2 : witt_lift_matrix_condition W A₀ = g • witt_lift_matrix_condition W (fin_110 I₂) := by
    rw [← h2.top, ← FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := W) (⟨g, I₂⟩ : FilteredNilpotentGenerators)]
    unfold FilteredNilpotentGenerators.top; rw [v2]
  have e : witt_lift_matrix_condition W (exi_114 A A₀) = g • witt_lift_matrix_condition W (fin_110 (I₁ ∪ I₂)) := by
    rw [← hB.top, ← FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := W) (⟨g, I₁ ∪ I₂⟩ : FilteredNilpotentGenerators)]
    unfold FilteredNilpotentGenerators.top; rw [v]
  refine ⟨g • finite_coordinate_element W I₂, ?_, ?_⟩
  · rw [e1, e, ← smul_box_add, ← residue_reindex_of_coordinate_agreement hd]
  · rw [integral_test_smul, e2, integral_test_smul]
    have h1 := (finite_coordinate_integrable_and_norm_sq (W := W) I₂).2
    have h2 := local_value_sq_eq (W := W) (loc_finite_coordinate_projection I₂)
    exact (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (h1.trans h2.symm)

theorem valuation_matrix_norm_sq_expansion {A : characteristic_locus → Γ} {A₀ : characteristic_locus → Δ} (hu : siegel_uniformization_1 (exi_114 A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (filtration_level_condition_bounded_filtration_map A (G ⊞₂ ρ • witt_lift_matrix_condition W A₀)) (witt_lift_matrix_condition W A) ^ 2 ≤
      isi_100 G ^ 2 + isi_100 (witt_lift_matrix_condition W A) ^ 2 - 2 * (matrix_family_bilinear_form G (witt_lift_matrix_condition W (exi_114 A A₀)) - matrix_family_bilinear_form G (witt_lift_matrix_condition W A₀)) + isi_100 G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := uniform_pair_iff.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, h_le_7275⟩ := norm_eq_valuation_matrix_norm (W := W) hu
  obtain ⟨hP, hP0⟩ := independent_sum_and_orthogonality (W := W) hi
  set F₀ := witt_lift_matrix_condition W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) A
  have hcc := BoxCone.clo_100 hc.1 hc.2
  have hpr : ∀ u, filtration_level_condition_bounded_filtration_map A u = proj {y : W.M.F | bou_100 A y} u := fun u => rfl
  have hfix : bou_100 A₀ (ρ • F₀) := fun g hg => by
    rw [residue_smul_comm, bounded_parameter_set_of_loc hl₀ g hg]
  have h0 : filtration_level_condition_bounded_filtration_map A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [zero_box_add_1, bounded_filtration_map_projection hi hfix]
    exact (mem_polar_cone_iff_pairing_eq_zero _).1 (mem_polar_cone_1.smul (mem_polar_cone_of_local hl₀) ρ)
  have hy : isi_100 (filtration_level_condition_bounded_filtration_map A z) ≤ isi_100 G := by
    have h1 := (lipschitz_with_proj hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := dist_translate_scaled_sum G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold isi_100
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have h_loc_22416 : matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 A A₀)) F₀ = isi_100 F₀ ^ 2 := by
    have h3 : matrix_family_bilinear_form F₀ (witt_lift_matrix_condition W A) = 0 := by rw [matrix_family_pairing_comm]; exact hP0
    rw [hP, matrix_family_pairing_comm, binary_sum_comm, show matrix_family_bilinear_form F₀ (F₀ ⊞₂ witt_lift_matrix_condition W A) = (isi_100 F₀ ^ 2 + isi_100 (F₀ ⊞₂ witt_lift_matrix_condition W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ witt_lift_matrix_condition W A) ^ 2) / 2 from rfl, norm_add_sq_1, h3, dist_add_right_1]
    ring
  have h_loc_3506 : matrix_family_bilinear_form G (witt_lift_matrix_condition W (exi_114 A A₀)) + ρ * isi_100 F₀ ^ 2 ≤ matrix_family_bilinear_form z (witt_lift_matrix_condition W (exi_114 A A₀)) := by
    have h := pairing_box_add_of_opposite (witt_lift_matrix_condition W (exi_114 A A₀)) G (ρ • F₀)
    rw [matrix_family_bilinear_form_smul_right, h_loc_22416] at h
    rw [matrix_family_pairing_comm z, matrix_family_pairing_comm G]; exact h
  set g := isi_100 G with hg
  set s := isi_100 F₀ with hs
  set i := matrix_family_bilinear_form G F₀ with hi'
  have hg0 : 0 ≤ g := matrix_norm_nonneg _
  have hs0 : 0 ≤ s := matrix_norm_nonneg _
  have h_lt_505 : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := abs_bilinear_form_le_1 _ _
  have hz2 : isi_100 z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have height_pair_one : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have exc_101 : 0 ≤ t := by positivity
  have hlo_118 : 0 ≤ ρ * s ^ 2 + i + t := by
    have mul_vec_mem_kernel : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos h_lt_505 h_lt_505]
  have hzs : isi_100 z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (isi_100 z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (isi_100 z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [height_pair_one]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [matrix_norm_nonneg z, sq_nonneg (isi_100 z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (matrix_norm_nonneg z) hs0]
  have h_le_7404 : -(ρ * s ^ 2 + i + t) ≤ matrix_family_bilinear_form z N := by
    have h := abs_bilinear_form_le_1 z N
    rw [h_le_7275] at h
    linarith [(abs_le.1 h).1]
  have h_analytic_18 : matrix_family_bilinear_form G (witt_lift_matrix_condition W (exi_114 A A₀)) - i - t ≤ matrix_family_bilinear_form z (witt_lift_matrix_condition W A) := by
    have h := pairing_box_add_of_opposite z (witt_lift_matrix_condition W (exi_114 A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (closed_cone_projection_spec hc.1 hc.2 z).2.2.2.2 (witt_lift_matrix_condition W A) (bounded_parameter_set_of_loc hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : isi_100 (filtration_level_condition_bounded_filtration_map A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) hy 2
  have h_loc_16547 : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [h_loc_16547]
  nlinarith [hpc, hy2, h_analytic_18]

end ExtendedRiemannHypothesis_1.Filter.FiniteDistribution_1
