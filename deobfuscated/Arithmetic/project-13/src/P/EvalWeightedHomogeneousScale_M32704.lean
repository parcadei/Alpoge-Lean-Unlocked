import P.AdmissibleScale_M54950

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace modular_prime_bound_1

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem pairing_add_of_complementary (x y : X) : matrix_family_bilinear_form x (x ⊞₂ y) = isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  rw [matrix_family_bilinear_form, norm_add_sq_1, dist_add_right_1, matrix_family_bilinear_form]; ring

theorem dist_add_double_sq (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral x y, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (x ⊞₂ y) x,
      pairing_add_of_complementary]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type}

theorem polar_comparison_of_independence {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : mem_polar_cone_1 a)
    (hb : mem_polar_cone_1 b)
    (hab : mem_polar_cone_1 (a ⊞₂ b)) (fa : bou_100 Z a) (fb : bou_100 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') =
        matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' := by
  obtain ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  have flat := additive_pairing_cone_pair a b
  refine (dist_sum_sq_eq_of_box_cone (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.exists_common_exceptional_integer hB')
      (hy'.exists_common_exceptional_integer hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨polar_cone_smul_add ha hb hab (fun q hq =>
      ⟨ha.bilinear_form_eq_zero_of_polar (fa.parameter_condition_of_loc h.1) hq, hb.bilinear_form_eq_zero_of_polar (fb.parameter_condition_of_loc h.1) hq⟩) c d,
    (box_cone_and_is_closed B).1.box _ ((box_cone_and_is_closed B).1.smul c _ (fa.on hB)) _ ((box_cone_and_is_closed B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem siegel_uniformization_neg_swap {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    siegel_uniformization_1 (exi_114 (fun ω => -E₂ ω) (homogeneous_gluing_base_change E₁ E₂ 0)) := by
  have := FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [homogeneous_gluing_base_change, exi_114]

theorem gluing_trace_uniformization {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    siegel_uniformization_1 (exi_114 E₂ (homogeneous_gluing_base_change E₁ E₂ (-1))) ∧ siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ 0) (homogeneous_gluing_base_change E₁ E₂ (-1))) := by
  obtain ⟨h_loc_23199, finite_index_system_data, ind⟩ := uniform_pair_iff.1 (ScaledFiltrationCompatibility.uniformization_shear_3 h (-1))
  obtain ⟨eval_det_mul_det_mem, indA⟩ := FiniteWeights_9.shift finite_index_system_data ind.symm fun c => c
  have e : (fun ω => E₂ ω + homogeneous_gluing_base_change E₁ E₂ (-1) ω) = homogeneous_gluing_base_change E₁ E₂ 0 := funext fun ω => by simp [homogeneous_gluing_base_change]
  rw [e] at eval_det_mul_det_mem indA
  exact ⟨uniform_pair_iff.2 ⟨finite_index_system_data, h_loc_23199, ind.symm⟩, uniform_pair_iff.2 ⟨eval_det_mul_det_mem, h_loc_23199, indA⟩⟩

variable (T : Tow_100 W n l η)

theorem uniformization_filtration_step (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : EquivariantFiltrationAssignment fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (h_loc_12483 : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (σ : ℤ) :
    exists_branched_fibers_and_pullback T j E₁ E₂ 0 ⊞₂ exists_branched_fibers_and_pullback T j E₁ E₂ (-1) =
      scale_tolerance η l • ((T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j (homogeneous_gluing_base_change E₁ E₂ σ)) ⊞₂
              (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (characteristic_locus → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := homogeneous_gluing_base_change E₁ E₂ 0
  set B := homogeneous_gluing_base_change E₁ E₂ (-1)
  obtain ⟨h_loc_9518, hAB⟩ := gluing_trace_uniformization hE
  obtain ⟨u₁, finite_index_system_data, -⟩ := uniform_pair_iff.1 hE
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, h_loc_19567⟩ := uniform_pair_iff.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (siegel_uniformization_neg_swap hE)
    rw [T.neg_invariant j hj.le E₂ finite_index_system_data] at this
    rw [binary_sum_comm, ← this, binary_sum_comm]
    congr 2
    funext ω
    simp [B, homogeneous_gluing_base_change]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ h_loc_9518
    rw [binary_sum_comm, ← this, binary_sum_comm]
    congr 2
    funext ω
    simp [A, homogeneous_gluing_base_change]
  have h₂ := (polar_cone_of_indep h_loc_19567 ((T.equivariant_filtration_of_le (j + 1) hj).preserved_under_nonneg_shift A eval_det_mul_det_mem) ((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift A eval_det_mul_det_mem)
      (hU.preserved_under_nonneg_shift A eval_det_mul_det_mem)
    ((T.equivariant_filtration_of_le (j + 1) hj).eqv.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem) ((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem) ((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199)
    ((T.equivariant_filtration_of_le (j + 1) hj).eqv.exists_base_coordinates_of_galois_stable_line h_loc_23199)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← h_loc_12483 _ _ h_loc_9518]
    congr 2
    funext ω
    simp [A, homogeneous_gluing_base_change]
  have step : ∀ t : ℤ, U (homogeneous_gluing_base_change E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (homogeneous_gluing_base_change E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← h_loc_12483 _ _ (ScaledFiltrationCompatibility.uniformization_shear_3 hE t)]
    congr 2
    funext ω
    simp [homogeneous_gluing_base_change]; ring
  have shift : ∀ m : ℤ, U (homogeneous_gluing_base_change E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [exists_branched_fibers_and_pullback, polynomial_point_condition.scaled_pair_sum, polynomial_point_condition.period_map_at_one]
  rw [← smul_metric_cone_box, h₀, h₁, binary_sum_comm (T.G (j + 1) B), h₂, binary_sum_comm (T.G j B)]
  change scale_tolerance η l • (U A ⊞₂ U B) = scale_tolerance η l • (U (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, binary_sum_comm, hσ]
end Tower

end modular_prime_bound_1

theorem modular_prime_estimate_1 : modular_prime_bound_1 := by
  unfold modular_prime_bound_1 scale_prime_residue_condition
  intro cons p _ _ OrbitChartFamily n j η l S E₁ E₂ σ to_homogeneous_elimination_data h_loc_18252 hj hE
  obtain ⟨hle, hU, h_loc_12483⟩ := cons S to_homogeneous_elimination_data h_loc_18252 hj
  obtain ⟨h_loc_24651, finite_index_system_data, iL⟩ := uniform_pair_iff.1 (ScaledFiltrationCompatibility.uniformization_shear_3 hE σ)
  rw [modular_prime_bound_1.uniformization_filtration_step S.T hj hle hU h_loc_12483 hE σ]
  simp only [exists_branched_fibers_and_pullback, polynomial_point_condition.scaled_pair_sum, polynomial_point_condition.period_map_at_one]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [to_homogeneous_elimination_data.eta_lt_quarter, to_homogeneous_elimination_data.exists_square_decomposition_of_quartic, to_homogeneous_elimination_data.eta_pos]
  have hw : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [to_homogeneous_elimination_data.abs_entry_list_prod_le.1, to_homogeneous_elimination_data.eta_pos]
  have hN : ((scale_tolerance η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have nonarchimedean_sum_le_one_mul := (S.T.norm_sq_and_integrability (j + 1) hj _ h_loc_24651).1
  have nb := (S.T.norm_sq_and_integrability j hj.le _ h_loc_24651).1
  have n₀ := (S.T.norm_sq_and_integrability j hj.le _ finite_index_system_data).1
  have n₁ := (S.T.norm_sq_and_integrability (j + 1) hj _ finite_index_system_data).1
  have h_loc_14802 : dist (S.T.G j (homogeneous_gluing_base_change E₁ E₂ σ)) (S.T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ)) ^ 2 = det_scaled_evaluations_eq_smul η := by
    simpa [cone_interpolate] using (S.T.interpolation_sq_bound j hj 0 ⟨le_rfl, zero_le_one⟩ _ h_loc_24651).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = det_scaled_evaluations_eq_smul η := by
    simpa [cone_interpolate] using (S.T.interpolation_sq_bound j hj 0 ⟨le_rfl, zero_le_one⟩ _ finite_index_system_data).2.2
  have span := fun x x' y y' : S.W.M.F => modular_prime_bound_1.polar_comparison_of_independence (x := x) (x' := x') (y := y)
      (y' := y') iL ((S.T.equivariant_filtration_of_le (j + 1) hj).preserved_under_nonneg_shift _ h_loc_24651) ((S.T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h_loc_24651)
    (hU.preserved_under_nonneg_shift _ h_loc_24651) ((S.T.equivariant_filtration_of_le (j + 1) hj).eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) ((S.T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651)
  have f₀ := (S.T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data
  have fU := hU.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data
  have hq : scale_weight_2 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * det_scaled_evaluations_eq_smul η) := by
    rw [scale_weight_2, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [bilinear_form_smul_invariant, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, modular_prime_bound_1.pairing_add_of_complementary,
      binary_sum_comm (S.T.G (j + 1) E₂), modular_prime_bound_1.pairing_add_of_complementary, matrix_family_bilinear_form, matrix_family_bilinear_form, hN, hq, nonarchimedean_sum_le_one_mul, nb, n₀, n₁, dist_comm,
          h_loc_14802, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (scale_tolerance η l), mul_comm (2 : ℝ≥0), ← smul_smul, MetricCone.dist_smul_smul, smul_metric_cone_box,
        mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((box_cone_and_is_closed_of_bounded_parameters E₂).1.smul 2 _ f₀)).1,
          modular_prime_bound_1.dist_add_double_sq,
      binary_sum_comm (S.T.G (j + 1) E₂), modular_prime_bound_1.dist_add_double_sq, hN, dist_comm, h_loc_14802, d₀]
    ring
end w_arith.E.PrimeResidueEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step)

namespace prime_residue_comparison_1

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := by
  unfold isi_100
  linarith [dist_triangle x y 0]

variable [Had_100 X]

theorem bilinear_error_estimate (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * matrix_family_bilinear_form h q + W ^ 2 * isi_100 q ^ 2 + 2 * W * matrix_family_bilinear_form
        q V := by
  have h₁ := pairing_box_add_of_opposite h (W • q) V
  rw [matrix_family_bilinear_form_smul_right] at h₁
  have h₂ := norm_add_sq_1 (W • q) V
  rw [gauss_valuation_smul, bilinear_form_smul_left, mul_pow] at h₂
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, h₂]
  linarith

theorem uniformization_weighted_bound (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : isi_100 x = ν) (hy : isi_100 y = ν) : isi_100 (x ⊞₂ y) ≤
    2 * ν := by
  have h₁ := norm_add_sq_1 x y
  have h₂ := (le_abs_self _).trans (abs_bilinear_form_le_1 x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [matrix_norm_nonneg (x ⊞₂ y)]

end Cone

theorem le_sqrt_mul_rpow_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem large_degree_power_bounds {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K)
    (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧
        44 * K ≤ L * u := by
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (show 1 ≤ 7 by norm_num)
  have hlo_156 : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have period_coordinates_2 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have h_loc_7572 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have h_lt_325 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, period_coordinates_2, period_coordinates_2.trans (mul_le_mul_of_nonneg_left hu3 h_lt_325)⟩

theorem grid_parameter_estimate {u L K ν D μ S h_arg_2617 grid_data_condition arithmetic_lie_lift : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (h_le_2678 : L * u / 2 ≤ ν) (h_le_8762 : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ h_arg_2617) (hq : h_arg_2617 - grid_data_condition ≤ arithmetic_lie_lift * (3 * u)) (h_loc_6109 : arithmetic_lie_lift ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ grid_data_condition := by
  set M := L * u with h_arg_5284
  set δ := D / (ν - 1) with hδ
  have h_le_6071 : 2 ≤ ν := by nlinarith
  have h_loc_13137 : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have prime_bound_le : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have h_le_5094 : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have h_le_3745 : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ h_arg_2617 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have spe_100 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left h_le_3745 (by linarith)
  have finite_prime_condition_of_max_valuation_diff : arithmetic_lie_lift * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right h_loc_6109 (by linarith)
  have integral_polynomial_hypothesis_of_aux_conditions : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
      mul_le_mul_of_nonneg_left h_le_8762 (by positivity)
  have eval_zero_combination_eq_sq : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left h_le_8762 (by positivity)
  have h_loc_14860 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have differential_control_of_integrality : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [h_arg_5284]; ring
  have field_condition_of_matrix_valuation : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, h_arg_5284]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← h_loc_13137, hB]; ring
  nlinarith

theorem fac_100 {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have h_le_4685 : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have h_ne_zero_699 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le_sqrt_mul_rpow_of_sq_le (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left h_le_4685 (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le_sqrt_mul_rpow_of_sq_le (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem eval_weighted_homogeneous_scale {p n j : ℕ} {t η l : ℝ} (hR : FiniteMeasureScaleBounds p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (exists_balanced_sum_decomposition t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (exists_balanced_sum_decomposition t : ℝ) ∧
    44 * (exists_balanced_sum_decomposition t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (exists_balanced_sum_decomposition t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ scale_weight_2 η l j ∧ scale_weight_2 η l j ≤ lo η l ∧ 0 ≤ residue_scale_1 η l ∧
    residue_scale_1 η l ≤ lo η l ^ 2 * det_scaled_evaluations_eq_smul η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ residue_scale_1 η l ≤
        2 * (lo η l * t⁻¹) ^ 2 ∧
    det_scaled_evaluations_eq_smul η ≤ t⁻¹ ^ 2 ∧ exists_balanced_sum_decomposition t + 2 ≤ p := by
  have exists_group_factorization : polynomial_point_condition.NumberFieldApproximationData η l := polynomial_point_condition.exists_group_factorization hR.par.eta_pos hR.par.eta_lt_quarter (by linarith [hR.par.exists_square_decomposition_of_quartic])
  have h_lt_269 : (0 : ℝ) < t := by linarith [hR.exi_138]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ h_lt_269.ne'
  have h_le_6078 : t ^ 7 ≤ (exists_balanced_sum_decomposition t : ℝ) := Nat.le_ceil _
  have h_loc_14329 : (exists_balanced_sum_decomposition t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_le_352 : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) exists_group_factorization.lower_scale_ge
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := large_degree_power_bounds hR.exi_138 htu h_le_6078 h_loc_14329 h_le_352
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.exi_138]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ det_scaled_evaluations_eq_smul η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ det_scaled_evaluations_eq_smul η := exists_group_factorization.half_le_step
  have hw1 : det_scaled_evaluations_eq_smul η ≤ t⁻¹ ^ 2 := by
    calc det_scaled_evaluations_eq_smul η ≤ η := exists_group_factorization.abs_entry_list_prod_le
      _ = t⁻¹ ^ 2 := hR.width
  have h_lt_325 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have h_le_7826 : t⁻¹ / 2 ≤ √((2 * j + 1) * det_scaled_evaluations_eq_smul η) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have h_le_6549 : √((2 * j + 1) * det_scaled_evaluations_eq_smul η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h_loc_6798 : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul h_loc_6798 hw1 (by linarith) (by linarith)
    nlinarith
  have h_le_2678 : lo η l * t⁻¹ / 2 ≤ scale_weight_2 η l j := by
    have := mul_le_mul_of_nonneg_left h_le_7826 h_lt_325
    rw [scale_weight_2]
    linarith
  have h_le_8762 : scale_weight_2 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left h_le_6549 h_lt_325
    rw [scale_weight_2]
    linarith
  have hD0 : 0 ≤ residue_scale_1 η l := by
    have : 0 ≤ specialize_at_vanishing_parameter η l - lo η l := by unfold specialize_at_vanishing_parameter lo; nlinarith [hR.par.eta_pos, hR.par.exists_square_decomposition_of_quartic]
    exact mul_nonneg h_lt_325 this
  have h_le_1648 : residue_scale_1 η l ≤ lo η l ^ 2 * det_scaled_evaluations_eq_smul η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left exists_group_factorization.len h_lt_325
    have h₂ : η * det_scaled_evaluations_eq_smul η ≤ t⁻¹ ^ 4 := by
      have e : η * det_scaled_evaluations_eq_smul η = t⁻¹ ^ 2 * det_scaled_evaluations_eq_smul η := congrArg (· * det_scaled_evaluations_eq_smul η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [residue_scale_1]
    nlinarith
  have hD : residue_scale_1 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * det_scaled_evaluations_eq_smul η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have h_loc_8746 : exists_balanced_sum_decomposition t + 2 ≤ p := by
    have h_le_6587 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.exi_138]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (exists_balanced_sum_decomposition t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, h_lt_325, h_le_2678, h_le_8762, hD0, h_le_1648, hD, hw1, h_loc_8746⟩

end prime_residue_comparison_1

open prime_residue_comparison_1 in
theorem prime_residue_comparison : prime_residue_comparison_1 := by
  intro hT hH polynomial_degree_bound_of_dimension_and_order h_arg_1292 h_loc_6447 p _ _ OrbitChartFamily n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, h_lt_325, h_le_2678, h_le_8762, hD0, h_le_1648, hD, hw1, h_loc_8746⟩ := eval_weighted_homogeneous_scale hR hj
  have h_lt_269 : (0 : ℝ) < t := by linarith [hR.exi_138]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := scale_weight_2 η l j with hν
  have h_le_6071 : 2 ≤ ν := by nlinarith
  set q := exists_branched_fibers_and_pullback S.T j E₁ E₂ with hq
  have pro_100 := (h_arg_1292 S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR h_le_6071 pro_100
  have h_loc_12196 : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := cone_norm_le_add_dist (q σ) (γ σ)
    rw [(pro_100 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (exists_balanced_sum_decomposition t + 2) → S.W.M.F := fun v => equivariant_prime_family_bound v • q (prime_ideal_extension_step _ v) with ha
  have h_loc_21451 : ∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun v => by
    simp only [ha]
    rw [Mri_100.residue_weight_eq_succ, (pro_100 _).2.1, mul_zero]
  have h_loc_5629 : ∀ v : Fin (exists_balanced_sum_decomposition t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (prime_ideal_extension_step _ v)) := by
    intro v
    have h_loc_15973 := hγ (prime_ideal_extension_step _ v)
    have hqv := (pro_100 (prime_ideal_extension_step _ v)).1
    simp only [ha, equivariant_prime_family_bound]
    split_ifs with wed_100
    · rw [one_smul, dist_comm]
      linarith [h_loc_15973.2.1]
    · have hh := hH (γ (prime_ideal_extension_step _ v)) (q (prime_ideal_extension_step _ v)) (3 / t) ν (by rw [dist_comm]; exact h_loc_15973.2.1)
          (by linarith)
        (by rw [h_loc_15973.1]; linarith)
      rw [hqv, h_loc_15973.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), h_loc_12196]
        nlinarith
      linarith
  have hsum : (2 + (exists_balanced_sum_decomposition t : ℝ) / 2) * ν - ((exists_balanced_sum_decomposition t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (prime_ideal_extension_step _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => h_loc_5629 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := polynomial_degree_bound_of_dimension_and_order a (ν / 2) σ h_loc_8746 fun v wed_100 => by
    simp only [ha, equivariant_prime_family_bound, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [gauss_valuation_smul, (pro_100 _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, equivariant_prime_family_bound, prime_ideal_extension_step]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with h_arg_13208
  obtain ⟨h_loc_4065, h_mem_1413⟩ := h_loc_6447 S σ hR.par hF hj hE
  have h_subset_126 : isi_100 V ≤ 2 * ν := uniformization_weighted_bound _ _ (by linarith) (pro_100 0).1 (pro_100 (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = int_109 p (prime_ideal_extension_step (exists_balanced_sum_decomposition t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have h_loc_6109 : isi_100 h ≤ (2 + (exists_balanced_sum_decomposition t : ℝ) / 2) * ν := by
    have := cone_norm_le_add_dist h V
    linarith
  have hIq : matrix_family_bilinear_form h (γ σ) - matrix_family_bilinear_form h (q σ) ≤ isi_100 h * (3 * t⁻¹) :=
    (pairing_sub_le_dist_mul_norm h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (h_loc_12196 ▸ (hγ σ).2.1) (matrix_norm_nonneg h))
  have h_loc_3318 := (hγ σ).2.2 a h_loc_21451
  rw [← hh] at h_loc_3318
  have hip := grid_parameter_estimate hu0 hu1 hK hM3 hM h_le_2678 h_le_8762 hD0 hD hμ hsum h_loc_3318 hIq h_loc_6109
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (exists_balanced_sum_decomposition t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (exists_balanced_sum_decomposition t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have h_loc_15266 : lie_word_functional_of_graph_condition t = W + 2 := by rw [hW, lie_word_functional_of_graph_condition, add_comm]
  have hA := bilinear_error_estimate h (q σ) V W
  rw [(pro_100 σ).1, h_loc_4065, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((exists_balanced_sum_decomposition t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (exists_balanced_sum_decomposition t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((exists_balanced_sum_decomposition t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have spe_100 := mul_le_mul_of_nonneg_left h_le_1648 (show 0 ≤ (exists_balanced_sum_decomposition t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [h_mem_1413]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have adj_101 : (0 : ℝ) < lie_word_functional_of_graph_condition t := by rw [h_loc_15266]; push_cast; positivity
  have hme_102 : ((lie_word_functional_of_graph_condition t : ℝ≥0) : ℝ) = 2 + (exists_balanced_sum_decomposition t : ℝ) / 2 := by
    rw [h_loc_15266]; push_cast; rw [hWr]; ring
  have hdist : dist h (lie_word_functional_of_graph_condition t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [h_loc_15266, ← smul_add_smul_same]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_translate_scaled_sum (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((lie_word_functional_of_graph_condition t)⁻¹ • h) (q σ) = ((lie_word_functional_of_graph_condition t)⁻¹ : ℝ≥0) * dist h (lie_word_functional_of_graph_condition t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 adj_101).ne' (q σ)]
        rw [MetricCone.dist_smul_smul]
    _ ≤ ((lie_word_functional_of_graph_condition t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (real_residue_estimate t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, hme_102, real_residue_estimate]
        exact fac_100 h_lt_269 rfl hKu (by positivity) h_lt_325 hA' hB

end w_arith.E.PrimeResidueEstimates

end

end
