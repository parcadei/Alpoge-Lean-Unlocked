import P.AdmissibleScale_M54950
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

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
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral x y, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (x ⊞₂ y) x, pairing_add_of_complementary]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type}

theorem polar_comparison_of_independence {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : mem_polar_cone_1 a) (hb : mem_polar_cone_1 b)
    (hab : mem_polar_cone_1 (a ⊞₂ b)) (fa : bou_100 Z a) (fb : bou_100 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' := by
  obtain ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  have flat := additive_pairing_cone_pair a b
  refine (dist_sum_sq_eq_of_box_cone (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.exists_common_exceptional_integer hB') (hy'.exists_common_exceptional_integer hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨polar_cone_smul_add ha hb hab (fun q hq => ⟨ha.bilinear_form_eq_zero_of_polar (fa.parameter_condition_of_loc h.1) hq, hb.bilinear_form_eq_zero_of_polar (fb.parameter_condition_of_loc h.1) hq⟩) c d,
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
      scale_tolerance η l • ((T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j (homogeneous_gluing_base_change E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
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
  have h₂ := (polar_cone_of_indep h_loc_19567 ((T.equivariant_filtration_of_le (j + 1) hj).preserved_under_nonneg_shift A eval_det_mul_det_mem) ((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift A eval_det_mul_det_mem) (hU.preserved_under_nonneg_shift A eval_det_mul_det_mem)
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
  have span := fun x x' y y' : S.W.M.F => modular_prime_bound_1.polar_comparison_of_independence (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.equivariant_filtration_of_le (j + 1) hj).preserved_under_nonneg_shift _ h_loc_24651) ((S.T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h_loc_24651)
    (hU.preserved_under_nonneg_shift _ h_loc_24651) ((S.T.equivariant_filtration_of_le (j + 1) hj).eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) ((S.T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651)
  have f₀ := (S.T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data
  have fU := hU.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data
  have hq : scale_weight_2 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * det_scaled_evaluations_eq_smul η) := by
    rw [scale_weight_2, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [bilinear_form_smul_invariant, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, modular_prime_bound_1.pairing_add_of_complementary,
      binary_sum_comm (S.T.G (j + 1) E₂), modular_prime_bound_1.pairing_add_of_complementary, matrix_family_bilinear_form, matrix_family_bilinear_form, hN, hq, nonarchimedean_sum_le_one_mul, nb, n₀, n₁, dist_comm, h_loc_14802, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (scale_tolerance η l), mul_comm (2 : ℝ≥0), ← smul_smul, MetricCone.dist_smul_smul, smul_metric_cone_box, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((box_cone_and_is_closed_of_bounded_parameters E₂).1.smul 2 _ f₀)).1, modular_prime_bound_1.dist_add_double_sq,
      binary_sum_comm (S.T.G (j + 1) E₂), modular_prime_bound_1.dist_add_double_sq, hN, dist_comm, h_loc_14802, d₀]
    ring
end w_arith.E.PrimeResidueEstimates
