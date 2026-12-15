module

public import P.SquareCornerBounds_M41576

import P.EqZeroOfGridVanishing_M11502

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
open MetricCone Had_100

variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem small_parameter_bounds_2 (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem sq_le_positive_part_sq_add (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem norm_sub_sq_eq_bilinear (a b : M.F) : dist a b ^ 2 = isi_100 a ^ 2 + isi_100 b ^ 2 - 2 * matrix_family_bilinear_form a b := by
  unfold matrix_family_bilinear_form; ring

instance (x y : M.F) : IsFiniteMeasure (pair_measure_1 x y) := by unfold pair_measure_1; infer_instance

theorem identity_mem_lp_pair_measure (x y : M.F) : MemLp (fun t : ℝ => t) 2 (pair_measure_1 x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((Mri_100.fst_mem_lp_two x y).sub (Mri_100.mem_lp_snd x y))

theorem integral_sq_pair_measure (x y : M.F) : ∫ t, t ^ 2 ∂pair_measure_1 x y = dist x y ^ 2 := by
  rw [pair_measure_1, integral_map (by fun_prop) (by fun_prop), Mri_100.frame_dist_sq_eq_integral]

theorem pair_measure_real_univ (x y : M.F) : (pair_measure_1 x y).real Set.univ = M.paired_integrals_eq_diagonal := by
  rw [pair_measure_1, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, Mri_100.pair_measure_univ]; rfl

theorem integrable_sq_positive_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact small_parameter_bounds_2 t A)

theorem normalized_distance_tendsto_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem dist_sq_le_truncated_second_moment (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂pair_measure_1 x y) + 2 * A ^ 2 * M.paired_integrals_eq_diagonal := by
  have hint := integrable_sq_positive_tail (identity_mem_lp_pair_measure x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (identity_mem_lp_pair_measure x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => sq_le_positive_part_sq_add t A
  simp only [Pi.add_apply] at this
  rw [integral_sq_pair_measure, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, pair_measure_real_univ] at this; linarith

theorem pairing_add_self {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (V x : X) :
    matrix_family_bilinear_form V (x ⊞₂ V) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V V := by
  rw [binary_sum_comm x V]; unfold matrix_family_bilinear_form; rw [dist_add_right_1, norm_add_sq_1, dist_self]; unfold matrix_family_bilinear_form; ring

theorem weighted_pairing_le_dist_add_smul (V x y : M.F) (t : ℝ≥0) : weighted_pairing V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem weighted_pairing_le_dist_add (V x y : M.F) : weighted_pairing V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using weighted_pairing_le_dist_add_smul V x y 1

theorem weighted_pairing_eq_dist {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    weighted_pairing V u u' = dist u u' := by
  unfold weighted_pairing; simp_rw [Fin_101.dist_common_ray_translation h]; exact ciInf_const

theorem weighted_pairing_add_eq_dist {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    weighted_pairing V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold weighted_pairing
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using add_smul_add_smul_same w V 1 t, Fin_101.dist_common_ray_translation h]
  exact ciInf_const

theorem weighted_pairing_self_eq_dist (V x : M.F) : weighted_pairing V x V = dist x V := weighted_pairing_eq_dist (pairing_add_self V x)

theorem pair_measure_add_right (V u : M.F) : pair_measure_1 (u ⊞₂ V) V = pair_measure_1 u 0 := by
  have h0 : Mri_100.theta_add_two_smul u (0 : M.F) = (Mri_100.exists_computable_theta_level u).map (fun a => (a, (0 : ℝ))) :=
    ContinuousMeasures.theta_sum_eq_map measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [Mri_100.zero_step]
  unfold pair_measure_1
  rw [binary_sum_comm u V, Mri_100.joint_measure_swap V (V ⊞₂ u), Mri_100.sum_distribution_eq_map_add, h0, ← Mri_100.coupling_snd_marginal V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem weighted_pairing_polarization (V x u : M.F) :
    matrix_family_bilinear_form x u - matrix_family_bilinear_form V u ≤ (dist x V ^ 2 + isi_100 u ^ 2 - weighted_pairing V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (matrix_weight_nonneg V x (u ⊞₂ V)) (projected_distance_le_dist V x (u ⊞₂ V)) 2
  linarith [norm_sub_sq_eq_bilinear x (u ⊞₂ V), norm_sub_sq_eq_bilinear x V, norm_add_sq_1 u V, MetricCone.pairing_box_add_of_opposite x u V, matrix_family_pairing_comm V u]

theorem dist_sq_parallelogram {V x y z : M.F} (h : matrix_family_bilinear_form V (x ⊞₂ y) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := Fin_101.dist_common_ray_translation (pairing_add_self V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using smul_add_smul_same (1 : ℝ≥0) 1 V] at h1
  rw [← h1, norm_sub_sq_eq_bilinear, norm_sub_sq_eq_bilinear x V, norm_sub_sq_eq_bilinear y V, norm_sub_sq_eq_bilinear x y, norm_add_sq_1, ← pairing_self_eq_norm_sq ((2 : ℝ≥0) • V), bilinear_form_smul_invariant,
    matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, matrix_family_pairing_comm (x ⊞₂ y) V, h, matrix_family_pairing_comm x V, matrix_family_pairing_comm y V]
  push_cast; ring

theorem weighted_pairing_le_dist {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : weighted_pairing V z x ≤ dist y V :=
  (weighted_pairing_le_dist_add V z x).trans (by rw [← e]; simpa using dist_translate_scaled_sum x y x V)

end Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
