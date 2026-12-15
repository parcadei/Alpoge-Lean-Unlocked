module

public import P.SquareCornerBounds_M41576

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
open MetricCone Had_100
variable {K : Type} [Field K] {M : Fin_101.{0} K}

instance (x y : M.F) : IsFiniteMeasure (pair_measure_1 x y) := by unfold pair_measure_1; infer_instance

theorem identity_mem_lp_pair_measure (x y : M.F) : MemLp (fun t : ℝ => t) 2 (pair_measure_1 x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((Mri_100.fst_mem_lp_two x y).sub (Mri_100.mem_lp_snd x y))

theorem integral_sq_pair_measure (x y : M.F) : ∫ t, t ^ 2 ∂pair_measure_1 x y = dist x y ^ 2 := by
  rw [Mri_100.frame_dist_sq_eq_integral, pair_measure_1, integral_map (by fun_prop) (by fun_prop)]

theorem pair_measure_real_univ (x y : M.F) : (pair_measure_1 x y).real Set.univ = M.paired_integrals_eq_diagonal := by
  rw [pair_measure_1, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, Mri_100.pair_measure_univ]
  rfl

theorem integrable_sq_positive_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem normalized_distance_tendsto_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem dist_sq_le_truncated_second_moment (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂pair_measure_1 x y) + 2 * A ^ 2 * M.paired_integrals_eq_diagonal := by
  have int := integrable_sq_positive_tail (identity_mem_lp_pair_measure x y) A
  rw [← integral_sq_pair_measure, ← pair_measure_real_univ x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (identity_mem_lp_pair_measure x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem pairing_add_self {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (V x : X) :
    matrix_family_bilinear_form V (x ⊞₂ V) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V V := by
  have h₁ := dist_sq_eq_symm_integral V (V ⊞₂ x)
  rw [dist_add_right_1, norm_add_sq_1] at h₁
  rw [binary_sum_comm, pairing_self_eq_norm_sq]
  linarith

theorem weighted_pairing_le_dist_add_smul (V x y : M.F) (t : ℝ≥0) : weighted_pairing V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem weighted_pairing_le_dist_add (V x y : M.F) : weighted_pairing V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using weighted_pairing_le_dist_add_smul V x y 1

theorem weighted_pairing_eq_dist {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') : weighted_pairing V u u' = dist u u' := by
  simp only [weighted_pairing, germ_rigidity_of_local_constancy V u u' h, ciInf_const]

theorem weighted_pairing_add_eq_dist {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    weighted_pairing V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← add_smul_add_smul_same, one_smul]
  simp only [weighted_pairing, shift, germ_rigidity_of_local_constancy V u u' h, ciInf_const]

theorem weighted_pairing_self_eq_dist (V x : M.F) : weighted_pairing V x V = dist x V := weighted_pairing_eq_dist (pairing_add_self V x)

theorem pair_measure_add_right (V u : M.F) : pair_measure_1 (u ⊞₂ V) V = pair_measure_1 u 0 := by
  simpa only [zero_box_add_1] using pair_measure_translate V u 0 (by simp)

theorem weighted_pairing_polarization (V x u : M.F) :
    matrix_family_bilinear_form x u - matrix_family_bilinear_form V u ≤ (dist x V ^ 2 + isi_100 u ^ 2 - weighted_pairing V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (matrix_weight_nonneg V x (u ⊞₂ V)) (projected_distance_le_dist V x (u ⊞₂ V)) 2
  rw [dist_sq_eq_symm_integral, norm_add_sq_1] at h₁
  have h₂ := pairing_box_add_of_opposite x u V
  rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm V u]
  linarith

theorem dist_sq_parallelogram {V x y z : M.F} (h : matrix_family_bilinear_form V (x ⊞₂ y) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := germ_rigidity_of_local_constancy V z V (pairing_add_self V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using smul_add_smul_same 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, dist_sq_eq_symm_integral, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ V, h, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral,
    matrix_family_pairing_comm x V, matrix_family_pairing_comm y V]
  push_cast
  ring

theorem weighted_pairing_le_dist {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : weighted_pairing V z x ≤ dist y V := by
  refine (weighted_pairing_le_dist_add V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using dist_translate_scaled_sum x y x V

end Ari_102.PrimeLocalAnalysis.FiniteMeasureFamily
