module

public import P.PolynomialBackwardOrbitOfMatrix_M06294
public import P.FixedPairPhaseEstimate_M53358
import P.EstimateAddLimitLeTranslate_M74262
import P.BilinearFormFactor_M49649
import P.RankGluedEqMul_M16932
import P.LogQuadraticBound_M64423
import P.ResidueWeightEqSucc_M71103
import P.ValMono_M81603
import P.DistDiscretizationLe_M06609
import P.IndependentSumMatrixEstimate_M99878
import P.IntegrableOnPositiveRay_M80258
import P.IntegrableOnPositiveRay_M60512
import P.MatrixFamilyPairingComm_M10674
import P.EtaleSolutionProductRatio_M96269

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone MeasureTheory
open scoped NNReal

namespace NonnegativeIntegralBounds

theorem affine_orbit (t : ℝ≥0) (s : ℝ) : Mri_100.ThresholdIndexedPath fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem polynomial_backward_orbit_mul (t : ℝ≥0) : Mri_100.ThresholdIndexedPath fun a : ℝ => (t : ℝ) * a := by
  simpa using affine_orbit t 0

theorem affine_action_eq_shift_smul {L : Type*} [CompleteValuedLattice L] (t : ℝ≥0) (s : ℝ) (x : Mri_100 L) :
    Mri_100.comp (fun a => (t : ℝ) * a + s) (affine_orbit t s) x = (t • x).represents_ultralimit_scalar_action s := by
  rw [Mri_100.smul_eq_comp t (polynomial_backward_orbit_mul t) x]
  apply Mri_100.ext
  funext a
  rw [Mri_100.comp_step, Mri_100.shift_step, Mri_100.comp_step]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem bilinear_error_estimate {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + isi_100 V ^ 2 - 2 * (matrix_family_bilinear_form W V - matrix_family_bilinear_form O V) := by
  have h1 := MetricCone.pairing_box_add_of_opposite W O V
  have h2 := MetricCone.norm_add_sq_1 O V
  have e1 : matrix_family_bilinear_form W (O ⊞₂ V) = (isi_100 W ^ 2 + isi_100 (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : matrix_family_bilinear_form W O = (isi_100 W ^ 2 + isi_100 O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

theorem clipped_affine_backward_orbit (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    Mri_100.ThresholdIndexedPath fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem clamp_sq_dist_le {u v L : ℝ} (height_cons_one_le_sum : 0 ≤ v) (h_loc_6697 : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (height_cons_one_le_sum.trans h_loc_6697), sub_zero]
    nlinarith [mul_nonneg height_cons_one_le_sum (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with h_loc_15828 | h_loc_15828
    · rw [min_eq_left h_loc_15828, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right h_loc_15828]
      nlinarith [mul_nonneg (sub_nonneg.2 h_loc_6697) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem clamp_rounding_error_le {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (h_loc_12994 : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have h_lt_1018 : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with wed_100
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have h_loc_21736 : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 h_lt_1018.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 h_lt_1018
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end NonnegativeIntegralBounds

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

theorem matrix_coordinate_pair_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : matrix_coordinate_pair g ≠ 0 := by
  intro h
  simp only [matrix_coordinate_pair, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem fiber_weight_smul (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.exists_glued_residue_data g hg q).exists_computable_theta_level = (q : ℝ≥0) • (c.exi_113 p).exists_computable_theta_level := by
  refine Mri_100.mee_100 _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.exi_113 p).exists_computable_theta_level).real (Set.Ici a) = (q : ℝ) * (c.exi_113 p).exists_computable_theta_level.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, Mri_100.measure_ici_eq_step, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  change (q : ℝ) * Fin_101.eta_100 ((c.step a).exi_113 p) = Fin_101.eta_100 ((c.step a).exists_glued_residue_data g q)
  rw [SaturatedSiegelFamilyData.fiber_rank_eq _ hp, SaturatedSiegelFamilyData.rank_glued_eq_mul (hg := hg)]

theorem dist_le_of_approx_minimizers (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    {z : M.F} (hz : is_bounded_integral_filtration z local_pair_relation) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(isi_100 a' ^ 2 + c.polynomial_measure_constant c / κ ^ 2 - 2 * c.estimate_of_single_depth_weight g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have trace_bound_of_entry_bounds : (t : ℝ) = κ⁻¹ := rfl
  have h_lt_1018 : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := isi_100 a' ^ 2 + c.polynomial_measure_constant c / κ ^ 2 - 2 * c.estimate_of_single_depth_weight g a' / κ with hT
  set F : ℕ → ℝ := fun q => isi_100 a' ^ 2 + (t : ℝ) ^ 2 * c.polynomial_measure_constant c -
    2 * (t : ℝ) * ((matrix_family_bilinear_form (subspace_complexity_filtration a' q) (c.exists_glued_residue_data g hg q) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q)) / q) with hF
  have h_le_5388 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (isi_100 a' ^ 2 + (t : ℝ) ^ 2 * c.polynomial_measure_constant c) - 2 * (t : ℝ) * c.estimate_of_single_depth_weight g a' := by
      rw [hT, trace_bound_of_entry_bounds]; ring
    rw [e1]
    refine (((FixedPairDecomposition.tendsto_single_depth_weight hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := matrix_coordinate_pair_ne_zero hg
  set f : M.F := c.exi_113 (matrix_coordinate_pair g) with hf
  have period_pairing_add_left_1 : dist (t • f) a' ≤ √T := by
    have h_loc_12061 : c.polynomial_measure_constant c = isi_100 f ^ 2 := FixedPairDecomposition.invariant_eq_square c hp
    have hcon : c.estimate_of_single_depth_weight g a' ≤ matrix_family_bilinear_form a' f := FixedPairDecomposition.depth_weight_le_pairing hg c a'
    have e1 : matrix_family_bilinear_form a' (t • f) = (isi_100 a' ^ 2 + isi_100 (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.gauss_valuation_smul, trace_bound_of_entry_bounds] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.estimate_of_single_depth_weight g a' ≤ κ⁻¹ * matrix_family_bilinear_form a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.polynomial_measure_constant c / κ ^ 2 = (κ⁻¹ * isi_100 f) ^ 2 := by rw [h_loc_12061]; field_simp
    have spe_100 : 2 * c.estimate_of_single_depth_weight g a' / κ = 2 * (κ⁻¹ * c.estimate_of_single_depth_weight g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, spe_100]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(Mri_100.theta_add_two_smul f z), p.2 ∈ Set.Icc (-(local_pair_relation : ℝ)) local_pair_relation := by
    have h1 : z.step (-(local_pair_relation : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (local_pair_relation : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (local_pair_relation : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (local_pair_relation : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := Mri_100.ae_mem_interval_of_step_bounds h1 h2
    rw [← Mri_100.coupling_snd_marginal f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have h_loc_3500 := NonnegativeIntegralBounds.affine_orbit t (local_pair_relation : ℝ)
  have h_le_1259 := NonnegativeIntegralBounds.clipped_affine_backward_orbit t (local_pair_relation : ℝ) (2 * (local_pair_relation : ℝ)) (by positivity)
  have h_lt_573 : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(Mri_100.theta_add_two_smul f z) := by
    have e := Mri_100.pairing_sq_eq_integral (Mri_100.eval_weighted_homogeneous_scale t f) (Mri_100.eval_weighted_homogeneous_scale 1 z)
    rw [Mri_100.paired_measure_smul, integral_map (by fun_prop) (by fun_prop)] at e
    rw [Mri_100.smul_eq_left_mul_matrix]
    conv_lhs => rw [← Mri_100.weighted_scale_one z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (Mri_100.theta_add_two_smul f z) := by
    have h := (((Mri_100.fst_mem_lp_two f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((Mri_100.integrable_coordinate_product f z).const_mul (2 * (t : ℝ)))).add (Mri_100.mem_lp_snd f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (Mri_100.comp _ h_loc_3500 (c.exists_glued_residue_data g hg q)) (Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := Mri_100.IntegralBounds_1.dist_comp_sq_eq_integral _ _ h_loc_3500 h_le_1259 (c.exists_glued_residue_data g hg q)
    rw [fiber_weight_smul c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + local_pair_relation - min (max ((t : ℝ) * a + local_pair_relation) 0) (2 * (local_pair_relation : ℝ))) ^ 2 ∂f.exists_computable_theta_level ≤
        dist (t • f) z ^ 2 := by
      rw [h_lt_573, ← Mri_100.map_fst_joint_measure f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := NonnegativeIntegralBounds.clamp_sq_dist_le (u := (t : ℝ) * p.1 + local_pair_relation) (v := p.2 + local_pair_relation) (L := 2 * (local_pair_relation : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (Mri_100.comp _ h_loc_3500 (c.exists_glued_residue_data g hg q)) (Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have h_loc_19368 : ∀ q : ℕ, dist (Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) (level_polynomial_substitution c g hg hκ b local_pair_relation θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold level_polynomial_substitution
    have hd := Mri_100.IntegralBounds_1.dist_comp_sq_eq_integral _ _ h_le_1259 (polynomial_backward_orbit_of_matrix hκ b local_pair_relation θ) (c.exists_glued_residue_data g hg q)
    have grading_compatibility_of_conjugation := Mri_100.IntegralBounds_1.le_mul_sqrt_measure_of_ae_bound (μ := (c.exists_glued_residue_data g hg q).exists_computable_theta_level)
      (f := fun a => min (max ((t : ℝ) * a + local_pair_relation) 0) (2 * (local_pair_relation : ℝ)) - matrix_polynomial_weight κ b local_pair_relation θ a) h_lt_1018.le hd
      (ae_of_all _ fun a => ?_)
    · rw [Mri_100.measure_real_univ, Fin_101.paired_diagonal_sub_eq, Fintype.card_fin, hM, mul_one] at grading_compatibility_of_conjugation
      exact grading_compatibility_of_conjugation
    · have complex_linear_part_basis : (t : ℝ) * a + local_pair_relation = a / κ + local_pair_relation := by rw [trace_bound_of_entry_bounds]; ring
      simp only [matrix_polynomial_weight]
      rw [complex_linear_part_basis]
      exact NonnegativeIntegralBounds.clamp_rounding_error_le hb hθ h_loc_12994
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp h_le_5388).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : isi_100 a' = dist a' 0 := rfl
  have d1 : dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (subspace_complexity_filtration (a'.represents_ultralimit_scalar_action local_pair_relation) q) = √(q : ℝ) * dist z a' := by
    rw [dist_filtration_eq_sqrt_mul_1, Mri_100.dist_scalar_action_1]
  have d2 : dist (subspace_complexity_filtration (a'.represents_ultralimit_scalar_action local_pair_relation) q) (subspace_complexity_filtration (0 : M.F) q ⊞₂ (t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [Ari_102.weighted_atlas_transform.subspace_filtration_scalar_action, MetricCone.binary_sum_comm (subspace_complexity_filtration (0 : M.F) q), Mri_100.scalar_action_add_left, Mri_100.dist_scalar_action_1,
      MetricCone.binary_sum_comm]
    have hsq := NonnegativeIntegralBounds.bilinear_error_estimate (subspace_complexity_filtration a' q) (subspace_complexity_filtration (0 : M.F) q) (t • c.exists_glued_residue_data g hg q)
    rw [dist_subspace_filtration_sq a' 0 q, MetricCone.gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right, mul_pow,
      FixedPairDecomposition.lifted_square_eq_level_mul hg c q] at hsq
    have h_loc_17049 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.polynomial_measure_constant c) -
        2 * ((t : ℝ) * matrix_family_bilinear_form (subspace_complexity_filtration a' q) (c.exists_glued_residue_data g hg q) - t * matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul tan_101.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [h_loc_17049]; exact hsq)
  have d3 : dist (subspace_complexity_filtration (0 : M.F) q ⊞₂ (t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ))
      (subspace_complexity_filtration (0 : M.F) q ⊞₂ Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (subspace_complexity_filtration (0 : M.F) q) (subspace_complexity_filtration (0 : M.F) q) +
          dist ((t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ)) (Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) := MetricCone.dist_translate_scaled_sum _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← NonnegativeIntegralBounds.affine_action_eq_shift_smul]
        exact key q
  have analytic_complexity_bound : dist (subspace_complexity_filtration (0 : M.F) q ⊞₂ Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q) ≤
      b * √(q : ℝ) := by
    unfold matrix_submodule_filtration
    calc _ ≤ dist (subspace_complexity_filtration (0 : M.F) q) (subspace_complexity_filtration (0 : M.F) q) +
          dist (Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q)) (level_polynomial_substitution c g hg hκ b local_pair_relation θ q) := MetricCone.dist_translate_scaled_sum _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact h_loc_19368 q
  have t1 := dist_triangle4 (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (subspace_complexity_filtration (a'.represents_ultralimit_scalar_action local_pair_relation) q)
    (subspace_complexity_filtration (0 : M.F) q ⊞₂ (t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ))
    (subspace_complexity_filtration (0 : M.F) q ⊞₂ Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q))
  have t2 := dist_triangle (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (subspace_complexity_filtration (0 : M.F) q ⊞₂ Mri_100.comp _ h_le_1259 (c.exists_glued_residue_data g hg q))
    (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1
