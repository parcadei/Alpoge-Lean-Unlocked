module

public import P.HermitianPairingEqTwiceNormSq_M81139
import P.EstimateAddLimitLeTranslate_M74262
import P.BilinearFormFactor_M49649
import P.ResidueWeightEqSucc_M71103
import P.ValMono_M81603
import P.DistDiscretizationLe_M06609
import P.IndependentSumMatrixEstimate_M99878
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone
open scoped NNReal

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

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

theorem pair_decomposition_dist_bound (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ)) (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q) ≤ b * √(q : ℝ) := by
  rw [← affine_action_eq_shift_smul t (local_pair_relation : ℝ) (c.exists_glued_residue_data g hg q)]
  unfold hermitian_pairing_eq_twice_norm_sq
  have hd := Mri_100.dist_comp_sq_eq_integral (fun a => (t : ℝ) * a + local_pair_relation) (polynomial_scale_function κ b local_pair_relation θ) (affine_orbit t local_pair_relation)
    (polynomial_backward_orbit_pair hκ b local_pair_relation θ) (c.exists_glued_residue_data g hg q)
  have h_lt_1018 : (0 : ℝ) < b := by exact_mod_cast hb
  have key := Mri_100.IntegralBounds_1.le_mul_sqrt_measure_of_ae_bound (μ := (c.exists_glued_residue_data g hg q).exists_computable_theta_level)
    (f := fun a => (t : ℝ) * a + local_pair_relation - polynomial_scale_function κ b local_pair_relation θ a) h_lt_1018.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [Mri_100.measure_real_univ, Fin_101.paired_diagonal_sub_eq, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [polynomial_scale_function]
    set y : ℝ := a / κ + local_pair_relation + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have h_loc_21736 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 h_lt_1018.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 h_lt_1018
      rw [mul_add, e, mul_one] at this
      linarith
    have complex_linear_part_basis : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [complex_linear_part_basis, abs_le]
    constructor <;> linarith

theorem dist_le_of_approx_minimizers (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    (htop : ∀ x ≤ -κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊤)
    (hbot : ∀ x > κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊥) {z : M.F} (hz : is_bounded_integral_filtration z local_pair_relation) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) ≤
        √(q : ℝ) * (dist z a' + √(isi_100 a' ^ 2 + c.polynomial_measure_constant c / κ ^ 2 - 2 * c.estimate_of_single_depth_weight g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have trace_bound_of_entry_bounds : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := isi_100 a' ^ 2 + c.polynomial_measure_constant c / κ ^ 2 - 2 * c.estimate_of_single_depth_weight g a' / κ with hT
  set F : ℕ → ℝ := fun q => isi_100 a' ^ 2 + (t : ℝ) ^ 2 * c.polynomial_measure_constant c -
    2 * (t : ℝ) * ((matrix_family_bilinear_form (subspace_complexity_filtration a' q) (c.exists_glued_residue_data g hg q) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q)) / q) with hF
  have h_le_5388 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (isi_100 a' ^ 2 + (t : ℝ) ^ 2 * c.polynomial_measure_constant c) - 2 * (t : ℝ) * c.estimate_of_single_depth_weight g a' := by
      rw [hT, trace_bound_of_entry_bounds]; ring
    rw [e1]
    refine (((FixedPairDecomposition.tendsto_single_depth_weight hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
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
    have hsq := bilinear_error_estimate (subspace_complexity_filtration a' q) (subspace_complexity_filtration (0 : M.F) q) (t • c.exists_glued_residue_data g hg q)
    rw [dist_subspace_filtration_sq a' 0 q, MetricCone.gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right, mul_pow,
      FixedPairDecomposition.lifted_square_eq_level_mul hg c q] at hsq
    have h_loc_17049 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.polynomial_measure_constant c) -
        2 * ((t : ℝ) * matrix_family_bilinear_form (subspace_complexity_filtration a' q) (c.exists_glued_residue_data g hg q) - t * matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul tan_101.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [h_loc_17049]; exact hsq)
  have d3 : dist (subspace_complexity_filtration (0 : M.F) q ⊞₂ (t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ)) (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) ≤
      b * √(q : ℝ) := by
    unfold power_series_map_of_derivations
    calc _ ≤ dist (subspace_complexity_filtration (0 : M.F) q) (subspace_complexity_filtration (0 : M.F) q) +
          dist ((t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ)) (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q) := MetricCone.dist_translate_scaled_sum _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact pair_decomposition_dist_bound hM c hg hκ hb hθ h_loc_12994 t trace_bound_of_entry_bounds q
  have exi_200 := dist_triangle4 (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (subspace_complexity_filtration (a'.represents_ultralimit_scalar_action local_pair_relation) q)
    (subspace_complexity_filtration (0 : M.F) q ⊞₂ (t • c.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (local_pair_relation : ℝ)) (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial
