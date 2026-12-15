module
public import P.BilinearFormFactor_M49649

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

abbrev scale_element (z : M.F) (θ : ℝ) : M.F := (z.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos

theorem shifted_step_apply (z : M.F) (θ a : ℝ) : (scale_element z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [scale_element]

theorem scaled_truncation_bounded (z : M.F) (θ : ℝ) (n : ℕ) : is_bounded_integral_filtration ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [Mri_100.truncated_filtration_step, shifted_step_apply, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem step_mono_of_uniform_estimate {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.prime_weight_bound_of_uniform_estimate A).step a ≤ (z'.prime_weight_bound_of_uniform_estimate A).step a := by
  simp only [Mri_100.truncated_filtration_step]
  split_ifs <;> simp [h a]

theorem scaled_integral_upper_bound (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    isi_100 ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) ≤ √M.paired_integrals_eq_diagonal + (isi_100 z + √M.paired_integrals_eq_diagonal) := by
  have h₁ : dist ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) 0 ≤ dist (scale_element z θ) 0 := by
    have := (Mri_100.lipschitz_scaled_projection (L := M.Sub Unit) n).dist_le_mul (scale_element z θ) 0
    rwa [(Mri_100.bounded_filtration_zero.mono (n : ℝ≥0).coe_nonneg).truncate_normalized_eq, NNReal.coe_one, one_mul] at this
  have h₂ : dist (scale_element z θ) (z.represents_ultralimit_scalar_action θ) ≤ 1 * √M.paired_integrals_eq_diagonal := (dist_comm _ _).trans_le (Mri_100.dist_discretization_le one_pos _)
  have h₃ : dist (z.represents_ultralimit_scalar_action θ) z ≤ θ * √M.paired_integrals_eq_diagonal :=
    Mri_100.dist_le_of_mutual_shift hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.paired_integrals_eq_diagonal + (dist z 0 + √M.paired_integrals_eq_diagonal)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.paired_integrals_eq_diagonal) hθ.2, dist_triangle (scale_element z θ) (z.represents_ultralimit_scalar_action θ) 0,
    dist_triangle (z.represents_ultralimit_scalar_action θ) z 0]

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem depth_weight_eq_matrix_action_weight {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : 𝔟.estimate_of_single_depth_weight g z = 𝔟.matrix_action_weight g z R := by
  rw [𝔟.matrix_scale_weight_bound hg (bounded_of_integral_filtration hz), matrix_action_weight, intervalIntegral.integral_congr_ae
    (g := fun _ => Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data g (2 * R) ⊓ exists_common_integral_basis z R) - R * 𝔟.exi_111) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [matrix_scale_weight, matrix_sequence_measure, exists_common_integral_basis, key]

theorem depth_weight_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.estimate_of_single_depth_weight g z ≤ 𝔟.estimate_of_single_depth_weight g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_normalized_depth_weight hg z) (𝔟.tendsto_normalized_depth_weight hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.matrix_weight_mono h q) q.cast_nonneg

theorem depth_weight_zero : 𝔟.estimate_of_single_depth_weight g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_normalized_depth_weight hg 0) (by simp [SaturatedSiegelFamilyData.matrix_weight_zero])

theorem tendsto_truncated_weight (z : M.F) : Tendsto (fun n : ℕ => 𝔟.estimate_of_single_depth_weight g (z.prime_weight_bound_of_uniform_estimate n)) atTop (𝓝 (𝔟.estimate_of_single_depth_weight g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (Mri_100.tendsto_dist_approx_zero z).const_mul √𝔟.exi_111))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.abs_weight_sub_le_dist hg _ _

theorem scaled_weight_estimate (z : M.F) (n : ℕ) :
    𝔟.estimate_of_single_depth_weight g (z.prime_weight_bound_of_uniform_estimate n) = ∫ θ in (0 : ℝ)..1, 𝔟.estimate_of_single_depth_weight g ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) := by
  have hw : (z.prime_weight_bound_of_uniform_estimate n).BoundedFiltration ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ Mri_100.bounded_filtration_truncate z n
  have commuting_span_involution_bound : (∫ θ in (0 : ℝ)..1, (𝔟.matrix_scale_weight g (2 * n) (z.prime_weight_bound_of_uniform_estimate n) (n - θ) - n * 𝔟.exi_111)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.matrix_scale_weight g (2 * n) (z.prime_weight_bound_of_uniform_estimate n) a - n * 𝔟.exi_111) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.matrix_scale_weight g (2 * n) (z.prime_weight_bound_of_uniform_estimate n) a - n * 𝔟.exi_111) (n : ℝ)
  rw [𝔟.matrix_scale_weight_bound hg hw, ← commuting_span_involution_bound]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have h_loc_10794 : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.prime_weight_bound_of_uniform_estimate n).step (n - θ - (i : ℕ)) = ((scale_element z θ).prime_weight_bound_of_uniform_estimate n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [Mri_100.truncated_filtration_step, shifted_step_apply, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.depth_weight_eq_matrix_action_weight hg (scaled_truncation_bounded z θ n), matrix_action_weight]
  simp only [matrix_scale_weight, matrix_sequence_measure, exists_common_integral_basis, key]

theorem estimate_eq_integral_scaled_weight (z : M.F) : 𝔟.estimate_of_single_depth_weight g z = ∫ θ in (0 : ℝ)..1, 𝔟.estimate_of_single_depth_weight g (scale_element z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_truncated_weight hg z)
    ((tendsto_congr fun n => (𝔟.scaled_weight_estimate hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.exi_111 * (√M.paired_integrals_eq_diagonal + (isi_100 z + √M.paired_integrals_eq_diagonal))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_truncated_weight hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.depth_weight_mono hg (step_mono_of_uniform_estimate (fun a => ?_) n)).aestronglyMeasurable
    rw [shifted_step_apply, shifted_step_apply]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_weight_sub_le_dist hg ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) 0
    rw [𝔟.depth_weight_zero hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (scaled_integral_upper_bound z hθ n) (Real.sqrt_nonneg _))

theorem unit_filtration_estimate_formula {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z := by
  have hz : z.BoundedFiltration ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.exi_113 (matrix_coordinate_pair g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, CompleteValuedLattice.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.matrix_scale_weight_bound hg hz, Mri_100.step_pairing_eq_integral, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.matrix_sequence_measure g (1 + 1) _ - _ = _
  rw [𝔟.matrix_sequence_measure_succ hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.congruence_measure_one hg, ite_eq_right (by linarith [ha.1]), Fin_101.val_eq_ratio_multiplier]
  simp

end SaturatedSiegelFamilyData

theorem FixedPairDecomposition.glued_residue_error (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) ∧
    matrix_family_bilinear_form (subspace_complexity_filtration z q) (c.exists_glued_residue_data g hg q) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q) =
      ∫ a, ((c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) := by
  have hm : (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average - (subspace_complexity_filtration (0 : M.F) q).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average * q := by
    have := SaturatedSiegelFamilyData.bilinear_form_factor hg ⊤ z q
    rwa [SaturatedSiegelFamilyData.matrix_weight, SaturatedSiegelFamilyData.glue_const _ hg, product_top_eq_top, matrix_family_pairing_comm _ (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤), matrix_family_pairing_comm _ (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤), Mri_100.pairing_top_eq,
      Mri_100.pairing_top_eq, Mri_100.pairing_top_eq] at this
  have e : ∀ a, (c.step a).matrix_weight g z q - (if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) =
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((c.exists_glued_residue_data g hg q).step a)) (subspace_complexity_filtration z q) - if a ≤ 0 then (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average else 0) -
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((c.exists_glued_residue_data g hg q).step a)) (subspace_complexity_filtration (0 : M.F) q) - if a ≤ 0 then (subspace_complexity_filtration (0 : M.F) q).mul_volume_ball_le_lintegral_of_circle_average else 0) :=
    fun a => by
      rw [SaturatedSiegelFamilyData.matrix_weight, FixedPairDecomposition.exists_glued_residue_data, IsCompleteFiltration.step_eq_1, matrix_family_pairing_comm (subspace_complexity_filtration z q), matrix_family_pairing_comm (subspace_complexity_filtration (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := Mri_100.integrable_centered_weighted_tail (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration z q)
  have i₂ := Mri_100.integrable_centered_weighted_tail (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← Mri_100.integrable_and_pairing_eq_integral, ← Mri_100.integrable_and_pairing_eq_integral, matrix_family_pairing_comm (subspace_complexity_filtration z q),
    matrix_family_pairing_comm (subspace_complexity_filtration (0 : M.F) q)]

theorem FixedPairDecomposition.normalized_weight_tendsto (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) / q) atTop
      (𝓝 (c.estimate_of_single_depth_weight g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = SaturatedSiegelFamilyData.const ⊤) ∧
      ∀ a ≥ R, c.step a = SaturatedSiegelFamilyData.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_top_apply]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_bot_apply]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).matrix_weight g z q - (if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, SaturatedSiegelFamilyData.bilinear_form_factor hg, Mri_100.pairing_top_eq, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, SaturatedSiegelFamilyData.bilinear_form_factor hg, Mri_100.residual_bot, bilinear_form_zero_left, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have exists_uniform_lattice_bound_1 : ∀ (q : ℕ) a, |(c.step a).matrix_weight g z q / q| ≤ √M.paired_integrals_eq_diagonal * isi_100 z := fun q a => by
    have := (c.step a).normalized_matrix_weight_lipschitz hg z 0 q
    rw [SaturatedSiegelFamilyData.matrix_weight_zero, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).minor_rank_le_diagonal) dist_nonneg)
  have lim : c.estimate_of_single_depth_weight g z = ∫ a, ((c.step a).estimate_of_single_depth_weight g z - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.paired_integrals_eq_diagonal * isi_100 z + |z.mul_volume_ball_le_lintegral_of_circle_average|)
    (fun q => ((c.glued_residue_error hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (exists_uniform_lattice_bound_1 q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).tendsto_normalized_depth_weight hg z).sub_const (if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end weighted_atlas_transform
end Ari_102
