module

public import P.DataReindexShift_M26028
import P.MapLeOfEntrywiseLe_M90125
import P.InfStepLeSumStep_M77897
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform
namespace NumberFieldGenerationBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

theorem filtration_action_sum {J : Type} [Fintype J] (x : J → M.F) : (coordinate_filtration x).mul_volume_ball_le_lintegral_of_circle_average = ∑ j, (x j).mul_volume_ball_le_lintegral_of_circle_average := by
  have one : coordinate_filtration (fun _ : J => (Mri_100.const 1 : M.F)) = Mri_100.const 1 := Mri_100.ext (funext fun a => by
    change deriv_eq_sum_of_weighted_sum (fun _ => (Mri_100.const 1 : M.F).step a) = _
    simp only [Mri_100.const_step]
    split_ifs
    exacts [product_top_eq_top, submodule_sum_bot])
  simpa only [one, Mri_100.bilinear_form_const_left, one_mul] using coordinate_pairing_eq_sum (fun _ => Mri_100.const 1) x

theorem paired_integrals_sub_fin (q : ℕ) : paired_integrals_eq_diagonal (M.Sub (Fin q)) = q * M.paired_integrals_eq_diagonal :=
  (Fin_101.rank_top_eq_card (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem subspace_filtration_degree (z : M.F) (q : ℕ) : (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average = (subspace_complexity_filtration (0 : M.F) q).mul_volume_ball_le_lintegral_of_circle_average + q * z.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [subspace_complexity_filtration, filtration_action_sum, Mri_100.first_moment_translate, Mri_100.projection_eq_zero_of_galois, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem step_eq_sum_shifted_steps (z : M.F) (q : ℕ) (a : ℝ) : (subspace_complexity_filtration z q).step a = deriv_eq_sum_of_weighted_sum fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem subspace_filtration_scalar_action (z : M.F) (c : ℝ) (q : ℕ) : subspace_complexity_filtration (z.represents_ultralimit_scalar_action c) q = (subspace_complexity_filtration z q).represents_ultralimit_scalar_action c :=
  Mri_100.ext (funext fun a => by simp only [step_eq_sum_shifted_steps, Mri_100.shift_step, sub_right_comm])

theorem scalar_action_rescale {L : Type*} [CompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) (c : ℝ) :
    t • x.represents_ultralimit_scalar_action c = (t • x).represents_ultralimit_scalar_action (t * c) := Mri_100.ext (funext fun a => by
  rw [Mri_100.shift_step, Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht, Mri_100.shift_step, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem projection_coloring_scale (c : FixedPairDecomposition M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.exists_glued_residue_data g hg q).mul_volume_ball_le_lintegral_of_circle_average = q * (c.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.projection_coloring_eq_integral, Mri_100.projection_coloring_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.exists_glued_residue_data g hg q).step a) = q * (c.step a).exi_111 := (c.step a).rank_glued_eq_mul hg q
  have h₂ : val ((c.exi_113 p).step a) = (c.step a).exi_111 := (c.step a).fiber_rank_eq hp
  simp only [h₁, h₂, paired_integrals_sub_fin, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem tail_mem_glued_space (𝔟 : SaturatedSiegelFamilyData M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.exists_glued_residue_data g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.exists_glued_residue_data g m).1 := by
  rw [← 𝔟.monomial_shift_residue hg m n, int_102.Sub.mem_matrix_preimage_iff]
  convert hy using 1
  funext r
  simp only [binary_map_apply_eq_sum, rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data_1 M k) (hk : 2 ≤ k) (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem finite_fiber_coordinate_formula (q : ℕ) : subspace_complexity_filtration (0 : M.F) q ⊞₂ ξ⁻¹ • D.exi_107.exists_glued_residue_data g hg q = subspace_complexity_filtration (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) q := by
  refine Mri_100.sum_eq_of_projection_add (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [Mri_100.smul_step_bounds (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (mem_coordinate_product_iff (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [Mri_100.zero_step, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (mem_coordinate_product_iff (fun i : Fin q => (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := matrix_coordinate_exceptional_fiber D hk hg hoff _ m (tail_mem_glued_space hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (mem_coordinate_product_iff _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [Mri_100.smul_step_bounds (inv_ne_zero h0)]
    refine (D.exi_107.exi_113 (matrix_coordinate_pair g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [subspace_filtration_degree, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, projection_coloring_scale hg _ hoff.1, mul_left_comm]

theorem subspace_bilinear_form_sub (q : ℕ) (y : Mri_100 (M.Sub (Fin q))) : matrix_family_bilinear_form (D.exi_107.exists_glued_residue_data g hg q) y / ξ ≤
    matrix_family_bilinear_form (subspace_complexity_filtration (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) q) y - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) y := by
  have := pairing_box_add_of_opposite y (subspace_complexity_filtration (0 : M.F) q) (ξ⁻¹ • D.exi_107.exists_glued_residue_data g hg q)
  rw [finite_fiber_coordinate_formula hg D hk hoff hξ h0, matrix_family_bilinear_form_smul_right, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [matrix_family_pairing_comm _ y]
  linarith

include hg in
theorem estimate_single_depth_ge (c : FixedPairDecomposition M) : D.exi_107.polynomial_measure_constant c / ξ ≤ c.estimate_of_single_depth_weight g (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) := by
  refine ge_of_tendsto (c.tendsto_single_depth_weight hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.exi_107.glued_residue_pairing_eq hg c q) ξ.coe_nonneg).trans (subspace_bilinear_form_sub hg D hk hoff hξ h0 q _)

include hg in
theorem valuation_projection_bound_1 (hM : M.paired_integrals_eq_diagonal = 1) (z : M.F) :
    isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair g)).exists_maximal_ideal_of_valuation ^ 2 / ξ - dist z.exists_maximal_ideal_of_valuation (ξ⁻¹ • (D.exi_107.exi_113 (matrix_coordinate_pair g)).exists_maximal_ideal_of_valuation) * isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair g)).exists_maximal_ideal_of_valuation
      + z.mul_volume_ball_le_lintegral_of_circle_average * (D.exi_107.exi_113 (matrix_coordinate_pair g)).mul_volume_ball_le_lintegral_of_circle_average ≤ D.exi_107.estimate_of_single_depth_weight g z := by
  refine ge_of_tendsto (D.exi_107.tendsto_single_depth_weight hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := subspace_bilinear_form_sub hg D hk hoff hξ h0 q ((D.exi_107.exists_glued_residue_data g hg q).represents_ultralimit_scalar_action (-(D.exi_107.exi_113 (matrix_coordinate_pair g)).mul_volume_ball_le_lintegral_of_circle_average))
  have mem_iff_mul_vec_eq := projection_coloring_scale hg D.exi_107 hoff.1 q
  have exponential_growth_index := D.exi_107.lifted_square_eq_level_mul hg q
  rw [D.exi_107.invariant_eq_square hoff.1] at exponential_growth_index
  set h := D.exi_107.exi_113 (matrix_coordinate_pair g)
  set H := D.exi_107.exists_glued_residue_data g hg q
  have m0 : (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.first_moment_translate, mem_iff_mul_vec_eq, paired_integrals_sub_fin, hM]; ring
  have h_loc_18080 : matrix_family_bilinear_form H (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) = q * isi_100 h.exists_maximal_ideal_of_valuation ^ 2 := by
    rw [Mri_100.pairing_translate_right, pairing_self_eq_norm_sq, exponential_growth_index, mem_iff_mul_vec_eq, Mri_100.centered_norm_sq (L := M.Sub Unit) hM]; ring
  have n0 : isi_100 (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) ^ 2 = q * isi_100 h.exists_maximal_ideal_of_valuation ^ 2 := by
    rw [← pairing_self_eq_norm_sq, Mri_100.pairing_translate_left, m0, h_loc_18080, mul_zero, add_zero]
  have exists_eval_growth_lipschitz := pairing_sub_le_dist_mul_norm (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) (subspace_complexity_filtration (ξ⁻¹ • h.exists_maximal_ideal_of_valuation) q) (subspace_complexity_filtration z.exists_maximal_ideal_of_valuation q)
  have bound : isi_100 (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) * dist (subspace_complexity_filtration (ξ⁻¹ • h.exists_maximal_ideal_of_valuation) q) (subspace_complexity_filtration z.exists_maximal_ideal_of_valuation q) =
      q * (dist z.exists_maximal_ideal_of_valuation (ξ⁻¹ • h.exists_maximal_ideal_of_valuation) * isi_100 h.exists_maximal_ideal_of_valuation) := by
    refine (sq_eq_sq₀ (mul_nonneg (matrix_norm_nonneg _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (matrix_norm_nonneg _)))).1 ?_
    rw [mul_pow, n0, dist_subspace_filtration_sq, dist_comm]; ring
  have e₁ : matrix_family_bilinear_form (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) (subspace_complexity_filtration (ξ⁻¹ • h.exists_maximal_ideal_of_valuation) q) = matrix_family_bilinear_form (subspace_complexity_filtration (ξ⁻¹ • h) q) (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) := by
    rw [Mri_100.exists_maximal_ideal_of_valuation, scalar_action_rescale (inv_ne_zero h0), subspace_filtration_scalar_action, Mri_100.pairing_translate_right, m0, mul_zero, add_zero,
      matrix_family_pairing_comm]
  have e₂ : matrix_family_bilinear_form (H.represents_ultralimit_scalar_action (-h.mul_volume_ball_le_lintegral_of_circle_average)) (subspace_complexity_filtration z.exists_maximal_ideal_of_valuation q) = matrix_family_bilinear_form (subspace_complexity_filtration z q) H - h.mul_volume_ball_le_lintegral_of_circle_average * (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Mri_100.exists_maximal_ideal_of_valuation, subspace_filtration_scalar_action, Mri_100.pairing_translate_right, m0, mul_zero, add_zero, Mri_100.pairing_translate_left, matrix_family_pairing_comm]; ring
  rw [bound, e₁, e₂, subspace_filtration_degree] at exists_eval_growth_lipschitz
  rw [h_loc_18080, Mri_100.pairing_translate_right (subspace_complexity_filtration 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
