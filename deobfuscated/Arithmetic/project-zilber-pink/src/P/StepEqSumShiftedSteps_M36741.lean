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
  have h1 : (coordinate_filtration fun _ : J => (Mri_100.const 1 : M.F)) = Mri_100.const 1 := by
    refine Mri_100.ext (funext fun a => (IsCompleteFiltration.step_eq_1 (complete_filtration_sum _) a).trans ?_)
    simp only [Mri_100.const_step]
    split_ifs <;> simp [product_top_eq_top, submodule_sum_bot]
  have h2 := coordinate_pairing_eq_sum (fun _ : J => (Mri_100.const 1 : M.F)) x
  rw [h1, Mri_100.bilinear_form_const_left, one_mul] at h2
  simp [h2, Mri_100.bilinear_form_const_left]

theorem paired_integrals_sub_fin (q : ℕ) : paired_integrals_eq_diagonal (M.Sub (Fin q)) = q * M.paired_integrals_eq_diagonal := by
  have h : paired_integrals_eq_diagonal (M.Sub (Fin q)) = Fin_101.eta_100 (deriv_eq_sum_of_weighted_sum fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [product_top_eq_top]
    rfl
  rw [h, rank_direct_sum_eq_sum]
  simp [Fin_101.paired_integrals_eq_diagonal]

theorem subspace_filtration_degree (z : M.F) (q : ℕ) : (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average = (subspace_complexity_filtration (0 : M.F) q).mul_volume_ball_le_lintegral_of_circle_average + q * z.mul_volume_ball_le_lintegral_of_circle_average := by
  show (coordinate_filtration _).mul_volume_ball_le_lintegral_of_circle_average = (coordinate_filtration _).mul_volume_ball_le_lintegral_of_circle_average + _
  rw [filtration_action_sum, filtration_action_sum]
  simp [Mri_100.first_moment_translate, Mri_100.projection_eq_zero_of_galois, Finset.sum_add_distrib]
  ring

theorem step_eq_sum_shifted_steps (z : M.F) (q : ℕ) (a : ℝ) : (subspace_complexity_filtration z q).step a = deriv_eq_sum_of_weighted_sum fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (IsCompleteFiltration.step_eq_1 (complete_filtration_sum _) a).trans ?_
  simp only [Mri_100.shift_step]

theorem subspace_filtration_scalar_action (z : M.F) (c : ℝ) (q : ℕ) : subspace_complexity_filtration (z.represents_ultralimit_scalar_action c) q = (subspace_complexity_filtration z q).represents_ultralimit_scalar_action c := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [Mri_100.shift_step, step_eq_sum_shifted_steps, step_eq_sum_shifted_steps]
  simp only [Mri_100.shift_step, sub_right_comm]

theorem scalar_action_rescale {L : Type*} [CompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) (c : ℝ) :
    t • x.represents_ultralimit_scalar_action c = (t • x).represents_ultralimit_scalar_action (t * c) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [Mri_100.smul_step_bounds ht, Mri_100.shift_step, Mri_100.shift_step, Mri_100.smul_step_bounds ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem projection_coloring_scale (c : FixedPairDecomposition M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.exists_glued_residue_data g hg q).mul_volume_ball_le_lintegral_of_circle_average = q * (c.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.projection_coloring_eq_integral, Mri_100.projection_coloring_eq_integral, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.exists_glued_residue_data g hg q).step a = (c.step a).exists_glued_residue_data g q := IsCompleteFiltration.step_eq_1 _ a
  have h2 : (c.exi_113 p).step a = (c.step a).exi_113 p := IsCompleteFiltration.step_eq_1 _ a
  have h3 : val ((c.step a).exists_glued_residue_data g q) = q * val ((c.step a).exi_113 p) := by
    show Fin_101.eta_100 _ = _ * Fin_101.eta_100 _
    rw [SaturatedSiegelFamilyData.rank_glued_eq_mul _ hg, SaturatedSiegelFamilyData.fiber_rank_eq _ hp]
  have h4 : paired_integrals_eq_diagonal (M.Sub Unit) = M.paired_integrals_eq_diagonal := rfl
  rw [h1, h2, h3, paired_integrals_sub_fin, h4]
  split_ifs <;> ring

include hg in
theorem tail_mem_glued_space (𝔟 : SaturatedSiegelFamilyData M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.exists_glued_residue_data g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.exists_glued_residue_data g m).1 := by
  rw [← SaturatedSiegelFamilyData.monomial_shift_residue 𝔟 hg m n]
  refine int_102.Sub.mem_matrix_preimage_iff.2 ?_
  convert hy using 1
  funext i
  simp only [arithmeticAction_1, LinearMap.coe_mk, AddHom.coe_mk, rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : Data_1 M k) (hk : 2 ≤ k) (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem finite_fiber_coordinate_formula (q : ℕ) : subspace_complexity_filtration (0 : M.F) q ⊞₂ ξ⁻¹ • D.exi_107.exists_glued_residue_data g hg q = subspace_complexity_filtration (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) q := by
  refine Mri_100.sum_eq_of_projection_add (fun a b => ?_) ?_
  · rw [int_102.Sub.le_iff_pointwise]
    rintro y ⟨hy0, h_le_870⟩
    rw [step_eq_sum_shifted_steps] at hy0
    rw [step_eq_sum_shifted_steps, mem_coordinate_product_iff]
    have blo_104 : (ξ⁻¹ • D.exi_107.exists_glued_residue_data g hg q).step b = (D.exi_107.step (b * ξ)).exists_glued_residue_data g q := by
      rw [Mri_100.smul_step_bounds (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact IsCompleteFiltration.step_eq_1 _ _
    rw [blo_104] at h_le_870
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (mem_coordinate_product_iff _ y).1 hy0 i
      rw [Mri_100.zero_step, ite_eq_right (by linarith), int_102.Sub.bot_val] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := tail_mem_glued_space hg (D.exi_107.step (b * ξ)) h_le_870 scaled_corrections_mem_valuation_subring
    have hl := (mem_coordinate_product_iff _ _).1 (int_102.Sub.le_iff_pointwise.1 (matrix_coordinate_exceptional_fiber D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [Mri_100.smul_step_bounds (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [scaled_corrections_mem_valuation_subring i hi]
      exact Submodule.zero_mem _
    · have combine_arithmetic_bounds : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := BinaryPolynomial_1 i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine int_102.Sub.le_iff_pointwise.1 ((D.exi_107.exi_113 (matrix_coordinate_pair g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [subspace_filtration_degree, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, projection_coloring_scale hg D.exi_107 hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem subspace_bilinear_form_sub (q : ℕ) (y : Mri_100 (M.Sub (Fin q))) : matrix_family_bilinear_form (D.exi_107.exists_glued_residue_data g hg q) y / ξ ≤
    matrix_family_bilinear_form (subspace_complexity_filtration (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) q) y - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) y := by
  rw [← finite_fiber_coordinate_formula hg D hk hoff hξ h0 q]
  have h1 := pairing_box_add_of_opposite y (subspace_complexity_filtration (0 : M.F) q) (ξ⁻¹ • D.exi_107.exists_glued_residue_data g hg q)
  rw [matrix_family_bilinear_form_smul_right] at h1
  rw [matrix_family_pairing_comm (D.exi_107.exists_glued_residue_data g hg q), matrix_family_pairing_comm _ y, matrix_family_pairing_comm _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem estimate_single_depth_ge (c : FixedPairDecomposition M) : D.exi_107.polynomial_measure_constant c / ξ ≤ c.estimate_of_single_depth_weight g (ξ⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair g)) := by
  refine ge_of_tendsto (FixedPairDecomposition.tendsto_single_depth_weight hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := subspace_bilinear_form_sub hg D hk hoff hξ h0 q (c.exists_glued_residue_data g hg q)
  have h2 := FixedPairDecomposition.glued_residue_pairing_eq hg D.exi_107 c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem valuation_projection_bound_1 (hM : M.paired_integrals_eq_diagonal = 1) (z : M.F) :
    isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair g)).exists_maximal_ideal_of_valuation ^ 2 / ξ - dist z.exists_maximal_ideal_of_valuation (ξ⁻¹ • (D.exi_107.exi_113 (matrix_coordinate_pair g)).exists_maximal_ideal_of_valuation) * isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair g)).exists_maximal_ideal_of_valuation
      + z.mul_volume_ball_le_lintegral_of_circle_average * (D.exi_107.exi_113 (matrix_coordinate_pair g)).mul_volume_ball_le_lintegral_of_circle_average ≤ D.exi_107.estimate_of_single_depth_weight g z := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have log_height_add_le_of_finrank_le : ∀ (x : M.F) (t : ℝ), D.exi_107.estimate_of_single_depth_weight g (x.represents_ultralimit_scalar_action t) = D.exi_107.estimate_of_single_depth_weight g x + t *
      (D.exi_107.exi_113 (matrix_coordinate_pair g)).mul_volume_ball_le_lintegral_of_circle_average :=
    fun x t => by
    refine tendsto_nhds_unique (FixedPairDecomposition.tendsto_single_depth_weight hg D.exi_107 _) ?_
    refine ((FixedPairDecomposition.tendsto_single_depth_weight hg D.exi_107 x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [subspace_filtration_scalar_action, Mri_100.pairing_translate_left, projection_coloring_scale hg D.exi_107 hoff.1 q]
    field_simp
    ring
  have hct := estimate_single_depth_ge hg D hk hoff hξ h0 D.exi_107
  rw [FixedPairDecomposition.invariant_eq_square D.exi_107 hoff.1] at hct
  set h := D.exi_107.exi_113 (matrix_coordinate_pair g)
  have hw : (ξ⁻¹ • h).exists_maximal_ideal_of_valuation = ξ⁻¹ • h.exists_maximal_ideal_of_valuation := by
    rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, scalar_action_rescale (inv_ne_zero h0), Mri_100.residue_weight_eq_succ]
    congr 1
    ring
  have h_loc_6109 : isi_100 h ^ 2 = isi_100 h.exists_maximal_ideal_of_valuation ^ 2 + h.mul_volume_ball_le_lintegral_of_circle_average ^ 2 := by rw [Mri_100.centered_norm_sq hm]; ring
  have log_height_linear_family : 0 ≤ isi_100 h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).represents_ultralimit_scalar_action s) z ^ 2 =
      dist z.exists_maximal_ideal_of_valuation (ξ⁻¹ • h.exists_maximal_ideal_of_valuation) ^ 2 + ((ξ : ℝ)⁻¹ * h.mul_volume_ball_le_lintegral_of_circle_average + s - z.mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := fun s => by
    rw [Mri_100.dist_sq_eq_base_add_coord_sq hm, Mri_100.scalar_action_preserves_valuation hm, hw, Mri_100.first_moment_translate, Mri_100.residue_weight_eq_succ, hm,
        dist_comm]
    push_cast
    ring
  set A := isi_100 h.exists_maximal_ideal_of_valuation
  set m := h.mul_volume_ball_le_lintegral_of_circle_average
  set μ := z.mul_volume_ball_le_lintegral_of_circle_average
  set d := dist z.exists_maximal_ideal_of_valuation (ξ⁻¹ • h.exists_maximal_ideal_of_valuation)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have h_lt_1162 : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := FixedPairDecomposition.weight_sub_le_dist_mul_sqrt hg D.exi_107 ((ξ⁻¹ • h).represents_ultralimit_scalar_action s) z
  rw [FixedPairDecomposition.invariant_eq_square D.exi_107 hoff.1, Real.sqrt_sq log_height_linear_family, log_height_add_le_of_finrank_le] at hlip
  have hD : dist ((ξ⁻¹ • h).represents_ultralimit_scalar_action s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have h_mem_2369 : isi_100 h ≤ S := (sq_le_sq₀ log_height_linear_family hS0).1 (by rw [hS, h_loc_6109]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).represents_ultralimit_scalar_action s) z * isi_100 h ≤ d * S / (A + ε) * S := mul_le_mul hD h_mem_2369 log_height_linear_family
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have spe_100 : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have finite_prime_condition_of_max_valuation_diff : isi_100 h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [h_loc_6109]; ring
  linarith

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
