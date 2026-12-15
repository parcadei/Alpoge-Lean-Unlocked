module
public import P.TruncApply_M98531
public import P.StepPairingEqIntegral_M95519
public import P.NormKroneckerEqMul_M07387
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem integral_shifted_tail_formula {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem eventually_affine_ratio_tends_to_slope {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem uniform_approximation_implies_convergence {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem coordinate_dist_sq_eq_sum (x y : J → M.F) : dist (coordinate_filtration x) (coordinate_filtration y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, coordinate_pairing_eq_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem product_filtration_formula (S : J → M.Sub Unit) : Mri_100.algebraic_independent_of_adjoin_eq_top (deriv_eq_sum_of_weighted_sum S) = coordinate_filtration fun j => Mri_100.algebraic_independent_of_adjoin_eq_top (S j) := by
  ext1; funext a
  show _ = deriv_eq_sum_of_weighted_sum fun j => (Mri_100.algebraic_independent_of_adjoin_eq_top (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [Mri_100.single_step_apply, h0, h1, product_top_eq_top, submodule_sum_bot]
end

theorem step_eq_sum_shifted_steps (z : M.F) (q : ℕ) (a : ℝ) : (subspace_complexity_filtration z q).step a = deriv_eq_sum_of_weighted_sum fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [subspace_complexity_filtration, ← Mri_100.shift_step]
  rfl

theorem dist_filtration_eq_sqrt_mul_1 (z z' : M.F) (q : ℕ) : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, subspace_complexity_filtration, subspace_complexity_filtration, coordinate_dist_sq_eq_sum]
  simp only [Mri_100.dist_scalar_action_1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem bounded_of_integral_filtration {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) : z.BoundedFiltration R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}

def matrix_weight (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  matrix_family_bilinear_form (subspace_complexity_filtration z q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q))

def matrix_scale_weight (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.matrix_sequence_measure g q fun i => z.step (a - i)

private theorem step_inf_eq_matrix_scale (q : ℕ) (z : M.F) (a : ℝ) :
    Con_101.val (𝔟.exists_glued_residue_data g q ⊓ (subspace_complexity_filtration z q).step a) = 𝔟.matrix_scale_weight g q z a := by
  rw [step_eq_sum_shifted_steps]
  rfl

theorem integrable_scale_weight_sub (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.matrix_scale_weight g q z a - 𝔟.matrix_scale_weight g q z' a := by
  refine ((Mri_100.integrable_meet_step_sub (𝔟.exists_glued_residue_data g q) (subspace_complexity_filtration z q)).sub
    (Mri_100.integrable_meet_step_sub (𝔟.exists_glued_residue_data g q) (subspace_complexity_filtration z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, step_inf_eq_matrix_scale, sub_sub_sub_cancel_right]

theorem matrix_weight_sub (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrix_weight g z q - 𝔟.matrix_weight g z' q = ∫ a, (𝔟.matrix_scale_weight g q z a - 𝔟.matrix_scale_weight g q z' a) := by
  rw [matrix_weight, matrix_weight, sub_sub_sub_cancel_right, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration z' q), Mri_100.step_pairing_eq_integral,
    Mri_100.step_pairing_eq_integral, ← integral_sub (Mri_100.integrable_meet_step_sub _ _) (Mri_100.integrable_meet_step_sub _ _)]
  simp only [step_inf_eq_matrix_scale, sub_sub_sub_cancel_right]

theorem matrix_weight_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrix_weight g 0 q = 0 := sub_self _

theorem glued_residue_error (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrix_weight g z q = ∫ a, (𝔟.matrix_scale_weight g q z a - 𝔟.matrix_scale_weight g q 0 a) := by
  rw [← matrix_weight_sub, matrix_weight_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem matrix_weight_add_nat {z : M.F} {R : ℝ} (hz : z.BoundedFiltration R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.matrix_scale_weight g (q + n) z a = 𝔟.matrix_scale_weight g q z a + n * 𝔟.exi_111 :=
  𝔟.sequence_measure_add_of_eventually_top hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem scale_weight_succ {z : M.F} {R : ℝ} (hz : z.BoundedFiltration R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.matrix_scale_weight g (q + 1) z a = 𝔟.matrix_scale_weight g q z (a - 1) := by
  rw [matrix_scale_weight, 𝔟.matrix_measure_shift hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [matrix_scale_weight, sub_add_eq_sub_sub_swap]

theorem zero_scale_weight_eq_rank_multiple {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.matrix_scale_weight g (2 * R) 0 a = R * 𝔟.exi_111 := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [Mri_100.zero_step, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [Mri_100.zero_step, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [matrix_scale_weight, two_mul, 𝔟.sequence_measure_shift hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.matrix_sequence_measure_zero] using 𝔟.sequence_measure_add_of_eventually_top hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem centered_scale_weight_formula {z : M.F} {R : ℕ} (hz : z.BoundedFiltration R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrix_weight g z (q + 1) =
    𝔟.matrix_weight g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.matrix_scale_weight g (2 * R) z a - R * 𝔟.exi_111) := by
  have h0 : (0 : M.F).BoundedFiltration R := Mri_100.bounded_filtration_zero.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [glued_residue_error, glued_residue_error]
  refine (integral_shifted_tail_formula (𝔟.integrable_scale_weight_sub g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.matrix_weight_add_nat hg hz (ha.trans hq') 1, 𝔟.matrix_weight_add_nat hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.scale_weight_succ hg hz q ha, 𝔟.scale_weight_succ hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.matrix_weight_add_nat hg hz le, 𝔟.matrix_weight_add_nat hg h0 le, 𝔟.zero_scale_weight_eq_rank_multiple hg ha]
  ring

theorem normalized_matrix_weight_lipschitz (z z' : M.F) (q : ℕ) :
    |𝔟.matrix_weight g z q / q - 𝔟.matrix_weight g z' q / q| ≤ √𝔟.exi_111 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) = √q * √𝔟.exi_111 := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.rank_glued_eq_mul (g := g) hg q, ← Real.sqrt_sq (matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q))),
      Mri_100.sq_eq_val]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', matrix_weight, matrix_weight, sub_sub_sub_cancel_right,
    matrix_family_pairing_comm (subspace_complexity_filtration z q), matrix_family_pairing_comm (subspace_complexity_filtration z' q)]
  refine (pairing_sub_profile_bound _ _ _).trans (le_of_eq ?_)
  rw [hn, dist_filtration_eq_sqrt_mul_1]
  linear_combination (√𝔟.exi_111 * dist z z') * Real.mul_self_sqrt hq'.le

theorem scale_weight_centered_bound {z : M.F} {R : ℕ} (hz : z.BoundedFiltration R) : Tendsto (fun q : ℕ => 𝔟.matrix_weight g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.matrix_scale_weight g (2 * R) z a - R * 𝔟.exi_111))) :=
  eventually_affine_ratio_tends_to_slope fun _ hq => 𝔟.centered_scale_weight_formula hg hz hq

theorem tendsto_normalized_depth_weight (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrix_weight g z q / q) atTop (𝓝 (𝔟.estimate_of_single_depth_weight g z)) := by
  refine tendsto_nhds_limUnder (uniform_approximation_implies_convergence fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((Mri_100.tendsto_filtration_approx z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.exi_111 + 1)))).exists
  refine ⟨_, _, 𝔟.scale_weight_centered_bound hg (R := n) (by simpa using Mri_100.bounded_filtration_truncate z n), fun q => ?_⟩
  refine (𝔟.normalized_matrix_weight_lipschitz hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem matrix_scale_weight_bound {z : M.F} {R : ℕ} (hz : z.BoundedFiltration R) :
    𝔟.estimate_of_single_depth_weight g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.matrix_scale_weight g (2 * R) z a - R * 𝔟.exi_111) :=
  tendsto_nhds_unique (𝔟.tendsto_normalized_depth_weight hg z) (𝔟.scale_weight_centered_bound hg hz)

theorem abs_weight_sub_le_dist (z z' : M.F) : |𝔟.estimate_of_single_depth_weight g z - 𝔟.estimate_of_single_depth_weight g z'| ≤ √𝔟.exi_111 * dist z z' :=
  le_of_tendsto ((𝔟.tendsto_normalized_depth_weight hg z).sub (𝔟.tendsto_normalized_depth_weight hg z')).abs
    (.of_forall fun q => 𝔟.normalized_matrix_weight_lipschitz hg z z' q)

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
