import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.UniformBoundOnCompactFlats_M97394

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.SmoothComplexMaps

open w_arith.Hyperbolic_1

private theorem quadratic_weight_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E)
    (t : ℝ) : mem_weight_subgroup_of_block_diagonal f y (t • v) = t ^ 2 * mem_weight_subgroup_of_block_diagonal f y v := by
  have hI : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  unfold mem_weight_subgroup_of_block_diagonal
  rw [hI]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_holomorphic_function_of_bounds (hL : matrix_analyticity_hypothesis) {n : ℕ} {l Λ C : ℝ}
    (hC : ∀ R ≥ (3 : ℝ), ∀ v : Space_1 n → ℝ, ContDiffOn ℝ ∞ v (ball 0 R) →
      (∀ y ∈ ball 0 R, ∀ u, l * exists_bounded_radical_certificate u ≤ mem_weight_subgroup_of_block_diagonal v y u ∧ mem_weight_subgroup_of_block_diagonal v y u ≤ Λ * exists_bounded_radical_certificate u) →
      ∃ h : Space_1 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ paired_integrals_eq_diagonal (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
        ∀ y ∈ ball (0 : Space_1 n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2))
    {V : Space_1 n → ℝ} {y : Space_1 n} {s R : ℝ} (hs : 0 < s) (hR : 3 ≤ R)
    (hV : ∀ z ∈ ball y (R * s), ContDiffAt ℝ ∞ V z ∧
      ∀ u, l * exists_bounded_radical_certificate u ≤ s ^ 2 * mem_weight_subgroup_of_block_diagonal V z u ∧ s ^ 2 * mem_weight_subgroup_of_block_diagonal V z u ≤ Λ * exists_bounded_radical_certificate u) :
    ∃ H : Space_1 n → ℂ, DifferentiableOn ℂ H (ball y (R * s)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)) ∧
      ∀ z ∈ ball y ((R - 1) * s), ‖H z‖ ^ 2 * Real.exp (-V z) ≤
        C * Real.exp (-(l / 8) * (‖z - y‖ / s) ^ 2) := by
  set g : Space_1 n → Space_1 n := fun ζ => y + (s : ℂ) • ζ with hg
  have hgs : ∀ ζ : Space_1 n, g ζ = y + s • ζ := fun ζ => by simp only [hg, Complex.coe_smul]
  have hmem : ∀ ζ ∈ ball (0 : Space_1 n) R, g ζ ∈ ball y (R * s) := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    rw [hgs, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖ζ‖ < s * R := mul_lt_mul_of_pos_left hζ hs
      _ = R * s := mul_comm _ _
  have hgd : ∀ ζ : Space_1 n, HasFDerivAt g ((s : ℂ) • ContinuousLinearMap.id ℂ (Space_1 n)) ζ := fun ζ =>
    ((hasFDerivAt_id ζ).const_smul (s : ℂ)).const_add y
  have hga : ∀ ζ : Space_1 n, AnalyticAt ℂ g ζ := fun ζ =>
    analyticAt_const.add (analyticAt_id.const_smul (c := (s : ℂ)))
  have mem_bot_of_is_algebraic : ContDiff ℝ ∞ g := by
    have : g = fun ζ => y + s • ζ := funext hgs
    rw [this]
    exact contDiff_const.add (contDiff_id.const_smul s)
  set v : Space_1 n → ℝ := V ∘ g with wed_100
  have hvc : ContDiffOn ℝ ∞ v (ball 0 R) := fun ζ hζ =>
    ((hV _ (hmem ζ hζ)).1.comp ζ mem_bot_of_is_algebraic.contDiffAt).contDiffWithinAt
  have h_loc_1296 : ∀ ζ ∈ ball (0 : Space_1 n) R, ∀ u, mem_weight_subgroup_of_block_diagonal v ζ u = s ^ 2 * mem_weight_subgroup_of_block_diagonal V (g ζ) u := by
    intro ζ hζ u
    rw [wed_100, hL.2.1 (Space_1 n) (Space_1 n) V g ζ u ((hV _ (hmem ζ hζ)).1.of_le (by norm_cast)) (hga ζ),
      (hgd ζ).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]
    exact quadratic_weight_smul V (g ζ) u s
  obtain ⟨h, h_le_545, h_monic_45, h_loc_4681⟩ := hC R hR v hvc fun ζ hζ u => by
    rw [h_loc_1296 ζ hζ u]
    exact (hV _ (hmem ζ hζ)).2 u
  have hinv : ∀ z : Space_1 n, g (s⁻¹ • (z - y)) = z := fun z => by
    rw [hgs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hinv' : ∀ ζ : Space_1 n, s⁻¹ • (y + s • ζ - y) = ζ := fun ζ => by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨fun z => h (s⁻¹ • (z - y)), ?_, ?_, ?_⟩
  · refine h_le_545.comp ((differentiable_id.sub_const y).const_smul s⁻¹).differentiableOn ?_
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    show s⁻¹ • (z - y) ∈ ball (0 : Space_1 n) R
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [inv_mul_lt_iff₀ hs]
    linarith
  · rw [FiniteMeasureSum_7.lintegral_ball_rescale_1 _ y hs]
    have : ∫⁻ ζ in ball (0 : Space_1 n) 1, ENNReal.ofReal (‖h (s⁻¹ • (y + s • ζ - y))‖ ^ 2 *
        Real.exp (-V (y + s • ζ))) = paired_integrals_eq_diagonal (ball 0 1) (fun y => ‖h y‖ ^ 2) v := by
      unfold paired_integrals_eq_diagonal
      congr 1
      funext ζ
      rw [hinv', wed_100, Function.comp_apply, hgs]
    rw [this]
    calc ENNReal.ofReal (s ^ (2 * n)) = ENNReal.ofReal (s ^ (2 * n)) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  · intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hζ : s⁻¹ • (z - y) ∈ ball (0 : Space_1 n) (R - 1) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
        inv_mul_lt_iff₀ hs]
      linarith
    have key := h_loc_4681 _ hζ
    rw [wed_100, Function.comp_apply, hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at key
    simpa only [div_eq_inv_mul] using key

end w_arith.Hyperbolic_1.SmoothComplexMaps
