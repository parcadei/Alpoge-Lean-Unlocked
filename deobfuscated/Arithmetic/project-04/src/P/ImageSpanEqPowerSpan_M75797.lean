import P.ExistsOpenEmbeddingAroundFiber_M77721
import P.ExistsMeasureWithPrescribedMoment_M53480

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace ContinuousMeasureBounds

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

omit [TopologicalSpace X] in
private theorem weighted_integral_mono {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.paired_integrals_eq_diagonal g ≤ U.paired_integrals_eq_diagonal h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem integral_const_mul_1 {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.paired_integrals_eq_diagonal (fun x => c * g x) = c * U.paired_integrals_eq_diagonal g := by
  simp only [BoundaryClosedFlags.paired_integrals_eq_diagonal, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem enorm_add_sq_le_twice_sum_sq (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem measurable_weighted_sq_norm (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem image_span_eq_power_span (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.exists_polynomial_of_independent_ratios w) : Set (X → ℂ)) = U.exists_polynomial_of_independent_ratios w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨differentiable_point_germ_const 0, fun _ _ => rfl, by simp [BoundaryClosedFlags.paired_integrals_eq_diagonal]⟩
  | add f g _ _ hf hg =>
    refine ⟨differentiable_germ_add_1 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.paired_integrals_eq_diagonal (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.paired_integrals_eq_diagonal (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := weighted_integral_mono fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (enorm_add_sq_le_twice_sum_sq _ _) _
      _ = 2 * (U.paired_integrals_eq_diagonal (fun x => ‖f x‖ₑ ^ 2 * w x) + U.paired_integrals_eq_diagonal fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [integral_const_mul_1 ENNReal.ofNat_ne_top]
          simp only [BoundaryClosedFlags.paired_integrals_eq_diagonal, ENNReal.tsum_add]
          rw [lintegral_add_left (measurable_tsum_over_fiber sh hU (measurable_weighted_sq_norm sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨differentiable_point_germ_mul_1 (differentiable_point_germ_const c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [integral_const_mul_1 hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem span_coordinate_space_eq_self (φ : X → ℝ) : (Submodule.span ℂ (U.derivation_coordinate_valuation φ) : Set (X → ℂ)) = U.derivation_coordinate_valuation φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨differentiable_point_germ_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, eq_zero_of_rat_mul_integral, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨differentiable_germ_add_1 hf hg, fun x hx => by simp [eq_zero_of_rat_mul_integral x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, eq_zero_of_rat_mul_integral, C, hC⟩ := hf
    refine ⟨differentiable_point_germ_mul_1 (differentiable_point_germ_const c) hf, fun x hx => by simp [eq_zero_of_rat_mul_integral x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem exponential_weight_integral_lt_top (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) :
    U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (Space_1 n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (Space_1 n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Space_1 n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (weighted_integral_mono fun x => ?_) ((lintegral_comp_projection_le sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [BoundaryClosedFlags.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (one_add_radical_bound_pos _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [norm_sq_le_coordinate_bound (U.p x)]

end ContinuousMeasureBounds

open ContinuousMeasureBounds in
theorem meromorphic_differential : analytic_chart_condition_10 := by
  intro sh n X _ U hU
  refine ⟨⟨t_two_space_of_radial_contraction hU, second_countable_of_radial_contraction sh hU, locally_compact_of_radial_contraction hU, ?_⟩,
    fun w hw => image_span_eq_power_span sh hU hw, span_coordinate_space_eq_self, exponential_weight_integral_lt_top sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := exists_measure_with_prescribed_moment sh hU
  exact ⟨μ, locally_finite_of_integral_representation sh hU hμ, open_pos_of_integral_representation sh hU hμ,
    fun g hg => ⟨measurable_tsum_over_fiber sh hU hg, hμ g hg⟩⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
