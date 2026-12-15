module
public import P.PeriodUniformization_M74610
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.RationalPeriodUniformizationBound_M03085
import P.DistNormalizeLeOfZero_M88122
import P.ResidueWeightEqSucc_M71103
import P.IndependentSumMatrixEstimate_M99878

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

theorem core_map_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simpa using c.relation_at_zero
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.map_pair_add, ih]

theorem filtration_integrability_map {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {x : c.W'.M.F}
    (h : filtration_integrability_condition x) : filtration_integrability_condition (c.exi_102 x) := by
  intro k
  rw [(c.transfer_preserves_invariants x).1, (c.preserves_pairing_and_invariant x x).2]
  exact h k

theorem power_ratio_le {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have adj_101 : 0 < T := by linarith
  have combine_arithmetic_bounds : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [combine_arithmetic_bounds]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ adj_101]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem residue_transform_preserves_level {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) : (w.dist_le_of_rare_residue_error P y).exists_computable_theta_level = y.exists_computable_theta_level := by
  rw [w.residue_map_eq_of_prime hP]
  unfold com_125.Field.MaskedCoefficientBounds.map_105 com_125.Field.GradedCoefficientSystem.map_105
  exact Mri_100.filtration_map_level _ _ _ _

open Classical in
theorem rational_period_uniformization_bound {ν : Type} [Fintype ν] {ω : indexed_polynomial_family_parameter_condition} {n : ℕ}
    {b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hb : ∀ i, nonnegative_function_family_bound n (b i)) {V : ν → characteristic_locus → 𝓞 L}
    {ε e τ R B A T ζ : ℝ} {y : w.W.M.F} (hy : w.IsRat y R B) (trace_bound_of_entry_bounds : w.PeriodUniformization ω n ε e τ b V y)
    (hω : w.GeneratedFunctionAlgebra ω) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n τ E V)
    (h_loc_6445 : ∀ P ∈ ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun o i => E i o) →
      isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (h_loc_12554 : ζ ≤ T) (he : 0 ≤ e) (h_mem_1801 : e ≤ A) :
    ∃ z : w.W.M.F, w.type_a_weight_parity_condition z ∧ is_bounded_integral_filtration z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.height_1 z ≤ w.height_1 y ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have adj_101 : 0 < T := by linarith
  have h_ne_zero_861 : 0 < A := by linarith
  have hm1 : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := w.W.mass
  obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω trace_bound_of_entry_bounds hε
  have hSp : P ∈ w.GermExpressionBound := hω hP
  obtain ⟨E, h_loc_6884⟩ := hE P hP
  have h_loc_22855 : siegel_uniformization_1 (fun o i => E i o) := h_loc_6884.1
  have hm : dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) ≤ e := hQ E h_loc_6884
  have hnm : isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) ≤ A * T :=
    (h_loc_6445 P hP E h_loc_22855).trans (mul_le_mul_of_nonneg_left h_loc_12554 h_ne_zero_861.le)
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have h_loc_6740 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E =
      (w.exists_derivation_over_algebraic_extension.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n b fun o i => E i o) := by
    unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt Cone.homogeneous_mem_span_of_degree_gt
    rw [core_map_sum]
    congr 1
    funext i
    simp [com_125.FlatUltrafilterModel.con_100, h7]
  have hsub : filtration_integrability_condition (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) := by
    rw [h_loc_6740]
    exact filtration_integrability_map _ fun k => Cone.even_moment_double_factorial_bound (w.exists_derivation_over_algebraic_extension.sys P h7) hb h_loc_22855 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with h_arg_1638
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E).prime_weight_bound_of_uniform_estimate a) ≤ A / T ^ 200 := by
    have h1 := hsub.dist_sq_approx_le_pow hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := power_ratio_le h_ne_zero_861 hT
    have hd := dist_nonneg (x := w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) (y := (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E).prime_weight_bound_of_uniform_estimate a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have h_loc_11455 : dist y (y.prime_weight_bound_of_uniform_estimate a) = dist (w.dist_le_of_rare_residue_error P y) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a) := by
    have h1 := Mri_100.dist_truncate_sq a y
    have h2 := Mri_100.dist_truncate_sq a (w.dist_le_of_rare_residue_error P y)
    rw [w.residue_transform_preserves_level hSp] at h2
    have hsq : dist y (y.prime_weight_bound_of_uniform_estimate a) ^ 2 = dist (w.dist_le_of_rare_residue_error P y) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.prime_weight_bound_of_uniform_estimate a)
    have d2 := dist_nonneg (x := w.dist_le_of_rare_residue_error P y) (y := (w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a)
    apply le_antisymm <;> nlinarith
  have h_le_3629 : dist y (y.prime_weight_bound_of_uniform_estimate a) ≤ 2 * e + A / T ^ 200 := by
    rw [h_loc_11455]
    have hl : dist ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E).prime_weight_bound_of_uniform_estimate a) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a) ≤ e := by
      have := (Mri_100.lipschitz_scaled_projection a).dist_le_mul (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) (w.dist_le_of_rare_residue_error P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) (w.dist_le_of_rare_residue_error P y)).trans_le hm)
    calc dist (w.dist_le_of_rare_residue_error P y) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a)
        ≤ dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) + dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E) ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E).prime_weight_bound_of_uniform_estimate a) +
            dist ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E).prime_weight_bound_of_uniform_estimate a) ((w.dist_le_of_rare_residue_error P y).prime_weight_bound_of_uniform_estimate a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have h_loc_21451 : |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| ≤ dist y (y.prime_weight_bound_of_uniform_estimate a) := by
    have hpy := Mri_100.dist_sq_eq_base_add_coord_sq hm1 (y.prime_weight_bound_of_uniform_estimate a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average ^ 2 ≤ dist y (y.prime_weight_bound_of_uniform_estimate a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation)]
    have d1 := dist_nonneg (x := y) (y := y.prime_weight_bound_of_uniform_estimate a)
    rw [abs_le]
    constructor <;> nlinarith
  have h_mem_2130 : dist (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a) ≤ |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| := by
    have h := Mri_100.dist_sq_eq_base_add_coord_sq hm1 (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a)
    rw [Mri_100.valuation_projection_idem hm1, dist_self, Mri_100.filtration_invariant_eq_zero hm1] at h
    have hsq : dist (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a) ^ 2 = |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation) (y := y.prime_weight_bound_of_uniform_estimate a)
    have d2 := abs_nonneg (y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average
    nlinarith
  have hy' : w.IsRat y R (w.height_1 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := Ext.IsRat.prime_weight_bound_of_uniform_estimate hy' a
  have h_loc_18716 : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have integral_base_eq : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [h_loc_21451, h_le_3629]
  obtain ⟨z, hzf, h_arg_14693, h_loc_5154, h_diff_64, h_arg_4513⟩ := Ext.IsRat.modular_transition hc one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using h_arg_14693.1 x, by simpa using h_arg_14693.2.1,
    h_arg_14693.2.2 _ (by push_cast; linarith)⟩, h_loc_5154, by simpa using h_arg_4513, ?_⟩
  calc dist z y ≤ dist z (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation + dist (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a) + dist (y.prime_weight_bound_of_uniform_estimate a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| + dist y (y.prime_weight_bound_of_uniform_estimate a) := by
        rw [dist_comm (y.prime_weight_bound_of_uniform_estimate a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [h_loc_21451, h_le_3629]

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
