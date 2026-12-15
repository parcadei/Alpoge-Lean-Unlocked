module
public import P.ProjectiveScalarExtension_M37276
public import P.PolynomialPairIndexOneX_M45975
public import P.PosOfMemParameterSet_M95172
public import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.MeasureContinuity_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.Cone.PrimeLevelMeasure

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem measurable_imaginary_slice : MeasurableSet (ima_100 p) := by
  unfold Ari_102.Pri_101.ima_100
  exact measurableSet_Ioo

theorem abs_tsub_sub_tsub_le_1 (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem abs_sq_sub_sq_le_2 {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem sum_prod_le_card_mul {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem continuous_projective_weight_sum (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => projective_weight_sum_2 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (abs_weight_sum_sub_le N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem measurable_finite_residue_bound {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (fin_112 N d m) := by
  unfold fin_112
  exact measurable_real_toNNReal.mul ((continuous_projective_weight_sum N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem finite_residue_bound_le_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (fin_112 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold fin_112
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (projective_weight_sum_le_sum_1 N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem residue_sum_error_le (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(fin_112 N d' m μ : ℝ) - fin_112 N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold fin_112
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (abs_weight_sum_sub_le N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem combine_point_weights_eq_half_sum (m : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (combine_point_weights N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + projective_family_weight N (a - c) m μ) / 2 := by
  simp only [combine_point_weights, com_125.mat_100, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem projective_weight_defect_formula (m : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (aggregate_projective_profiles N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - projective_family_weight N (a - c) m μ) 0 / 2 := by
  simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem integrable_on_positive_ray_1 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ ima_100 p, |f μ| ≤ C) :
    IntegrableOn f (ima_100 p) (rea_101 p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurable_imaginary_slice fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem normalized_gap_basis_sum (ha : ∀ v, nonnegative_function_family_bound n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose Dua_101 h_le_6021 using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (Dua_101 v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (h_le_6021 v m μ)⟩

theorem sum_coe_tsub_le (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem integrable_projective_weight_sq (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (fin_112 N (a - c) m μ : ℝ) ^ 2 - (projective_family_weight N (a - c) m μ : ℝ) ^ 2) (ima_100 p) (rea_101 p) := by
  obtain ⟨B, -, hB⟩ := normalized_gap_basis_sum (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine integrable_on_positive_ray_1 (((measurable_finite_residue_bound hd).coe_nnreal_real.pow_const 2).sub
    ((measurable_projective_family_weight ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := pos_of_mem_parameter_set hμ
  have hs := (finite_residue_bound_le_sum (N := N) (a - c) m μ).trans ((sum_coe_tsub_le m μ).trans (hB m μ))
  have hi := (projective_family_weight_le_sum (N := N) (a - c) m h0.le).trans ((sum_coe_tsub_le m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (fin_112 N (a - c) m μ)
  have mul_vec_mem_kernel := NNReal.coe_nonneg (projective_family_weight N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem sq_le_of_abs_le_double {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem integral_weight_support_bound {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ ima_100 p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    subspace_comparison p n X' X ≤ n * (C * (rea_101 p).real Set.univ) := by
  unfold subspace_comparison
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold summable_on_cone_of_polynomial_bound
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ, hC]

theorem square_integral_eq (f : ℝ → ℝ≥0) : pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p f) = ∫ μ in ima_100 p, (f μ : ℝ) ^ 2 ∂rea_101 p := by
  unfold pri_101 com_125.mat_100
  rw [← integral_indicator measurable_imaginary_slice]
  congr 1
  funext μ
  by_cases h : μ ∈ ima_100 p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem exists_projective_perturbation_constant (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, nonnegative_function_family_bound n (a' v)) →
      (∀ v, nonnegative_function_family_bound n (c' v)) → (∀ v i, ∀ μ ∈ ima_100 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ ima_100 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |projective_pair_sum p n N a' c' - projective_pair_sum p n N a c| ≤ K * δ ∧
        subspace_comparison p n (combine_point_weights N a' c') (combine_point_weights N a c) ≤ K * δ ∧ subspace_comparison p n (aggregate_projective_profiles N a' c') (aggregate_projective_profiles N a c) ≤ K * δ := by
  obtain ⟨AnalyticParametrization, h_le_4388, hBs⟩ := normalized_gap_basis_sum (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((rea_101 p).restrict (ima_100 p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (rea_101 p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * AnalyticParametrization + N.card) * ((rea_101 p).restrict (ima_100 p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (rea_101 p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ h_loc_19040
  have hK1 : 0 ≤ 2 * n * N.card * (2 * AnalyticParametrization + N.card) * ((rea_101 p).restrict (ima_100 p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (rea_101 p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have h_diff_20 : ∀ m, ∀ μ ∈ ima_100 p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => sum_prod_le_card_mul fun v _ => by
      obtain ⟨h1, h2⟩ := h_loc_19040 v m μ hμ
      rw [hsub, hsub]
      refine (abs_tsub_sub_tsub_le_1 _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ ima_100 p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_prod_le_card_mul fun v _ => ?_)
    obtain ⟨h1, h2⟩ := h_loc_19040 v m μ hμ
    have h_loc_21736 := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h_loc_21736.1, h_loc_21736.2, h2'.1, h2'.2]
  have h_loc_19712 : ∀ m, ∀ μ ∈ ima_100 p, |(projective_family_weight N (a' - c') m μ : ℝ) - projective_family_weight N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (projective_weight_sub_le_sum _ _ m m μ).trans (h_diff_20 m μ hμ)
  have h_mem_1508 : ∀ m, ∀ μ ∈ ima_100 p, |(fin_112 N (a' - c') m μ : ℝ) - fin_112 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (residue_sum_error_le _ _ m μ).trans (h_diff_20 m μ hμ)
  have h_mem_1610 : ∀ m, ∀ μ ∈ ima_100 p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ AnalyticParametrization + N.card := fun m μ hμ => by
    refine (sum_coe_tsub_le m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (h_loc_19040 v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ ima_100 p, |((fin_112 N (a' - c') m μ : ℝ) ^ 2 - (projective_family_weight N (a' - c') m μ : ℝ) ^ 2) -
      ((fin_112 N (a - c) m μ : ℝ) ^ 2 - (projective_family_weight N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * AnalyticParametrization + N.card)) := fun m μ hμ => by
    have h0 := (pos_of_mem_parameter_set hμ).le
    have h_loc_15222 := (sum_coe_tsub_le (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := abs_sq_sub_sq_le_2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_mem_1508 m μ hμ)
      (add_le_add ((finite_residue_bound_le_sum _ m μ).trans (h_mem_1610 m μ hμ)) ((finite_residue_bound_le_sum _ m μ).trans h_loc_15222))
    have e2 := abs_sq_sub_sq_le_2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_loc_19712 m μ hμ)
      (add_le_add ((projective_family_weight_le_sum _ m h0).trans (h_mem_1610 m μ hμ)) ((projective_family_weight_le_sum _ m h0).trans h_loc_15222))
    have h_loc_19995 := abs_le.mp e1
    have h_loc_9570 := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [h_loc_19995.1, h_loc_19995.2, h_loc_9570.1, h_loc_9570.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold projective_pair_sum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in ima_100 p, ((fin_112 N (a' - c') m μ : ℝ) ^ 2 - (projective_family_weight N (a' - c') m μ : ℝ) ^ 2) ∂rea_101 p) -
          ∫ μ in ima_100 p, ((fin_112 N (a - c) m μ : ℝ) ^ 2 - (projective_family_weight N (a - c) m μ : ℝ) ^ 2) ∂rea_101 p| ≤
        2 * (N.card * (2 * δ) * (2 * AnalyticParametrization + N.card)) * ((rea_101 p).restrict (ima_100 p)).real Set.univ := fun m _ => by
      rw [← integral_sub (integrable_projective_weight_sq ha' hc' m) (integrable_projective_weight_sq ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurable_imaginary_slice
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (integral_weight_support_bound (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      sq_le_of_abs_le_double hk hδ hδ1 ?_).trans ?_
    · rw [combine_point_weights_eq_half_sum m hμ, combine_point_weights_eq_half_sum m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_loc_19712 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (integral_weight_support_bound (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      sq_le_of_abs_le_double hk hδ hδ1 ?_).trans ?_
    · rw [projective_weight_defect_formula m hμ, projective_weight_defect_formula m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_loc_19712 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem aggregate_profile_inner_bound (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    sum_100 p n (combine_point_weights N a c) (combine_point_weights N a c) + sum_100 p n (aggregate_projective_profiles N a c) (aggregate_projective_profiles N a c) + projective_pair_sum p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (fin_112 N (a - c) m μ : ℝ) ^ 2) ∂rea_101 p := by
  obtain ⟨Dua_101, -, h_le_6021⟩ := normalized_gap_basis_sum (N := N) ha
  obtain ⟨Int_101, -, hBc⟩ := normalized_gap_basis_sum (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ Dua_101 + Int_101 := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (h_le_6021 m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ ima_100 p, (projective_family_weight N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (projective_family_weight_le_sum_1 (N := N) (a := a) (c := c) m (pos_of_mem_parameter_set hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ ima_100 p, (aggregate_projective_profiles N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - projective_family_weight N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [projective_weight_defect_formula m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have h_loc_8925 : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have h_le_8298 : ∀ m, Measurable (combine_point_weights N a c m) := fun m => by
    simp only [combine_point_weights, com_125.mat_100]
    exact (((h_loc_8925 m).add (measurable_projective_family_weight ha hc m)).div_const 2).indicator measurable_imaginary_slice
  have h_lt_825 : ∀ m, Measurable (aggregate_projective_profiles N a c m) := fun m => by
    simp only [aggregate_projective_profiles, com_125.mat_100]
    exact (((h_loc_8925 m).sub (measurable_projective_family_weight ha hc m)).div_const 2).indicator measurable_imaginary_slice
  have h_loc_1265 : ∀ m, IntegrableOn (fun μ => (combine_point_weights N a c m μ : ℝ) ^ 2) (ima_100 p) (rea_101 p) := fun m =>
    integrable_on_positive_ray_1 ((h_le_8298 m).coe_nnreal_real.pow_const 2) ((Dua_101 + Int_101) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), combine_point_weights_eq_half_sum m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (projective_family_weight N (a - c) m μ)
      nlinarith
  have lie_filtration_index : ∀ m, IntegrableOn (fun μ => (aggregate_projective_profiles N a c m μ : ℝ) ^ 2) (ima_100 p) (rea_101 p) := fun m =>
    integrable_on_positive_ray_1 ((h_lt_825 m).coe_nnreal_real.pow_const 2) ((Dua_101 + Int_101) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (projective_family_weight N (a - c) m μ)
      nlinarith
  simp only [sum_100, projective_pair_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (combine_point_weights N a c m μ : ℝ) ^ 2 + (aggregate_projective_profiles N a c m μ : ℝ) ^ 2) (ima_100 p) (rea_101 p) :=
    (h_loc_1265 m).add (lie_filtration_index m)
  rw [square_integral_eq, square_integral_eq, ← integral_const_mul, ← integral_add (h_loc_1265 m) (lie_filtration_index m),
    ← integral_add hAC ((integrable_projective_weight_sq ha hc m).const_mul _)]
  refine setIntegral_congr_fun measurable_imaginary_slice fun μ hμ => ?_
  rw [combine_point_weights_eq_half_sum m hμ, hC m μ hμ]
  ring

end com_125.Cone.MeasureContinuity_2
