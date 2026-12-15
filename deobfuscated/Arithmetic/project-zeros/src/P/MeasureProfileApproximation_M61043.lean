module
public import P.HomCongruenceOfTraceNondegenerate_M37907
public import P.DepthLeExp_M22506
public import P.RealMeasureProfileLeFour_M32979
public import P.IntegralAntitoneBounds_M67410

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1 MeasureTheory Set com_125.AntitoneIntegralBounds
open scoped ENNReal

def integral_error_bound (B₁ A a : ℕ) : ℝ := a * measure_threshold B₁ / A

theorem abs_measure_profile_bound {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |measure_threshold B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (finite_measure_bound_3 B₁) (integral_error_bound B₁ A a) μ / μ -
        finite_measure_bound_3 B₁ / 96 * real_measure_profile μ| ≤
      (1 + finite_measure_bound_3 B₁ * measure_threshold B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h_le_4147 : (12 : ℝ) ≤ (finite_measure_bound_3 B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [finite_measure_bound_3]; push_cast; linarith
  have hm : (0 : ℝ) < finite_measure_bound_3 B₁ := by linarith
  have exh_100 : 0 < Real.log (finite_measure_bound_3 B₁ : ℝ) := Real.log_pos (by linarith)
  have h_mem_2487 : 0 < measure_threshold B₁ := by unfold measure_threshold; positivity
  have h_loc_18141 : Real.log (finite_measure_bound_3 B₁ : ℝ) ≤ measure_threshold B₁ := by unfold measure_threshold; linarith
  have hf : Antitone fun c => depth (finite_measure_bound_3 B₁) c μ := depth_antitone hm μ
  have eq_zero_of_rat_mul_integral : ∀ c, 0 ≤ depth (finite_measure_bound_3 B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := measure_threshold B₁ / A with h_loc_9194
  have hh : 0 ≤ h := by positivity
  have h_loc_8034 : (A : ℝ) * h = measure_threshold B₁ := by rw [h_loc_9194]; field_simp
  obtain ⟨hR1, h_le_389⟩ := integral_le_left_riemann_sum hf hh A
  rw [h_loc_8034] at hR1 h_le_389
  set F : ℕ → ℝ := fun k => depth (finite_measure_bound_3 B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have h_loc_20691 : h * T ≤ ∫ c in (0 : ℝ)..measure_threshold B₁, depth (finite_measure_bound_3 B₁) c μ := hR1
  have h_mem_1115 : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have h_loc_16710 : ∫ c in (0 : ℝ)..measure_threshold B₁, depth (finite_measure_bound_3 B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← h_mem_1115]; exact h_le_389
  have hF0 : F 0 ≤ (finite_measure_bound_3 B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact depth_le_explicit_bound hm hμ
  have h_ne_zero_1014 : 0 ≤ F A := eq_zero_of_rat_mul_integral _
  have hint := integrable_on_depth hm hμ
  have hsplit : ∫ c in Ioi 0, depth (finite_measure_bound_3 B₁) c μ =
      (∫ c in (0 : ℝ)..measure_threshold B₁, depth (finite_measure_bound_3 B₁) c μ) +
        ∫ c in Ioi (measure_threshold B₁), depth (finite_measure_bound_3 B₁) c μ := by
    rw [intervalIntegral.integral_of_le h_mem_2487.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h_mem_2487.le)),
      Ioc_union_Ioi_eq_Ioi h_mem_2487.le]
  have h_le_6551 : 0 ≤ ∫ c in Ioi (measure_threshold B₁), depth (finite_measure_bound_3 B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => eq_zero_of_rat_mul_integral c)
  have h_loc_7126 := integral_depth_tail_le (by linarith : (1 : ℝ) ≤ finite_measure_bound_3 B₁) hμ h_loc_18141
  have h_le_3987 := integral_depth hm hμ
  rw [← mul_measure_profile μ] at h_le_3987
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (finite_measure_bound_3 B₁) (integral_error_bound B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, sum_icc_eq_sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, integral_error_bound, h_loc_9194]
    congr 1; push_cast; ring
  rw [hsum]
  have stable_subspace_of_commuting_span : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have h_loc_16179 : (finite_measure_bound_3 B₁ : ℝ) * measure_threshold B₁ / A = finite_measure_bound_3 B₁ * h := by rw [h_loc_9194]; ring
  rw [stable_subspace_of_commuting_span, h_loc_16179]
  have hlo_102 : |h * T - μ * ((finite_measure_bound_3 B₁ : ℝ) / 96 * real_measure_profile μ)| ≤
      (1 + finite_measure_bound_3 B₁ * h) * min μ 1 := by
    have e : μ * ((finite_measure_bound_3 B₁ : ℝ) / 96 * real_measure_profile μ) = ∫ c in Ioi 0, depth (finite_measure_bound_3 B₁) c μ := by
      rw [h_le_3987]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (finite_measure_bound_3 B₁ : ℝ) * h * min μ 1 := by positivity
    have h_loc_3855 : h * F 0 ≤ h * ((finite_measure_bound_3 B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have h_le_5987 : 0 ≤ h * F A := mul_nonneg hh h_ne_zero_1014
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have spe_100 : (1 + (finite_measure_bound_3 B₁ : ℝ) * h) * min μ 1 = min μ 1 + (finite_measure_bound_3 B₁ : ℝ) * h * min μ 1 := by ring
    have finite_prime_condition_of_max_valuation_diff : h * ((finite_measure_bound_3 B₁ : ℝ) * min μ 1 / 8) = (finite_measure_bound_3 B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [spe_100]
    constructor <;> linarith
  have integral_polynomial_hypothesis_of_aux_conditions : h * (T / μ) - (finite_measure_bound_3 B₁ : ℝ) / 96 * real_measure_profile μ =
      (h * T - μ * ((finite_measure_bound_3 B₁ : ℝ) / 96 * real_measure_profile μ)) / μ := by
    field_simp
  rw [integral_polynomial_hypothesis_of_aux_conditions, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right hlo_102 hμ.le

theorem measure_profile_approximation {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : finite_measure_bound_3 B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |measure_threshold B₁ / A * ∑ a ∈ Finset.Icc 1 A, (hom_congruence_of_trace_nondegenerate B₁ (integral_error_bound B₁ A a) μ : ℝ) -
        finite_measure_bound_3 B₁ / 96 * real_measure_profile μ| ≤ 7 * measure_threshold B₁ + 1 := by
  have h_le_4147 := twelve_le_measure_bound hB₁
  have h_le_3989 : (finite_measure_bound_3 B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have h_ne_zero_861 : 0 < A := by exact_mod_cast hA'
  have h_mem_2487 := measure_threshold_pos hB₁
  have key := abs_measure_profile_bound hB₁ h_ne_zero_861 hμ
  have h_loc_5629 : ∀ a ∈ Finset.Icc 1 A,
      depth (finite_measure_bound_3 B₁) (integral_error_bound B₁ A a) μ / μ ≤ hom_congruence_of_trace_nondegenerate B₁ (integral_error_bound B₁ A a) μ ∧
        (hom_congruence_of_trace_nondegenerate B₁ (integral_error_bound B₁ A a) μ : ℝ) ≤ depth (finite_measure_bound_3 B₁) (integral_error_bound B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ integral_error_bound B₁ A a := by unfold integral_error_bound; positivity
    have h1 := depth_le_mul_count hB₁ hc hμ
    have h2 := mul_count_le_depth_add hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set Gen_100 := ∑ a ∈ Finset.Icc 1 A, depth (finite_measure_bound_3 B₁) (integral_error_bound B₁ A a) μ / μ with h_loc_6066
  set L := ∑ a ∈ Finset.Icc 1 A, (hom_congruence_of_trace_nondegenerate B₁ (integral_error_bound B₁ A a) μ : ℝ) with hL
  have hs1 : Gen_100 ≤ L := Finset.sum_le_sum fun a ha => (h_loc_5629 a ha).1
  have det_eq_weight_two_minor : L ≤ Gen_100 + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (h_loc_5629 a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := measure_threshold B₁ with h_arg_14319
  have hc1 : Ω / A * Gen_100 ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have nor_101 : Ω / A * L ≤ Ω / A * Gen_100 + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left det_eq_weight_two_minor (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (Gen_100 + A * 6) = Ω / A * Gen_100 + 6 * Ω := by field_simp
    linarith
  have h_loc_22601 : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have h_ne_zero_680 : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have h_loc_11665 : (finite_measure_bound_3 B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (finite_measure_bound_3 B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (finite_measure_bound_3 B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end com_125.ValuativeRankOneBounds
