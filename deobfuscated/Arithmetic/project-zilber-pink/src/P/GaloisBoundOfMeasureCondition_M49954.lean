module
public import P.GaloisMeasureCondition_M45469
public import P.GaloisFieldMeasureCondition_M09036
public import P.PrimeMeasureScaleEstimate_M00371
public import P.EvalWeightedHomogeneousScale_M55214
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.Data_M99139
public import P.FamilyBoundComponent_M28500

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

private theorem sqrt_error_le_inv_double {c : ℕ} {T lam lo hi S : ℝ} (hD : LogarithmicEstimates.Data_1 c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.contains_special_linear_growth
  have adj_101 : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.square_scale_le
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have wed_100 : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have mul_vec_mem_kernel : 0 < T⁻¹ := inv_pos.2 adj_101
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [wed_100]
  nlinarith [hsq, h1, mul_vec_mem_kernel, hi1]

set_option maxHeartbeats 800000 in
theorem galois_bound_of_measure_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : galois_measure_condition_1 L) :
    galois_equivariant_approximation_condition L := by
  obtain ⟨bounded_projection_weight, hW⟩ := h
  refine ⟨LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4), ?_⟩
  intro w β T hT h_loc_6340 n j lam lo hi Y Y₀ ω q _ h_le_4595 hjn homogeneous_pred hlo hlh hhi hwi h_loc_3150 h_loc_3706 hΛ h_loc_4191 h_loc_17165
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (bounded_projection_weight + 4 + 1) := ⟨_, rfl⟩
  have eva_108 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := eva_108
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hc0 : LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) ≠ 0 := by have := LogarithmicEstimates.one_le_exp_bound (bounded_projection_weight + 4); omega
  have h_le_3911 : T ≤ lam := (le_self_pow₀ pol_110 hc0).trans homogeneous_pred
  have h_le_5226 : (1 : ℝ) ≤ lam := by linarith
  have h_le_7177 : lam ≤ lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) := le_self_pow₀ h_le_5226 hc0
  have h_loc_20189 : (1 : ℝ) ≤ lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) := one_le_pow₀ h_le_5226
  have h_loc_24331 := (hwi P₀ hP₀).1
  have h_loc_16867 := (hwi P₀ hP₀).2
  have h_lt_1171 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.seven_le_mem P₀ hP₀
    linarith
  have h_le_4727 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_lt_1171]; exact Real.exp_le_exp.2 h_loc_3706
  have hD : LogarithmicEstimates.Data_1 (bounded_projection_weight + 4) T lam lo hi S := ⟨hT, homogeneous_pred, hlo, hlh, hhi, by linarith, hS⟩
  have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_3603 : Real.log q ≤ T := (Real.log_le_iff_le_exp h_mem_1226).2 h_loc_17165
  have h_loc_13118 : 0 ≤ Y ^ n := pow_nonneg h_lt_1171.le n
  have h_mem_1963 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have h_loc_25213 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have h_lt_117 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos h_lt_117 n) ?_) h_loc_3603
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_mem_1963 P hP
      _ ≤ Y ^ n * lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) := le_mul_of_one_le_right h_loc_13118 h_loc_20189
      _ ≤ q := h_loc_4191
  have hS0 : 0 < S := by linarith [hD.one_le_s]
  have h_loc_10516 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_le_3913 : T ≤ 100 * T ^ 2 := by nlinarith
  have h_loc_18083 : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := FlatUltrafilterModel.card_domain_le_bound w
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := le_trans (Nat.cast_nonneg _) hcard
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ S := by
    calc w.extension_set_of_finset ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ h_loc_15926 h_loc_6340 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (bounded_projection_weight + 4 + 1) := pow_le_pow_right₀ h_loc_10516 (by omega)
      _ = S := hS.symm
  have hIn : w.GeneratedFunctionAlgebra ω := h_loc_3150.2.1
  have hreg : w.UltrafilterScale ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.square_scale_le], hD.pow_le_scaled_pow, hD.log_scaled_pow_le, hD.local_parameter_pow.trans hΛ⟩, hIn, h_le_7833⟩
  have hst : prime_family_estimate ω S n (fun (_ : Nat.Primes) (_ : Unit) => bal_100 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => family_bound_component hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.one_le_s,
      fun P hP => (h_loc_25213 P hP).trans hD.parameter_le_scale_1⟩
    have h1 : ((bal_100 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast balanced_indices_estimate_le_one_1 j _ m μ
    linarith [hD.one_le_s]
  have h_loc_15316 : w.EncodingSizeBounds ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans h_loc_6340) h_loc_3603 (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.square_scale_le, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) := mul_le_mul (h_mem_1963 P hP) hD.four_mul_pow_le_lambda_pow (by positivity) h_loc_13118
      _ ≤ q := h_loc_4191⟩
  have hme_102 : (100 * T ^ 2) ^ bounded_projection_weight ≤ (100 * T ^ 2) ^ (bounded_projection_weight + 4) := pow_le_pow_right₀ h_loc_10516 (by omega)
  have h_le_4136 : (hi * S) ^ bounded_projection_weight ≤ (hi * S) ^ (bounded_projection_weight + 4) := pow_le_pow_right₀ hD.one_le_upper_scale (by omega)
  have hlt_200 : 0 ≤ hi := by linarith [hD.one_le_hi]
  have h_mem_195 : w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => bal_100 j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ bounded_projection_weight) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => bal_100 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact balanced_indices_zero _
      rw [hz]
      intro X _
      exact (w.prime_weight_estimate_zero ω hS0.le n _).mono (mul_nonneg hlt_200 (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ pol_110)
      have h_loc_6112 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have h_loc_20046 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_loc_3150.1 P₀ hP₀).1
      have h_loc_8362 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_le_7168 : lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) ≤ 2 * Y₀ := by
        nlinarith [(h_loc_3150.1 P₀ hP₀).2, mul_le_of_le_one_right h_loc_6112 hinv]
      have hSc : (S ^ (bounded_projection_weight + 4))⁻¹ ≤ (S ^ bounded_projection_weight)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.one_le_s    (by omega))
      have h_loc_5707 : w.parameter_size_condition ω Y₀ (S ^ bounded_projection_weight)⁻¹ := FlatUltrafilterModel.parameter_size_condition.mono w (hD.inv_pow_le_inv_scale_pow.trans hSc) h_loc_3150
      have h_loc_5194 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_lt_1171.ne'] at e
          linarith [Real.log_two_lt_d9]
        have hlo_200 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul h_le_4595 hl hlo_200 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_mem_2286 : (hi * S) ^ (bounded_projection_weight + 4) ≤ Y₀ := by linarith [hD.two_mul_pow_le_scale_pow]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (bounded_projection_weight + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_loc_6112 h_loc_8362 n) hD.scale_product_pow_le
          (pow_nonneg (by linarith [hD.one_le_upper_scale]) _) h_loc_13118).trans h_loc_4191
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ bounded_projection_weight ≤ q :=
        (mul_le_mul_of_nonneg_left h_le_4136 (pow_nonneg h_loc_6112 n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.lo_pos_and_le, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left hlt_200 hD.one_le_s)
      have h_loc_12721 : (S * hi / lo) ^ bounded_projection_weight ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.moment_bound_le_exp_neg
      have h_le_2918 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_loc_17165.trans (Real.exp_le_exp.2 h_le_3913)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (h_loc_6340.trans h_le_3913) h_loc_18083
        (hme_102.trans hD.scaled_square_pow_le) h_loc_5707 h_loc_5194 hj hjn hD.one_le_lower_scale h_loc_12721 hlh (h_le_4136.trans h_mem_2286)
        (h_le_4136.trans (hD.scale_product_pow_le.trans hΛ)) hq'' h_le_2918
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_loc_10516
  have hB : hi * (100 * T ^ 2) ^ bounded_projection_weight ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left hme_102 hlt_200).trans hD.scaled_quadratic_pow_le
  have h_loc_9104 := h_mem_195.exit hreg hst h_loc_15316 hB (by positivity) he1
  have h_loc_11213 : ∀ X : characteristic_locus → mem_of_coordinate_extension w.D q, siegel_uniformization_1 X → ∀ P ∈ ω.S, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_lift_condition_1 P n (local_component_lifting S) E (w.conjugate_integer_family β X) := by
    intro X hX P hP
    have hSp : P ∈ w.GermExpressionBound := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.exists_prime_power_coordinate_pair hSp (n := n) (β := β) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_loc_15316 ()).2 P hP
    have h_loc_6700 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold local_component_lifting
    rw [inv_pow, div_le_iff₀ h_mem_1226]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ h_loc_6700.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h_ne_zero_1186 h_loc_6700.le]) (inv_nonneg.2 h_loc_6700.le)
  obtain ⟨ζ⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.prime_measure_scale_estimate_2 (family_bound_component hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => balanced_indices_estimate_le_one_1 j _ i μ) (S := T) h_loc_25213 hD.weierstrass_bound_of_root_heights hD.inv_fourth_pow_le_quarter h_loc_11213 h_loc_9104
  have hlo_101 := sqrt_error_le_inv_double hD
  have h_le_4696 := hD.lex_product_le
  have adj_101 : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 adj_101.le
  have h_le_2133 : hi * (100 * T ^ 2) ^ bounded_projection_weight + S ^ 30 ≤ lam * T ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent (bounded_projection_weight + 4) := by
    nlinarith [hD.prime_parameter_growth_bound, mul_le_mul_of_nonneg_left hme_102 hlt_200]
  obtain ⟨ζ', -⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono w ζ hD.weighted_sum_le_of_margin h_le_2133
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end com_125.Field.Quantitative_1
