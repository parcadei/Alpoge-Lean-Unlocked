module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.IndepCoordRestrict_M21759
public import P.BoundedParameterSetAtZero_M54249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.IntegralEstimates_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem sqrt_error_le (hT : modular_divisibility_data_condition_1 sc) : 60 * √(sc.e * sc.T) ≤ neg_mul_error_bound sc 1 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_15812 : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have ten_101 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt adj_101)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt adj_101)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt adj_101) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (h_loc_15812.trans ten_101) hpos
  have h_le_2297 : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt adj_101)]; norm_num
  unfold neg_mul_error_bound
  rw [h_le_2297, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem weighted_product_pairing {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α)) (J' : ∀ α, w.InvariantPairApproximation sc (Q α) (b α)) {X : characteristic_locus → ∀ α, ZMod (Q α)}
    (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y X) ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y X) -
             ∑ α, profile_comparison sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have h_loc_8274 := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (h_loc_8274.1 α), (J α).mean _ (h_loc_8274.1 α)⟩
  have dot_product_singleton_words : ∀ α, (J' α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_loc_8274.1 α), (J' α).mean _ (h_loc_8274.1 α)⟩
  have hip : matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y X) ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y X) =
      ∑ α, matrix_family_bilinear_form ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    FiniteMeasureSum_3.joint_fiber_pairing h_loc_8274.2 m1 dot_product_singleton_words
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => FlatUltrafilterModel.InvariantPairApproximation.pairing_sub_profile_bound (w := w) (J := J α) (J' := J' α)
    (hX := h_loc_8274.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem profile_comparison_smul (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    profile_comparison n (c • a) (c • a) = (c : ℝ) ^ 2 * profile_comparison n a a := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem profile_comparison_smul_right (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    profile_comparison n a (c • a) = (c : ℝ) * profile_comparison n a a := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem weighted_product_comparison {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α))
    (J' : ∀ α, w.InvariantPairApproximation sc (Q α) (c • p α)) :
    SquareCornerBounds (Inv_100.smul c (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have h_loc_5274 := abs_le.1 (weighted_product_pairing J J hX)
  have h_loc_5346 := abs_le.1 (weighted_product_pairing J' J' hX)
  have h12 := abs_le.1 (weighted_product_pairing J J' hX)
  simp only [profile_comparison_smul, profile_comparison_smul_right, ← Finset.mul_sum] at h_loc_5346 h12
  set x := (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y X
  set z := (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y X
  set G := ∑ α, profile_comparison sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, mul_pow, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_form_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_5274.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem integrable_weighted_div_on_positive {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have eq_zero_of_rat_mul_integral : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg eq_zero_of_rat_mul_integral hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem profile_comparison_add_left (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    profile_comparison n (a + b) c = profile_comparison n a c + profile_comparison n b c := by
  unfold profile_comparison
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem profile_comparison_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : profile_comparison n a b = profile_comparison n b a := by
  unfold profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem integrable_on_pair_weight_div {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc Q a) (J' : w.InvariantPairApproximation sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  integrable_weighted_div_on_positive (J.concatenate_intervals.1 m) (J'.concatenate_intervals.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem square_corner_bounds_product_sum {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α)) (J' : ∀ α, w.InvariantPairApproximation sc (Q α) (p' α))
    (invariant_pair_approx : ∀ α, w.InvariantPairApproximation sc (Q α) ((p + p') α)) :
    SquareCornerBounds (add (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
      (Inv_100.wei_100 fun α => (invariant_pair_approx α).toEquivariantApproximation.toInv_100) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have idempotent_1 := abs_le.1 (weighted_product_pairing J J hX)
  have h_ne_zero_1195 := abs_le.1 (weighted_product_pairing J' J' hX)
  have hab := abs_le.1 (weighted_product_pairing J J' hX)
  have hss := abs_le.1 (weighted_product_pairing invariant_pair_approx invariant_pair_approx hX)
  have hsa := abs_le.1 (weighted_product_pairing invariant_pair_approx J hX)
  have qua_113 := abs_le.1 (weighted_product_pairing invariant_pair_approx J' hX)
  have e1 : ∑ α, profile_comparison sc.n ((p + p') α) ((p + p') α) =
      ∑ α, profile_comparison sc.n ((p + p') α) (p α) + ∑ α, profile_comparison sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [profile_comparison_comm, profile_comparison_comm sc.n _ (p α), profile_comparison_comm sc.n _ (p' α)]
    exact profile_comparison_add_left sc.n (integrable_on_pair_weight_div (J α) (invariant_pair_approx α)) (integrable_on_pair_weight_div (J' α) (invariant_pair_approx α))
  have e2 : ∑ α, profile_comparison sc.n ((p + p') α) (p α) =
      ∑ α, profile_comparison sc.n (p α) (p α) + ∑ α, profile_comparison sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [profile_comparison_comm sc.n (p α) (p' α)]
    exact profile_comparison_add_left sc.n (integrable_on_pair_weight_div (J α) (J α)) (integrable_on_pair_weight_div (J' α) (J α))
  have spe_100 : ∑ α, profile_comparison sc.n ((p + p') α) (p' α) =
      ∑ α, profile_comparison sc.n (p α) (p' α) + ∑ α, profile_comparison sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact profile_comparison_add_left sc.n (integrable_on_pair_weight_div (J α) (J' α)) (integrable_on_pair_weight_div (J' α) (J' α))
  set x := (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y X
  set y := (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y X
  set z := (Inv_100.wei_100 fun α => (invariant_pair_approx α).toEquivariantApproximation.toInv_100).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have height_bound_scaled_monomial := pairing_box_add_of_opposite z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [dist_sq_eq_symm_integral, norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, matrix_family_pairing_comm (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem square_corner_family_bound_1 {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α)) (J' : ∀ α, w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ))
    (h_loc_11894 : ∀ α, SquareCornerBounds (global_bound_of_projective_image θ (J α).toEquivariantApproximation.toInv_100) (J' α).toEquivariantApproximation.toInv_100 E) :
    SquareCornerBounds (global_bound_of_projective_image θ (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have h_loc_8274 := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  rw [projective_image_product_apply θ _ X hX]
  set u : σ → w.A.M.F := fun α => (global_bound_of_projective_image θ (J α).toEquivariantApproximation.toInv_100).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(global_bound_of_projective_image θ (J α).toEquivariantApproximation.toInv_100).fix _ (h_loc_8274.1 α), (global_bound_of_projective_image θ (J α).toEquivariantApproximation.toInv_100).mean _ (h_loc_8274.1 α)⟩
  have mv : ∀ α, v α ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_loc_8274.1 α), (J' α).mean _ (h_loc_8274.1 α)⟩
  have h_ne_zero_489 := FiniteMeasureSum_3.joint_fiber_pairing h_loc_8274.2 mu mu
  have h_loc_23247 := FiniteMeasureSum_3.joint_fiber_pairing h_loc_8274.2 mv mv
  have huv := FiniteMeasureSum_3.joint_fiber_pairing h_loc_8274.2 mu mv
  have theta_addition_condition_of_plane_curve : ∀ α, dist (u α) (v α) ≤ E := fun α => h_loc_11894 α _ (h_loc_8274.1 α)
  have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, h_ne_zero_489, h_loc_23247, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, matrix_family_bilinear_form (u α) (u α) + matrix_family_bilinear_form (v α) (v α) - 2 * matrix_family_bilinear_form (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq, ← dist_sq_eq_symm_integral]
      exact pow_le_pow_left₀ dist_nonneg (theta_addition_condition_of_plane_curve α) 2
    calc ∑ α, matrix_family_bilinear_form (u α) (u α) + ∑ α, matrix_family_bilinear_form (v α) (v α) - 2 * ∑ α, matrix_family_bilinear_form (u α) (v α)
        = ∑ α, (matrix_family_bilinear_form (u α) (u α) + matrix_family_bilinear_form (v α) (v α) - 2 * matrix_family_bilinear_form (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem exists_auxiliary_moduli {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hle_130 : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {h_arg_7977 : ℕ} (h_arg_6885 : 1 ≤ h_arg_7977) (hQa : Real.log h_arg_7977 ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (h_arg_7977 : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have continuous_matrix_eq_2 : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have h_lt_325 : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) continuous_matrix_eq_2)
  have ten_101 : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log adj_101]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp hle_130
  have tangent_size_one_of_height_axioms : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have rat_norm_inv_two_le_one : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have tan_101 : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans tangent_size_one_of_height_axioms)
  have h_mem_1226 : 0 < q' := by exact_mod_cast tan_101
  have h_loc_12726 : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) tangent_size_one_of_height_axioms
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have h_loc_5194 : Real.log q' ≤ lo + 1 := by
    have h_loc_809 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log tan_101 this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (h_arg_7977 : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have hme_102 : 0 < T ^ c₀ := pow_pos adj_101 _
  have integral_base_eq : 0 ≤ (h_arg_7977 : ℝ) * T ^ 4 := by positivity
  have h_ne_zero_861 : 0 < A := by have := mul_pos tan_101 hme_102; linarith
  have val_151 : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have valuation_condition_of_analytic_hypotheses : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have h_loc_3705 : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ tan_101] at val_151; linarith
  have h_le_3344 : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left valuation_condition_of_analytic_hypotheses tan_101
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt tan_101)] at this; linarith
  refine ⟨q', q' * k, h_mem_1226, dvd_mul_right _ _, h_loc_12726, h_loc_5194, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos tan_101 hme_102; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le h_ne_zero_861 h_loc_3705
    rw [Real.log_le_iff_le_exp hpos]
    have h_loc_15077 : (0 : ℝ) < h_arg_7977 := by exact_mod_cast h_arg_6885
    have h_loc_24597 : (h_arg_7977 : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log h_loc_15077]; exact Real.exp_le_exp.2 hQa
    have evr_100 : (h_arg_7977 : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [ten_101 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right h_loc_24597 (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have blm_100 : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [ten_101 c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have def_100 : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have par_102 : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have auxiliary_height_bound : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log adj_101]
    rw [auxiliary_height_bound]
    have h_loc_1940 : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right continuous_matrix_eq_2 h_loc_1940]


theorem ceil_scale_log_bound {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end ExtendedRiemannHypothesis_1.IntegralEstimates_1
