module
public import P.ExistsIndependentUniformCoupling_M26897
public import P.LocalTransformEqSelfOfSupport_M03691
public import P.EntropyLeOfObservable_M67268
public import P.ObservableRelationPrimePowerZeroOne_M72875

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem small_parameter_sqrt_bound {m : ℕ} [NeZero m] {D : characteristic_locus → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : thi_100 (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (h_le_5775 : 0 ≤ τ₀) (h_loc_6163 : τ₀ ≤ 1 / 4) (h_le_4907 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * τ) T := by
  unfold exists_uniform_approximation_exponent
  apply Real.sqrt_le_sqrt
  have hF := entropy_le_bin_entropy_add_mul_log hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := thi_100 fun ω => D ω ≠ 0 with ht
  have exc_101 : 0 ≤ t := ResidueSums.frame_weight_nonneg _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have h_loc_10850 : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨exc_101, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨exc_101, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have exh_100 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem pairing_sub_le_dist_mul_norm {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x x' y : X) :
    matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y ≤ dist x x' * isi_100 y := by
  have h := ContinuousWeights.pairing_mixed_sub_le x x' y 0
  rw [ContinuousWeights.bilinear_form_zero_right, ContinuousWeights.bilinear_form_zero_right] at h
  unfold isi_100
  linarith

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.galois_joint_uniform_estimate {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q b)
    (MatrixParameterBounds : w.InvariantPairApproximation sc exponents a) {Z X : characteristic_locus → ZMod q} {U₀ : characteristic_locus → ZMod exponents} (hZU : siegel_uniformization_1 (exi_114 Z U₀)) (hX : siegel_uniformization_1 X)
    {τ₀ : ℝ} (h_le_5775 : 0 ≤ τ₀) (h_loc_6163 : τ₀ ≤ 1 / 4) (h_arg_2493 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound U₀ ω) ≤ τ₀)
    {distinguished_group_element adic_matrix_lifting_of_estimates wz : w.A.M.F} (hda : dist distinguished_group_element (MatrixParameterBounds.Y U₀) ≤ sc.e)
    (h_arg_9746 : dist wz (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) →
      dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound U₀) →
      dist (w.A.map_105 P (MatrixParameterBounds.Y U₀)) (w.con_100 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.map_105 P wz) (w.A.map_105 P distinguished_group_element ⊞₂ w.A.map_105 P adic_matrix_lifting_of_estimates) ≤ sc.e)
    (h4 : dist (w.A.map_105 P adic_matrix_lifting_of_estimates) (witt_lift_matrix_condition (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.map_105 P (J.Y X)) (w.A.map_105 P (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ^ 2 ≤
      isi_100 (J.Y X) ^ 2 + isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ^ 2 - 2 * profile_comparison sc.n b a +
        2 * (sc.e * isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) +
          (7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) * (isi_100 (J.Y X) + sc.e)) := by
  obtain ⟨h_loc_8499, hlo_105, h_arg_1179⟩ := uniform_pair_iff.1 hZU
  have int_109 : Loc Z := h_loc_8499.1
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.seven_le_mem P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P hP).1
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_loc_19448 _
  have hτ := sc.tau_pos
  have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
  obtain ⟨uni_109, h_loc_16937⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ sc.n) hX
  have h_le_6658 : modular_event_bound sc.τ uni_109 (exists_uniform_adjoint_residual_bound X) := h_loc_16937.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨weighted_degree, h_le_374, h_arg_5087⟩ := exists_independent_uniform_coupling (m := (P : ℕ) ^ sc.n) hZU
  have h_loc_10781 : modular_event_bound sc.τ weighted_degree (exists_uniform_adjoint_residual_bound U₀) := h_le_374.mono (by
    have hq : (0 : ℝ) < exponents := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponents)
    rw [div_le_iff₀ hq]
    have := MatrixParameterBounds.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have h_loc_24996 : observable_relation (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have h_loc_6175 : siegel_uniformization_1 fun ω => weighted_degree ω + κ (Z ω) := (ModularMeasure_3.shift h_loc_10781.1 h_arg_5087 h_loc_24996).1
  have h_loc_20222 := w.residue_linear_combination_estimate P h7 MatrixParameterBounds.concatenate_intervals MatrixParameterBounds.le_one int_109 κ h_loc_10781.1 h_arg_5087 h_le_6658.1 h_loc_6175
  have h_loc_7832 : Loc fun ω => weighted_degree ω + κ (Z ω) - uni_109 ω :=
    ResidueSums.loc_map_two (ResidueSums.loc_map_two h_loc_10781.1.1 int_109 fun u z => u + κ z) h_le_6658.1.1 fun u v => u - v
  have hpr : thi_100 (fun ω => weighted_degree ω + κ (Z ω) - uni_109 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : thi_100 (fun ω => weighted_degree ω + κ (Z ω) - uni_109 ω ≠ 0) ≤ thi_100 (fun ω => weighted_degree ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound U₀) ω) +
        thi_100 (fun ω => uni_109 ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω ∨ exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound U₀ ω) := by
      apply ResidueSums.measure_le_add_of_cover
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [derivation_residue_set, hκ, exists_uniform_adjoint_residual_bound] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : thi_100 (fun ω => uni_109 ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω ∨ exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound U₀ ω) ≤
        thi_100 (fun ω => uni_109 ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) + thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound U₀ ω) := by
      apply ResidueSums.measure_le_add_of_cover
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [h_loc_10781.2, h_le_6658.2]
  have h_le_4430 : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have h_loc_2689 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) h_loc_19448
    have := sc.log_bound_eq
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_eq_1
    have he0 := sc.ramification_index_pos
    have hT := sc.hundred_le_thirtieth_power
    have h_loc_21736 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_loc_21736 (by norm_num)
    have h_loc_24669 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have h_loc_11946 := small_parameter_sqrt_bound h_loc_7832 hpr h_le_5775 h_loc_6163 hτ.le hτ1 h_le_4430
  set valuation_det_le_of_span := w.con_100 P sc.n b uni_109
  set auxiliary_coordinate_polynomial := w.con_100 P sc.n a uni_109 ⊞₂ witt_lift_matrix_condition (w.A.res P) Z
  have hG : profile_comparison sc.n b a ≤ matrix_family_bilinear_form valuation_det_le_of_span auxiliary_coordinate_polynomial :=
    w.local_pairing_support_formula P h7 (by exact_mod_cast hlo) MatrixParameterBounds.concatenate_intervals J.concatenate_intervals MatrixParameterBounds.supp J.supp h_le_6658.1 int_109
  set u := w.A.map_105 P (J.Y X)
  set v := w.A.map_105 P (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
  have hu : dist u valuation_det_le_of_span ≤ sc.e := h1 uni_109 h_le_6658
  have wed_100 : dist v auxiliary_coordinate_polynomial ≤ 7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.map_105 P wz) ≤ 3 * sc.e := (w.dist_residue_map_le_1 P _ _).trans (by rw [dist_comm]; exact h_arg_9746)
    have d2 : dist (w.A.map_105 P distinguished_group_element) (w.con_100 P sc.n a weighted_degree) ≤ 2 * sc.e := by
      have := (w.dist_residue_map_le_1 P distinguished_group_element (MatrixParameterBounds.Y U₀)).trans hda
      have := h2 weighted_degree h_loc_10781
      linarith [dist_triangle (w.A.map_105 P distinguished_group_element) (w.A.map_105 P (MatrixParameterBounds.Y U₀)) (w.con_100 P sc.n a weighted_degree)]
    have d3 : dist (w.A.map_105 P distinguished_group_element ⊞₂ w.A.map_105 P adic_matrix_lifting_of_estimates) (w.con_100 P sc.n a weighted_degree ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) ≤ 3 * sc.e := by
      have := ContinuousWeights.dist_translate_scaled_sum (w.A.map_105 P distinguished_group_element) (w.A.map_105 P adic_matrix_lifting_of_estimates) (w.con_100 P sc.n a weighted_degree) (witt_lift_matrix_condition (w.A.res P) Z)
      linarith
    have analytic_complexity_bound : dist (w.con_100 P sc.n a weighted_degree ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) auxiliary_coordinate_polynomial ≤ 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.map_105 P wz) (w.A.map_105 P distinguished_group_element ⊞₂ w.A.map_105 P adic_matrix_lifting_of_estimates),
      dist_triangle v (w.A.map_105 P distinguished_group_element ⊞₂ w.A.map_105 P adic_matrix_lifting_of_estimates) (w.con_100 P sc.n a weighted_degree ⊞₂ witt_lift_matrix_condition (w.A.res P) Z),
      dist_triangle v (w.con_100 P sc.n a weighted_degree ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) auxiliary_coordinate_polynomial]
  have h_loc_6260 : isi_100 u = isi_100 (J.Y X) := DenseRationalPlaceSystem.integrality_test_map_residue P _
  have h_loc_21909 : isi_100 v = isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := DenseRationalPlaceSystem.integrality_test_map_residue P _
  have h_le_4300 : isi_100 valuation_det_le_of_span ≤ isi_100 (J.Y X) + sc.e := by
    have := dist_triangle valuation_det_le_of_span u 0
    unfold isi_100 at h_loc_6260 ⊢
    rw [dist_comm] at hu
    linarith
  have ist_101 : matrix_family_bilinear_form valuation_det_le_of_span v - matrix_family_bilinear_form u v ≤ dist valuation_det_le_of_span u * isi_100 v := pairing_sub_le_dist_mul_norm valuation_det_le_of_span u v
  have ite_101 : matrix_family_bilinear_form auxiliary_coordinate_polynomial valuation_det_le_of_span - matrix_family_bilinear_form v valuation_det_le_of_span ≤ dist auxiliary_coordinate_polynomial v * isi_100 valuation_det_le_of_span := pairing_sub_le_dist_mul_norm auxiliary_coordinate_polynomial v valuation_det_le_of_span
  rw [ContinuousWeights.matrix_family_pairing_comm auxiliary_coordinate_polynomial valuation_det_le_of_span, ContinuousWeights.matrix_family_pairing_comm v valuation_det_le_of_span] at ite_101
  have p1 : dist valuation_det_le_of_span u * isi_100 v ≤ sc.e * isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
    rw [h_loc_21909, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold isi_100; exact dist_nonneg)
  have p2 : dist auxiliary_coordinate_polynomial v * isi_100 valuation_det_le_of_span ≤ (7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) * (isi_100 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul wed_100 h_le_4300 (by unfold isi_100; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := auxiliary_coordinate_polynomial)])
  have hd : dist u v ^ 2 = isi_100 u ^ 2 + isi_100 v ^ 2 - 2 * matrix_family_bilinear_form u v := by unfold matrix_family_bilinear_form; ring
  rw [hd, h_loc_6260, h_loc_21909]
  linarith

end com_125
