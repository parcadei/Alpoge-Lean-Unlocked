module
public import P.InvariantPairApproximation_M30483
public import P.WeightedFiberComparison_M05796
public import P.PolynomialSumBound_M52273
public import P.InvariantPairPrimeApproximation_M63448
public import P.IndexedPresentationEstimate_M73593
public import P.ExistsUniformWeightPowerBound_M38826

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L}


private theorem inner_product_eq_profile_comparison {p : ℕ} [Fact p.Prime] (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.sum_100 p n a b = profile_comparison n a b := by
  unfold Cone.sum_100 profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [local_profile_eq_self hW hlo (ha m), local_profile_eq_self hW hlo (hb m)]
  unfold Ari_102.Pri_101.pri_101
  refine integral_real_line_eq_mellin fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

private theorem profile_comparison_self_le_log {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : profile_comparison n a a ≤ n * Real.log Y := by
  unfold profile_comparison
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have harnack_imaginary_part : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) : |isi_100 (J.Y X) ^ 2 - profile_comparison sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, h_loc_14536, hP⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (J.names X hX) sc.ultrascale_error_lt_one
  obtain ⟨E, hE⟩ := J.invariant_pair_prime_approximation w hX P h_loc_14536
  have hd := hP E (hE.mono (by linarith [sc.tau_pos]))
  have h7 := sc.ω.seven_le_mem P h_loc_14536
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P h_loc_14536).1
  have hc : isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ^ 2 = profile_comparison sc.n a a := by
    rw [← pairing_self_eq_norm_sq, w.cone_pairing_eq P h7 J.concatenate_intervals J.concatenate_intervals hE.1, inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo J.supp J.supp]
  have h_le_6454 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith [(sc.exists_computable_growth_exponent P h_loc_14536).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2, (sc.exists_computable_growth_exponent P h_loc_14536).1, (sc.exists_computable_growth_exponent P h_loc_14536).2]⟩
  have h_loc_1514 : profile_comparison sc.n a a ≤ sc.T := (profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454 hs).trans sc.log_bound_eq
  have hxc : |isi_100 (J.Y X) - isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E)| ≤ sc.e := by
    rw [← (w.projection_preserves_coordinate_and_size (J.generated_algebra_of_ideal_bounds h_loc_14536) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have h_loc_6340 : isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hc ▸ h_loc_1514)
  have he1 : sc.e ≤ 1 := sc.ultrascale_error_lt_one.le
  rw [← hc]
  exact abs_sq_sub_sq_le_2 (matrix_norm_nonneg _) (matrix_norm_nonneg _) hxc h_loc_6340 sc.ramification_index_pos he1 sc.hundred_le_thirtieth_power

theorem FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X) : isi_100 (J.Y X) ≤ 2 * √sc.T := by
  have h := J.abs_sq_sub_profile_le w hX
  obtain ⟨P, h_loc_14536, -⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (J.names X hX) sc.ultrascale_error_lt_one
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_mem P h_loc_14536
  have h_le_6454 : 1 ≤ sc.Y := by linarith [(sc.exists_computable_growth_exponent P h_loc_14536).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.exists_computable_growth_exponent P h_loc_14536).1, (sc.exists_computable_growth_exponent P h_loc_14536).2]⟩
  have h_loc_1514 : profile_comparison sc.n a a ≤ sc.T := (profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454 hs).trans sc.log_bound_eq
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hsq : isi_100 (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt adj_101.le]
    have h_loc_6344 : sc.e * sc.T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sc.linear_count_le_log_cube adj_101.le
      rwa [div_mul_cancel₀ 1 adj_101.ne'] at this
    linarith [le_abs_self (isi_100 (J.Y X) ^ 2 - profile_comparison sc.n a a), sc.hundred_le_thirtieth_power]
  exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) (by norm_num)).1 hsq

theorem FlatUltrafilterModel.InvariantPairApproximation.pairing_sub_profile_bound {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    (hc : w.extension_set_of_finset ≤ sc.T) (J' : w.InvariantPairApproximation sc β q a') {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (J.Y X) (J'.Y X) - profile_comparison sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.ramification_index_pos
  have he1 := sc.ultrascale_error_le
  have hT := sc.hundred_le_thirtieth_power
  have hτ := sc.tau_pos
  have good : ∀ P ∈ sc.ω.S, ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n (sc.τ / 10) E (w.conjugate_integer_family β X) →
      isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ^ 2 = profile_comparison sc.n a a ∧
        isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) ^ 2 = profile_comparison sc.n a' a' ∧
        dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) ^ 2 =
          profile_comparison sc.n a a + profile_comparison sc.n a' a' - 2 * profile_comparison sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.seven_le_mem P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P hP).1
    have hu := hE.1
    have e1 : isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ^ 2 = profile_comparison sc.n a a := by
      rw [← pairing_self_eq_norm_sq, w.cone_pairing_eq P h7 J.concatenate_intervals J.concatenate_intervals hu, inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo J.supp J.supp]
    have e2 : isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) ^ 2 = profile_comparison sc.n a' a' := by
      rw [← pairing_self_eq_norm_sq, w.cone_pairing_eq P h7 J'.concatenate_intervals J'.concatenate_intervals hu, inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo J'.supp J'.supp]
    have spe_100 : matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) = profile_comparison sc.n a a' := by
      rw [w.cone_pairing_eq P h7 J.concatenate_intervals J'.concatenate_intervals hu, inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [dist_sq_eq_symm_integral, e1, e2, spe_100]
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, lie_103⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω hM (by linarith)
  obtain ⟨inverse_matrix_relations, h_loc_1940⟩ := J.invariant_pair_prime_approximation w hX P0 hP0
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := good P0 hP0 inverse_matrix_relations h_loc_1940
  have hQ : sc.ω.hol_101 (sc.e + sc.e) fun P => dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X)) ≤
      dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) + 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.invariant_pair_prime_approximation w hX P hP
    obtain ⟨-, -, map_ring_bifiltration_exp_mul_exp⟩ := good P hP E hE
    have h_loc_19178 : dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) =
        dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) := by
      rw [← Real.sqrt_sq dist_nonneg, map_ring_bifiltration_exp_mul_exp, ← lift_compatibility_of_intertwining, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E (hE.mono (by linarith))
    have t1 := dist_triangle_right (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E)
    have t2 := dist_triangle (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E)
    calc dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X))
        ≤ dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) + dist (w.dist_le_of_rare_residue_error P (J'.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) := t1
      _ ≤ (dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) +
            dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E)) +
            dist (w.dist_le_of_rare_residue_error P (J'.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' E) := add_le_add_left t2 _
      _ ≤ (sc.e + dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations)) + sc.e :=
          add_le_add (add_le_add d1 h_loc_19178.le) d2
      _ = dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) + 2 * sc.e := by ring
  have height_linear_forms_le := w.dist_le_of_residue_dist_le sc (J.approx X hX) (J'.approx X hX) J.generated_algebra_of_ideal_bounds hc (by linarith) hQ
  have d1 := lie_103.1 inverse_matrix_relations (h_loc_1940.mono (by linarith))
  have d2 := lie_103.2 inverse_matrix_relations (h_loc_1940.mono (by linarith))
  have h_loc_10644 := w.residue_measure_estimate P0 (J.Y X) (J'.Y X)
  have hei_109 : dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have matrix_submodule_bound_combined : dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) ≤
        dist (w.dist_le_of_rare_residue_error P0 (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) + dist (w.dist_le_of_rare_residue_error P0 (J.Y X)) (w.dist_le_of_rare_residue_error P0 (J'.Y X)) +
          dist (w.dist_le_of_rare_residue_error P0 (J'.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) := by
      have := dist_triangle4 (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.dist_le_of_rare_residue_error P0 (J.Y X)) (w.dist_le_of_rare_residue_error P0 (J'.Y X))
        (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations)
      rwa [dist_comm (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.dist_le_of_rare_residue_error P0 (J.Y X))] at this
    linarith
  have hx : |isi_100 (J.Y X) - isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations)| ≤ sc.e := by
    rw [← (w.projection_preserves_coordinate_and_size (J.generated_algebra_of_ideal_bounds hP0) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |isi_100 (J'.Y X) - isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations)| ≤ sc.e := by
    rw [← (w.projection_preserves_coordinate_and_size (J.generated_algebra_of_ideal_bounds hP0) (J'.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.seven_le_mem P0 hP0
  have h_le_6454 : 1 ≤ sc.Y := by linarith [(sc.exists_computable_growth_exponent P0 hP0).2]
  have h_loc_1514 : ∀ {b : ℕ → ℝ → ℝ≥0}, w.InvariantPairApproximation sc β q b → profile_comparison sc.n b b ≤ sc.T := fun {b} K =>
    (profile_comparison_self_le_log K.concatenate_intervals.1 K.le_one h_le_6454 fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.exists_computable_growth_exponent P0 hP0).1, (sc.exists_computable_growth_exponent P0 hP0).2]⟩).trans
      sc.log_bound_eq
  have h_le_5896 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_loc_23778 : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (matrix_norm_nonneg _) (g1 ▸ h_loc_1514 J)
  have h_mem_2362 := hcs (matrix_norm_nonneg _) (g2 ▸ h_loc_1514 J')
  have hD : dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) ≤ 2 * √sc.T := by
    have := dist_triangle (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) 0 (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations)
    rw [dist_comm 0] at this
    exact this.trans (by unfold isi_100 at hcx h_mem_2362; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have uniform_arithmetic_bounds := abs_sq_sub_sq_le (matrix_norm_nonneg _) (matrix_norm_nonneg _) hx hcx (by linarith)
  have index_scale := abs_sq_sub_sq_le (matrix_norm_nonneg _) (matrix_norm_nonneg _) hy h_mem_2362 (by linarith)
  have norm_sq_mul_pow_le_sum_of_squares := abs_sq_sub_sq_le dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : matrix_family_bilinear_form (J.Y X) (J'.Y X) = (isi_100 (J.Y X) ^ 2 + isi_100 (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have h_loc_4070 : profile_comparison sc.n a a' = (isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) ^ 2 + isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) ^ 2 -
      dist (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.con_100 P0 sc.n a' inverse_matrix_relations) ^ 2) / 2 := by rw [g1, g2, lift_compatibility_of_intertwining]; ring
  rw [hip, h_loc_4070]
  have uniform_points_of_dehomogenization : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left h_loc_23778 he.le
  have h_loc_6344 : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at uniform_arithmetic_bounds index_scale norm_sq_mul_pow_le_sum_of_squares ⊢
  constructor <;> linarith [uniform_arithmetic_bounds.1, uniform_arithmetic_bounds.2, index_scale.1, index_scale.2, norm_sq_mul_pow_le_sum_of_squares.1, norm_sq_mul_pow_le_sum_of_squares.2]

theorem FlatUltrafilterModel.InvariantPairApproximation.pair_approximation_comparison {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    (hc : w.extension_set_of_finset ≤ sc.T) (J' : w.InvariantPairApproximation sc β q' a) {X : characteristic_locus → mem_of_coordinate_extension w.D q} {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X)
    (hX' : siegel_uniformization_1 X') (h : thi_100 (fun o => w.conjugate_integer_family β X o ≠ w.conjugate_integer_family β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.tau_pos
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.hol_101 (sc.e + sc.e) fun P => dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X')) ≤ 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.invariant_pair_prime_approximation w hX P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E ((hE.prime_power_lift_compatibility h).mono (by linarith))
    calc dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X'))
        ≤ dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) + dist (w.dist_le_of_rare_residue_error P (J'.Y X')) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) :=
          dist_triangle_right _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 d2
      _ = 2 * sc.e := by ring
  have := w.dist_le_of_residue_dist_le sc (J.approx X hX) (J'.approx X' hX') J.generated_algebra_of_ideal_bounds hc
    (by linarith [sc.ultrascale_error_le]) hQ
  linarith [sc.ramification_index_pos]

theorem FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) (hc : w.extension_set_of_finset ≤ sc.T) (J' : w.InvariantPairApproximation sc β q' a) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (h : thi_100 (fun o => w.conjugate_integer_family β X o ≠ w.conjugate_integer_family β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.tau_pos
  have he := sc.ramification_index_pos
  have he1 := sc.ultrascale_error_le
  have hT := sc.hundred_le_thirtieth_power
  have h_le_1431 : 0 ≤ τ₀ := le_trans (by unfold thi_100; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have eq_zero_of_rat_mul_integral : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n (sc.τ / 10) E (w.conjugate_integer_family β X) →
      w.prime_power_lift_condition_1 P sc.n (sc.τ / 10) E' (w.conjugate_integer_family β X') →
        dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E') ≤ 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE hle_121
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_6114 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.exists_computable_growth_exponent P hP).2) (Nat.cast_nonneg _)).trans sc.log_bound_eq
    have hpr : thi_100 (fun o => E o ≠ E' o) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := FlatUltrafilterModel.prime_power_lift_condition_1.approximation_disagreement_bound (hE.prime_power_lift_compatibility h) hle_121
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.exists_derivation_over_algebraic_extension.uniformization_error_bound P J.concatenate_intervals J.le_one hE.1 hle_121.1 (hpr.trans (by linarith)) hx h_le_6114
      linarith
    · have hd := w.exists_derivation_over_algebraic_extension.uniformization_error_bound P J.concatenate_intervals J.le_one hE.1 hle_121.1 (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl h_le_6114
      have h_loc_2946 : exists_uniform_approximation_exponent (1 / 2) sc.T ≤ √sc.T := by
        unfold exists_uniform_approximation_exponent
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have h_loc_10886 : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have hei_109 : √(sc.T / 2) ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold exists_uniform_approximation_exponent
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.hol_101 (sc.e + sc.e) fun P => dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X')) ≤
      2 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.invariant_pair_prime_approximation w hX P hP
    obtain ⟨E', hle_121⟩ := J'.invariant_pair_prime_approximation w hX' P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E' (hle_121.mono (by linarith))
    have t1 := dist_triangle_right (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X')) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E')
    have t2 := dist_triangle (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E')
    calc dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (J'.Y X'))
        ≤ dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E') + dist (w.dist_le_of_rare_residue_error P (J'.Y X')) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E') := t1
      _ ≤ (dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) +
            dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E')) +
            dist (w.dist_le_of_rare_residue_error P (J'.Y X')) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E') := add_le_add_left t2 _
      _ ≤ (sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) + sc.e :=
          add_le_add (add_le_add d1 (hcone P hP E E' hE hle_121)) d2
      _ = 2 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have := w.dist_le_of_residue_dist_le sc (J.approx X hX) (J'.approx X' hX') J.generated_algebra_of_ideal_bounds hc (by linarith) hQ
  linarith

end com_125.Field.Quantitative_1
