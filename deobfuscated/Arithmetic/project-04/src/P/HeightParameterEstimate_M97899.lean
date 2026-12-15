import P.AdmissibleScale_M54950

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step scaled_pair_sum)
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

namespace prime_residue_implication

theorem half_le_lower_factor {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem height_parameter_estimate_1 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ real_residue_estimate t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (half_le_lower_factor t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ real_residue_estimate t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [real_residue_estimate, pow_succ, div_eq_mul_inv]
    gcongr
  have spe_100 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have finite_prime_condition_of_max_valuation_diff : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have integral_polynomial_hypothesis_of_aux_conditions : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end prime_residue_implication

open prime_residue_implication in
theorem prime_residue_implication_holds : prime_residue_implication := by
  intro log_terms_le_fractional_powers has_100 polynomial_and_ideal_conditions K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW local_measure_eq hj hQ exh_100 he₁ he₂ h_le_6526 h_loc_679
  obtain ⟨h, log_height_rat_cast_le_1, good⟩ := has_100 U hA hW hj hQ exh_100 he₁ he₂ h_le_6526 h_loc_679
  obtain ⟨hT, dependent_of_height_axioms, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans hT
  have hl : hom_200 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans dependent_of_height_axioms
  have level_ne_one : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (weight_pairing_of_twisted_conjugacy s) s.lam := half_le_lower_factor (by linarith) (by linarith)
  have polynomial_relation_iff : (2 : ℝ) ≤ lie_word_functional_of_graph_condition (hom_200 s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + exists_balanced_sum_decomposition (hom_200 s) / 2)
  have h_lt_325 : (0 : ℝ) < lo (weight_pairing_of_twisted_conjugacy s) s.lam := by linarith
  have h_mem_1944 : 1 ≤ (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam := by nlinarith
  have coe : (((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, scale_tolerance, Real.coe_toNNReal _ h_lt_325.le]
  have eva_108 : lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, scale_tolerance, Real.coe_toNNReal _ h_lt_325.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ • h,
    (log_height_rat_cast_le_1.smul hA (lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_mem_1944)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := polynomial_and_ideal_conditions (𝒮 p) (Q : ℤ) (log_terms_le_fractional_powers hW p) (local_measure_eq p) hj (U.eventually_norm_sub_fderiv_le_second_variable p)
    have adj_101 : lie_word_functional_of_graph_condition (hom_200 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at polynomial_relation_iff
      linarith
    set Z := int_109 p.1 (prime_ideal_extension_step (exists_balanced_sum_decomposition (hom_200 s) + 2)) (fun v => equivariant_prime_family_bound v • U.x p v) Q
    set b := (𝒮 p).T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : lie_word_functional_of_graph_condition (hom_200 s) • exists_branched_fibers_and_pullback (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).exi_102 b = (lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ • (𝒮 p).exi_102 ((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b) := by
      rw [EquivariantResidueModel.map_nnreal_smul, smul_smul, inv_mul_cancel₀ eva_108, one_smul]
    have d2 : dist ((𝒮 p).exi_102 Z) ((𝒮 p).exi_102 ((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b)) ≤
        lie_word_functional_of_graph_condition (hom_200 s) * (3 * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (real_residue_estimate (hom_200 s) + (hom_200 s)⁻¹ ^ 8)) := by
      rw [← e0, EquivariantResidueModel.dist_embedding_eq]
      calc dist Z _ = dist (lie_word_functional_of_graph_condition (hom_200 s) • (lie_word_functional_of_graph_condition (hom_200 s))⁻¹ • Z) (lie_word_functional_of_graph_condition (hom_200 s) • exists_branched_fibers_and_pullback (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ adj_101, one_smul]
        _ = lie_word_functional_of_graph_condition (hom_200 s) * dist ((lie_word_functional_of_graph_condition (hom_200 s))⁻¹ • Z) (exists_branched_fibers_and_pullback (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := MetricCone.dist_smul_smul _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := height_parameter_estimate_1 ht hl
    have h_le_8739 : weight_pairing_of_twisted_conjugacy s = (hom_200 s)⁻¹ ^ 2 := rfl
    rw [← h_le_8739] at key
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, e1, MetricCone.dist_smul_smul, coe]
    have exi_200 := dist_triangle (A.map_105 p.1 h) ((𝒮 p).exi_102 Z) ((𝒮 p).exi_102 ((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h_le_3817 : 14 = lo (weight_pairing_of_twisted_conjugacy s) s.lam * (14 / lo (weight_pairing_of_twisted_conjugacy s) s.lam) := by field_simp
    have h_loc_18580 : (0 : ℝ) < lie_word_functional_of_graph_condition (hom_200 s) := by linarith
    have hsum : dist (A.map_105 p.1 h) ((𝒮 p).exi_102 Z) + lie_word_functional_of_graph_condition (hom_200 s) * (3 * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (real_residue_estimate (hom_200 s) + (hom_200 s)⁻¹ ^ 8)) ≤
        (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂ + 7 / 2 * real_residue_estimate (hom_200 s)) := by
      have hp' : dist (A.map_105 p.1 h) ((𝒮 p).exi_102 Z) ≤ lie_word_functional_of_graph_condition (hom_200 s) * (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h_le_3817] at hp'
      have : (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (14 / lo (weight_pairing_of_twisted_conjugacy s) s.lam + 3 * (hom_200 s)⁻¹ ^ 8) ≤
          (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (real_residue_estimate (hom_200 s) / 2) := by gcongr
      nlinarith
    linarith

end w_arith.E.PrimeResidueEstimates
