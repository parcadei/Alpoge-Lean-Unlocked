import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace continuous_map_measure_condition

open MeasureTheory Filter Hyperbolic_1

theorem signed_permutation_count_le : auxiliary_compatibility_condition := by
  intro exists_map_of_projective_relations scaled_matrix_product_expansion ap ws weierstrass_invariants_and_torsion_mem n Y _ _ C φ F s v hC hpc hφ hs hs0 wed_100 hF h_loc_15202
  have hG : C.LocalSectionAxioms := exists_map_of_projective_relations.germ n Y C hC
  have hM : C.FiberCountingMeasure := exists_map_of_projective_relations.mass n Y C hC
  have h_mem_1570 : C.DifferentialExactness := exists_map_of_projective_relations.form n Y C hC
  have module_condition_of_valuation_and_aut : ∀ y ∈ C.base, ContDiffAt ℝ 2 s y := fun y hy =>
    (hs.contDiffAt (hC.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_mem_2368 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 3 - s z - Real.exp (s z)) C.base :=
    (contDiffOn_const.sub hs).sub hs.exp
  have h_loc_13737 : ContinuousOn (fun z => 4 * Real.exp (-s z)) C.base :=
    continuousOn_const.mul hs.continuousOn.neg.rexp
  have hpos : ∀ y ∈ C.base, 0 < 3 - s y - Real.exp (s y) ∧ 0 < 4 * Real.exp (-s y) := by
    intro y hy
    have h1 := hs0 y hy
    have h2 : Real.exp (s y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    exact ⟨by linarith, by positivity⟩
  have h_exists_120 : ∀ x ∈ C.prime_quotient_substitution_relations, 0 ≤ F x ∧ ∀ a,
      0 ≤ (3 - s (C.p x) - Real.exp (s (C.p x))) * C.norm_kronecker_eq_mul φ x a
        - mem_weight_subgroup_of_block_diagonal (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖complex_directional_term (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2 / (4 * Real.exp (-s (C.p x))) ∧
      ‖exi_114 (v x) a‖ ^ 2 ≤ F x * ((3 - s (C.p x) - Real.exp (s (C.p x))) * C.norm_kronecker_eq_mul φ x a
        - mem_weight_subgroup_of_block_diagonal (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖complex_directional_term (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2
          / (4 * Real.exp (-s (C.p x)))) := by
    intro x hx
    obtain ⟨hF0, hFa⟩ := h_loc_15202 x hx
    refine ⟨hF0, fun a => ?_⟩
    obtain ⟨h0, hle⟩ := hFa a
    have key := (scaled_matrix_product_expansion n s (C.p x) a (C.norm_kronecker_eq_mul φ x a) (module_condition_of_valuation_and_aut _ hx) (hs0 _ hx)).2 (hφ.2 x hx a) h0
    exact ⟨h0.trans key, hle.trans (mul_le_mul_of_nonneg_left key hF0)⟩
  have h_loc_7075 := ap n Y C φ F (fun z => 3 - s z - Real.exp (s z)) (fun z => 4 * Real.exp (-s z)) v
    hC hpc hφ h_mem_2368 h_loc_13737 hpos wed_100 hF h_exists_120
  have hφc : ContinuousOn φ C.prime_quotient_substitution_relations := (hG.smooth ℝ φ hφ.1).1
  have h_cont_29 : ContinuousOn (fun x => s (C.p x)) C.prime_quotient_substitution_relations :=
    hs.continuousOn.comp hC.cont.continuousOn (fun x hx => hx)
  have hwc : ContinuousOn (fun x => ((3 - s (C.p x) - Real.exp (s (C.p x)))
      + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x)) C.prime_quotient_substitution_relations :=
    (((continuousOn_const.sub h_cont_29).sub h_cont_29.rexp).add
      (continuousOn_const.mul h_cont_29.neg.rexp)).mul hφc.rexp
  have h_loc_10126 : ∀ x ∈ C.prime_quotient_substitution_relations, 0 < ((3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos _ hx
    positivity
  have first_period_eq : 0 ≤ ∫ x, F x * Real.exp (-φ x) ∂C.μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hM.ae_mem_relations] with x hx
    exact mul_nonneg (h_loc_15202 x hx).1 (Real.exp_pos _).le
  obtain ⟨u, hu, h_loc_14348⟩ := ws n Y C _ v _ hC hwc h_loc_10126 (h_mem_1570.exact v wed_100).1 first_period_eq h_loc_7075
  obtain ⟨u', hme_100, hae⟩ := weierstrass_invariants_and_torsion_mem n Y C u v hC wed_100 h_loc_14348
  refine ⟨u', hme_100, ?_⟩
  calc ∫⁻ x, wt u' (fun x => φ x - s (C.p x)) x ∂C.μ
      ≤ ∫⁻ x, 8 * ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ := by
        apply lintegral_mono_ae
        filter_upwards [hM.ae_mem_relations, hae] with x hx hxu
        rw [wt, hxu, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨pol_110, polynomial_relation_iff⟩ := hpos _ hx
        have h_loc_9582 := (scaled_matrix_product_expansion n s (C.p x) 0 0 (module_condition_of_valuation_and_aut _ hx) (hs0 _ hx)).1
        have hT : 0 < (3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)) := by
          linarith
        have he : Real.exp (s (C.p x)) ≤ 8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
            + 4 * Real.exp (-s (C.p x))) := by
          rw [le_div_iff₀ hT]; linarith
        have hE := Real.exp_pos (φ x)
        rw [show -(φ x - s (C.p x)) = s (C.p x) - φ x by ring, Real.exp_sub]
        calc ‖u x‖ ^ 2 * (Real.exp (s (C.p x)) / Real.exp (φ x))
            ≤ ‖u x‖ ^ 2 * ((8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x)))) / Real.exp (φ x)) := by gcongr
          _ = 8 * (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) := by
              rw [div_div, mul_div_assoc', mul_div_assoc', mul_comm (‖u x‖ ^ 2) 8]
    _ = 8 * ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ 8 * ENNReal.ofReal (∫ x, F x * Real.exp (-φ x) ∂C.μ) := by gcongr
    _ = ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end continuous_map_measure_condition

theorem continuous_map_measure_condition : auxiliary_compatibility_condition := by
  exact continuous_map_measure_condition.signed_permutation_count_le

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
