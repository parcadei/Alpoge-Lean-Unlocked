import P.LocalSectionInterpolation_M13770

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem split_of_adjoint_spectral_condition : adjoint_spectral_of_integral_extension := by
  intro G h_loc_21030 h_le_3234 polynomial_degree_condition_holds_11 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.adj_100 β) ∈ A := (M.mem_of_valuation_tests hC β).mpr (M.atlas_invariant_under_adjoint β ▸ (hM.par _).1)
  have algebraic_relation_of_cofinite_specializations : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.algebra_map_mem_of_valuation_le_one hC hV β
  obtain ⟨exists_strip_exp_power, val⟩ := polynomial_degree_condition_holds_11 L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.valuation_algebra_map_le_one (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.adj_100 β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.adj_100 β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have homogeneous_eval_ne_zero_and_place := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hf.1 x h) (hg.1 x h)
    have valuation_nat_eq_one_of_comap_eq := x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, wed_100, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := algebraic_relation_of_cofinite_specializations _ (le x h v wed_100)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := h_le_3234 L Ω F t hB X b S M hM β _ (A.sub_mem wed_100 c1)
      obtain ⟨p, hp, q, hq, e2⟩ := local_section_interpolation hC hM β n hc A hx hy algebraic_relation_of_cofinite_specializations
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have spe_100 := congrArg x.val e1
      rw [x.val_sub_1 hC (wed_100.1 x h) (c1.1 x h), valuation_nat_eq_one_of_comap_eq, sub_self, homogeneous_eval_ne_zero_and_place _ (A.add_mem (algebraic_relation_of_cofinite_specializations r hr) s1) _ hu.local_section_valuation_estimate,
        va _ (algebraic_relation_of_cofinite_specializations r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), homogeneous_eval_ne_zero_and_place _ hx _ hp, homogeneous_eval_ne_zero_and_place _ hy _ hq, valuation_nat_eq_one_of_comap_eq,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at spe_100
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v wed_100)), _,
        A.add_mem h1 (A.mul_mem (algebraic_relation_of_cofinite_specializations d d1) (A.mul_mem hp hu.local_section_valuation_estimate)), _,
        A.add_mem h2 (A.mul_mem (algebraic_relation_of_cofinite_specializations d d1) (A.mul_mem hq hu.local_section_valuation_estimate)), d * r, u, hu.local_section_valuation_estimate, ?_, ?_⟩
      · rw [map_mul, pow_succ, spe_100.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.filtration_data_of_injective_cast
  · obtain ⟨x, h⟩ := exists_strip_exp_power
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((h_loc_21030 L Ω F t hB X b S M hM β).1 x h).1.1
      ((h_loc_21030 L Ω F t hB X b S M hM _).1 x (M.over_transform_iff.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (algebraic_relation_of_cofinite_specializations (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (h_loc_21030 L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.not_mem_iff_fixed.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
