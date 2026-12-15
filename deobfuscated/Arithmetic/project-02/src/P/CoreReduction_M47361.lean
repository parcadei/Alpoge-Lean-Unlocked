import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

theorem core_reduction_1 : continuous_section_of_differential_regularity := by
  intro h_loc_5764 lintegral_le_of_superlevel_le base_condition_12 limit
  obtain ⟨c, hc⟩ := base_condition_12
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase h_loc_22876 hanti hf hM
  obtain ⟨B, h_loc_4458, h_arg_6525, hB⟩ := lintegral_le_of_superlevel_le (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.exists_algebraically_closed_lift (B k)).DifferentiablePointGerm F ∧
      (∀ x, C.p x ∈ B k → exists_monic_annihilator_of_commute a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + Hyperbolic_1.exists_bounded_radical_certificate a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (h_loc_22876 k) hf (hM k)
  choose F h_arg_1971 h_lt_1145 h_mem_1399 using hloc
  have h_loc_18476 := h_loc_5764.germ (n + 1) Y C hC
  have h_cont_131 : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold Hyperbolic_1.exists_bounded_radical_certificate; fun_prop) (fun x => ?_)
    have : 0 ≤ Hyperbolic_1.exists_bounded_radical_certificate (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.prime_quotient_substitution_relations := fun k =>
    ((h_loc_18476.smooth ℝ (φ k) (h_loc_22876 k).1).1).add (h_cont_131.const_smul 2).continuousOn
  have h_ne_4 : c * ENNReal.ofReal (1 + Hyperbolic_1.exists_bounded_radical_certificate a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + Hyperbolic_1.exists_bounded_radical_certificate a) * M) hC h_loc_4458 (fun k => (hB k).1.1)
    (h_arg_6525.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) h_ne_4
    (fun k => ⟨h_arg_1971 k, h_mem_1399 k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [h_arg_6525, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have exi_115 : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (h_lt_1145 (ν j) x (h_loc_4458 (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' exi_115)

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
