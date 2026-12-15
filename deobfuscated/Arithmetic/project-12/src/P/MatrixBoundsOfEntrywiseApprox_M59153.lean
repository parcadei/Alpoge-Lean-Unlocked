import P.ExistsUniformValuationBoundOfIsAlgebra_M51469
import P.ReconstructionOfCoeffNeZero_M33891

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

section h_arg_12638
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : PolynomialReconstructionConditions l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem BoundedArithmeticTheta.mab_100 {c : K} (h : BoundedArithmeticTheta c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → SmallRangeSequence c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.valuation_bound_of_canonical_data t t'.2, t, t'.1⟩

variable (A j) in
theorem based_comparison_of_relative_point (hc : A.c j ≠ 0) (h : SmallRangeSequence (A.c j) 0 ρ) (S : DirectionalValuationData p K F D) (d : S.Dir)
    (h0 : S.wei_121 = (A.H j).v 0 ρ) (hw : RelativeDifferentialPointData A j 0 ρ o (S.w d)) : BasedComparisonFamily S d := by
  obtain ⟨h_ne_zero_319, h_loc_8506, hst⟩ := A.valuation_condition_at_each_index j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : BoundedArithmeticTheta (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → eta_100 (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((sum_109 (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (h_ne_zero_319 * τ) ≠ 0 ∧
      Real.log (‖h_ne_zero_319‖ * max ‖((sum_109 (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ eta_100 (S.w d (D g / g - ι (h_ne_zero_319 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := reconstruction_of_coeff_ne_zero.aeval_ne_zero_of_ratio_close _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, shifted_commutator_sandwich_eq_zero, mul_106, a1, a2⟩ := reconstruction_of_coeff_ne_zero.exists_local_weight_intervals P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', ad_inclusion_eq, evr_100, blm_100⟩ := reconstruction_of_coeff_ne_zero.exists_local_weight_intervals Q (fun e => power_growth_estimate_of_le_pow (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        reconstruction_of_coeff_ne_zero.padic_root_condition P t k ∧ reconstruction_of_coeff_ne_zero.padic_root_condition Q t k' := by
      have l1 := min_le_left ε ε'
      have exists_square_decomposition_of_quartic := min_le_right ε ε'
      cases o
      · exact ⟨mul_106, ad_inclusion_eq, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, blm_100 t (by linarith) t2⟩⟩
      · exact ⟨shifted_commutator_sandwich_eq_zero, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), evr_100 t t1 (by linarith)⟩⟩
    obtain ⟨r, tendsto_inv_pow_at_top_zero, -, -, r1, r2⟩ := hd.mab_100 (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.relative_differential_annulus_bound h.2.1 hg (n := (k : ℤ) - k') tendsto_inv_pow_at_top_zero r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (reconstruction_of_coeff_ne_zero.small_range_sequence_estimate_1 (A.H j).toFermionicVacuumRelations σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((sum_109 (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : IntegralMatrixHypotheses (A.c j) 0 ρ o fun σ => D g / g - ι (h_ne_zero_319 * τ) ≠ 0 ∧
        Real.log (‖h_ne_zero_319‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ eta_100 ((A.H j).v 0 σ (D g / g - ι (h_ne_zero_319 * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos tendsto_inv_pow_at_top_zero p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log tendsto_inv_pow_at_top_zero r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff tendsto_inv_pow_at_top_zero s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 tendsto_inv_pow_at_top_zero).1 (by linarith [t2.2]))⟩
      have mollify_support_and_fderiv := dom _ (r2 σ this.1 this.2).2
      exact reconstruction_of_coeff_ne_zero.uniform_section_comparison (A.H j).toFermionicVacuumRelations h_ne_zero_319 h_loc_8506 hst σ s g hg P Q (hs 0 σ s) k k' mollify_support_and_fderiv.1 mollify_support_and_fderiv.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.pullback_of_parameter_condition h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (h_ne_zero_319 * τ) = x at *
    generalize Real.log (‖h_ne_zero_319‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have cont_diff_at_smul_fderiv_apply : IntegralMatrixHypotheses (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - eta_100 (S.w d x)) / (|(sum_109 (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, curve_point_vanishing_of_fiber_hypotheses⟩ := ((ev.eve_100 cont_diff_at_smul_fderiv_apply).eve_100 (hw x x0)).pullback_of_parameter_condition h
    have integer_ring_criterion_of_saturation := (lt_div_iff₀ (by positivity)).1 c2
    have curve_point_bound_of_auxiliary_bounds := c1.2
    rw [curve_point_vanishing_of_fiber_hypotheses] at curve_point_bound_of_auxiliary_bounds
    nlinarith [neg_abs_le (sum_109 (S.w d x) : ℝ)]
  refine ⟨h_ne_zero_319, h_loc_8506, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : sum_109 (S.w d g) = 0
    · rw [hm]
      simp
    have h_loc_22619 : ((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((sum_109 (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 h_loc_22619
    obtain ⟨eva_108, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at eva_108 hle
    have e1 : ((sum_109 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_319 =
        algebraMap (PadicAlgCl p) F (((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_319) := by
      rw [map_mul, map_intCast]
    have uniform_intermediate_valuation_condition_1 : ((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_319 ≠ 0 := mul_ne_zero h_loc_22619 h_loc_8506
    rw [e1, reconstruction_of_coeff_ne_zero.base_value_le_iff S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 uniform_intermediate_valuation_condition_1) eva_108, hconst _ uniform_intermediate_valuation_condition_1, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have h_loc_7737 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_loc_10005 : ‖((sum_109 (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / h_ne_zero_319‖ := by
      by_contra eva_108
      obtain ⟨hx, hle⟩ := hbound g hg (κ / h_ne_zero_319) eva_108
      rw [mul_div_cancel₀ _ h_loc_8506] at hx hle
      have hle' : S.wei_121 (algebraMap (PadicAlgCl p) F κ) ≤
          S.wei_121 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [reconstruction_of_coeff_ne_zero.base_value_le_iff S d h_loc_7737 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖h_ne_zero_319‖ * ‖κ / h_ne_zero_319‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_loc_8506)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have h_loc_22619 : ((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_loc_10005
      exact div_ne_zero hκ' h_loc_8506 h_loc_10005
    have uniform_intermediate_valuation_condition_1 : ((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_319 ≠ 0 := mul_ne_zero h_loc_22619 h_loc_8506
    have hnorm : ‖((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_319‖ = ‖κ‖ := by
      rw [norm_mul, h_loc_10005, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_loc_8506)]
    have e1 : ((sum_109 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_ne_zero_319 =
        algebraMap (PadicAlgCl p) F (((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_319) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((sum_109 (S.w d g) : ℤ) : PadicAlgCl p) * h_ne_zero_319)
        ≠ 0 := (_root_.map_ne_zero _).2 uniform_intermediate_valuation_condition_1
    rw [e1]
    apply le_antisymm
    · rw [reconstruction_of_coeff_ne_zero.base_value_le_iff S d hm0 h_loc_7737, hconst _ uniform_intermediate_valuation_condition_1, hconst _ hκ', hnorm]
    · rw [reconstruction_of_coeff_ne_zero.base_value_le_iff S d h_loc_7737 hm0, hconst _ uniform_intermediate_valuation_condition_1, hconst _ hκ', hnorm]
end h_arg_12638

end prime_valuation_condition_holds_2

end w_arith.BaseValGeom
