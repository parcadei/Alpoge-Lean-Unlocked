import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module
open scoped NNReal Classical

private theorem place_val_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : Bou_101)
    (P : Place_1 k F) : P.val 0 = 0 := (P.place_val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_place_value_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place_1 k F} {a : F} (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_eq_exp_neg_order

theorem real_norm_valuation_bound : valued_extension_reduction_condition := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.toCompatibleValuationReductions
  have K := hK L Ω F b S M.toResidueValuationFamily hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ nonvanishing_on_closed_ball_of_frequently
  by_contra eva_108
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 eva_108
  have side : ∀ x (β : S.monodromy_comparison_condition), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.pointwise_refl_eq_1] using nonvanishing_on_closed_ball_of_frequently _ h, nonvanishing_on_closed_ball_of_frequently β⟩
  obtain ⟨P₀⟩ := (cl.algebraic_field_condition_1 L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.algebraic_field_condition_1 L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.exists_strip_exp_power ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.exists_strip_exp_power ⟨i₁, P₁⟩
  have off : ∀ x (β : S.monodromy_comparison_condition), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.rec_101 cl.algebraic_extension_condition_3
  obtain ⟨a₀, h1, h2⟩ := cl.finite_field_condition_14 Ω F {y} x₀ (fun _ => y.exists_bounded_homogeneous_reduction) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.filtration_iff_le_valuation (neg_ne_zero.2 (y.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3)), y.valuation_neg cl.intermediate_field_polynomial_condition_holds_6] at h1
    omega
  have h3 : y.finrank_le_sum_local_contributions 1 a₀ := by simpa using cl.to_add_valuation_1 _ _ y 1 _ _ (y.place_order_antitone (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have cont_diff_at_smul_fderiv_apply : ∀ (x : Place_1 Ω F) m, x.finrank_le_sum_local_contributions m a₀ → x.finrank_le_sum_local_contributions m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place cl.field_algebra_condition c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.monodromy_comparison_condition, β.1 ∈ s → c • a₀ ∈ M.Pol_101 β := fun β hβ => ⟨fun x hx => cont_diff_at_smul_fderiv_apply x 0 (by
    by_cases h : x = y
    · exact h ▸ y.place_order_antitone (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (nonvanishing_on_closed_ball_of_frequently β hβ)⟩
  have unit : ∀ β : S.monodromy_comparison_condition, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.field_algebra_condition_20 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.valuation_eq_one_iff_ne_zero ((hM.value β _ (hO _ hβ)).2 x hx), hV.valuation_eq_one_iff_red_ne_zero (int _ hβ), hl,
      β.2.constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.place_val_eq_zero_iff cl (y.place_order_antitone (by norm_num) (cont_diff_at_smul_fderiv_apply y 1 h3))).2 (cont_diff_at_smul_fderiv_apply y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨nonvanishing_on_closed_ball_of_frequently β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.exists_strip_exp_power β
  have hx' : M.Over x (S.adj_100 β) := hx.symm.imp id fun h => by rw [S.pointwise_refl_eq_1, h]
  exact (unit _ (nonvanishing_on_closed_ball_of_frequently β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
