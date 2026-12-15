import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {S : FiniteFieldFamily L}

theorem local_section_interpolation (hC : Bou_101) {b : Valuation Ω ℝ≥0} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b M) (β : S.monodromy_comparison_condition) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.adj_100 β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.adj_100 β) ^ (k + 1)) =
        M.par β * p + M.par (S.adj_100 β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem eval_bivariate_terms : ground_finite_span_condition := by
  intro G h_loc_21030 h_le_3234 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  obtain ⟨coeff_single_one_mul_2, nat_cast_le_self_indexed_pow, x1, deformed_anticommutator⟩ := h_loc_21030 L Ω F t hB X b S M hM β
  obtain ⟨h_arg_2316, -, mixed_anticommutator_eq_scaled_delta, y2⟩ := h_loc_21030 L Ω F t hB X b S M hM (S.adj_100 β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · obtain ⟨c, -, h1, h2⟩ := AbsoluteValueExtensionPoint.exists_continuous_integral_sandwich hB b
        ((ratio_multiplier_pos_iff ((map_ne_zero (M.v (S.adj_100 β).1)).mpr fun h => by simp [h] at x1)).mp (deformed_anticommutator hβ).1)
      exact (nat_cast_le_self_indexed_pow c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (nat_cast_le_self_indexed_pow 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.finrank_le_sum_local_contributions 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, abv_100⟩
    refine ⟨⟨hV.valuation_add_le_one_1 h1 h4, ?_⟩, fun x hx => ⟨hC.to_add_valuation_1 _ _ _ _ _ _ (h3 x hx).1 (abv_100 x hx).1, ?_⟩⟩
    · rw [hV.residue_reduction_add _ _ _ h1 h4]
      exact ⟨hC.to_add_valuation_1 _ _ _ _ _ _ h2 h5, β.2.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h2 h5⟩
    · rw [x.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (h3 x hx).1 (abv_100 x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (abv_100 x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, abv_100⟩
    refine ⟨⟨hV.valuation_mul_le_one_1 h1 h4, ?_⟩, fun x hx => ⟨x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (h3 x hx).1 (abv_100 x hx).1, ?_⟩⟩
    · rw [hV.reduce_prime_pow_mul _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h2 h5, β.2.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h2 h5⟩
    · have g1 := b.1.map_add_le (abv_100 x hx).2.le (b.valuation_algebra_map_le_one r)
      rw [sub_add_cancel] at g1
      rw [x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (h3 x hx).1 (abv_100 x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (abv_100 x hx).2 (b.valuation_algebra_map_le_one l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.finrank_le_sum_local_contributions 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.to_add_valuation_1 _ _ _ 0 _ _ (β.2.place_order_antitone zero_le_one h2) (β.2.constant_regular_at_place hC.field_algebra_condition l),
      β.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h2⟩, h3⟩
  have algebraic_relation_of_cofinite_specializations : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.valuation_group_data.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.reduction_eq_of_close (b.valuation_algebra_map_le_one l) hl)))
      fun x _ => ⟨x.constant_regular_at_place hC.field_algebra_condition e, by rwa [x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using algebraic_relation_of_cofinite_specializations 1 (by simp)
      zero_mem' := by simpa using algebraic_relation_of_cofinite_specializations 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := algebraic_relation_of_cofinite_specializations (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (coeff_single_one_mul_2 x hx).1.1⟩⟩
  have hy : M.par (S.adj_100 β) ∈ A := by
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    swap
    · rwa [S.not_mem_iff_fixed.mp hβ]
    have h := (ratio_multiplier_pos_iff ((map_ne_zero (M.v (S.adj_100 (S.adj_100 β)).1)).mpr fun h => by simp [h] at mixed_anticommutator_eq_scaled_delta)).mp
      (y2 (S.adjoint_mem_iff.mpr hβ)).1
    rw [S.pointwise_refl_eq_1] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.ad_mul_vec_eq_zero_map _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.over_transform_iff.mpr hx), by simpa using (h_arg_2316 x (M.over_transform_iff.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := h_le_3234 L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := local_section_interpolation hC hM β n hc A hx hy algebraic_relation_of_cofinite_specializations
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (algebraic_relation_of_cofinite_specializations e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.local_section_valuation_estimate.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.local_section_valuation_estimate.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
