import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_bound_of_height

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem regular_div_iff (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {a g : F} (hg : g ≠ 0) :
    P.finrank_le_sum_local_contributions 0 (a / g) ↔ P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.local_contribution_bound_zero _, fun _ => P.local_contribution_bound_zero _⟩
  · rw [P.filtration_iff_le_valuation (div_ne_zero ha hg), P.filtration_iff_le_valuation ha, P.ord_div hM ha hg]
    constructor <;> intro h <;> linarith

end valuation_bound_of_height

theorem valuation_bound_of_height : valuation_fiber_condition := by
  intro k hR continuous_matrix_eq hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h h_loc_8599 log_height_le_of_size_bound hfin
  have cl := k.has_100
  have h_loc_4432 := cl.intermediate_field_polynomial_condition_holds_6
  have h_diff_76 := cl.to_add_valuation_1
  have kronecker_mul_vec_apply_1 := k.normal_level_of_local_section ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := continuous_matrix_eq L Ω F t ht X b S M hM G hG
  obtain ⟨h_arg_8075, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, coordinate_value_sup M G i ≠ 0 := g1.2.2.1
  have h_lt_710 : ∀ i, 0 < coordinate_value_sup M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have h_le_4151 : ∀ (β : S.monodromy_comparison_condition) j, (j = β.1 ∨ j = (S.adj_100 β).1) → M.v j (G β) = coordinate_value_sup M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : Place_1 Ω F, height_ratio_le M G x = -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (Place_1 L (S.K i)) := fun i => by
    have := cl.algebraic_field_condition_1 L (S.K i)
    infer_instance
  let P0 : ∀ i, Place_1 L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (coordinate_value_sup M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => h_lt_710 i
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩ := k.approx L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction ht b) S.ι M.v hM.inj
    (fun i => kronecker_mul_vec_apply_1.valuation_condition_9 i) (fun i => h ⟨i, P0 i⟩) m hm0
  have h_loc_6604 : ∀ i, M.v i (pair_eq_code_of_equality - h ⟨i, P0 i⟩) ≤ coordinate_value_sup M G i := fun i =>
    (eq_zero_of_rat_mul_integral i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (h β - pair_eq_code_of_equality) ≤ coordinate_value_sup M G β.1 := by
    intro β
    have e : h β - pair_eq_code_of_equality = (h β - h ⟨β.1, P0 β.1⟩) - (pair_eq_code_of_equality - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (log_height_le_of_size_bound β.1 β.2 (P0 β.1)) (h_loc_6604 β.1))
  have hB : ∀ (β : S.monodromy_comparison_condition) j, (j = β.1 ∨ j = (S.adj_100 β).1) →
      M.v j (h β - pair_eq_code_of_equality) ≤ coordinate_value_sup M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (h_loc_8599 β).2.2
      have hpos : 0 < M.v (S.adj_100 β).1 (G β) := by
        rw [h_le_4151 β _ (Or.inr rfl)]
        exact h_lt_710 _
      rw [map_div₀, div_le_one hpos, h_le_4151 β _ (Or.inr rfl)] at h1
      have e : h β - pair_eq_code_of_equality = -(h (S.adj_100 β) - h β) + (h (S.adj_100 β) - pair_eq_code_of_equality) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.adj_100 β)))
      rw [Valuation.map_neg]
      exact h1
  have int_109 := hfin.union hG.fin
  obtain ⟨f1, h_arg_14192, h_arg_3549⟩ := (cl.dual_intermediate_field_bound Ω F X (height_ratio_le M G) int_109.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have tan_101 : q = 0 := by
      have h' : q ∈ galois_double_theta_translate Ω ((1 : ℤ) • X.K + -height_ratio_le M G) := hq
      rw [one_smul, ← sub_eq_add_neg, h_arg_8075] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst tan_101
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.field_algebra_condition_23 Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have hlo_168 : ∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions (-(height_ratio_le M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ int_109.toFinset
    · exact h_arg_14192 x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : height_ratio_le M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := h_arg_3549 x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.local_bound_sub h_loc_4432 h_diff_76 h1 hx'.1
  have h_le_2234 : ∀ ℓ ∈ galois_double_theta_translate Ω (height_ratio_le M G), ∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions (-(height_ratio_le M G x)) ℓ :=
    fun ℓ hℓ => (cl.algebraic_extension_condition_1 Ω F (height_ratio_le M G) ℓ).mp hℓ
  set E := galois_double_theta_translate Ω (height_ratio_le M G) with hE
  set g := f1 - pair_eq_code_of_equality with hg
  have : FiniteDimensional Ω E := cl.field_algebra_condition_18 Ω F (height_ratio_le M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have h_mem_530 : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have h_loc_12504 := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, h_le_18, h_le_85, h_loc_21870⟩ := ((k.valuation_group_data.norm Ω F (F ⧸ E) b.1).period_pair_map (valuation_norm M G) E.mkQ W
    h_loc_12504).2 (E.mkQ g) (Submodule.mem_map_of_mem h_mem_530)
  have stable_subspace_of_commuting_span : ∀ ℓ ∈ E, valuation_norm M G v ≤ valuation_norm M G (g + ℓ) := by
    intro ℓ hℓ
    rw [h_loc_21870]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem h_mem_530 (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have hlo_200 : v - g ∈ E := by
    have := h_le_85
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ valuation_norm M G ψ * coordinate_value_sup M G j := fun ψ j => by
    have h1 : M.v j ψ / coordinate_value_sup M G j ≤ valuation_norm M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / coordinate_value_sup M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (h_lt_710 j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * valuation_norm M G v ≤ 1 → ∀ β : S.monodromy_comparison_condition,
      r • ((v + pair_eq_code_of_equality - h β) / G β) ∈ M.Pol_101 β := by
    intro r hr1 hrm β
    have h_loc_9170 : ∀ j, (j = β.1 ∨ j = (S.adj_100 β).1) →
        M.v j (r • ((v + pair_eq_code_of_equality - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_le_4151 β j hj]
        exact h_lt_710 j
      rw [kronecker_mul_vec_apply_1.smul, map_div₀, mul_div_assoc', div_le_one hpos, h_le_4151 β j hj]
      have e : v + pair_eq_code_of_equality - h β = v + -(h β - pair_eq_code_of_equality) := by ring
      have h1 : M.v j (v + pair_eq_code_of_equality - h β) ≤ max (M.v j v) (M.v j (h β - pair_eq_code_of_equality)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + pair_eq_code_of_equality - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - pair_eq_code_of_equality)) :=
            mul_le_mul' le_rfl h1
        _ ≤ coordinate_value_sup M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - pair_eq_code_of_equality)) with ⟨h_le_8669, -⟩ | ⟨h_le_8669, -⟩ <;>
              rw [h_le_8669]
            · calc b.1 r * M.v j v ≤ b.1 r * (valuation_norm M G v * coordinate_value_sup M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * valuation_norm M G v) * coordinate_value_sup M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * coordinate_value_sup M G j := mul_le_mul' hrm le_rfl
                _ = coordinate_value_sup M G j := one_mul _
            · calc b.1 r * M.v j (h β - pair_eq_code_of_equality) ≤ 1 * coordinate_value_sup M G j := mul_le_mul' hr1 (hB β j hj)
                _ = coordinate_value_sup M G j := one_mul _
    refine ⟨fun x hx => ?_, h_loc_9170 β.1 (Or.inl rfl), h_loc_9170 _ (Or.inr rfl)⟩
    have e1 : x.valuation_pow_degree_le_of_total_degree_le (G β) = -(height_ratio_le M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.finrank_le_sum_local_contributions (-(height_ratio_le M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.local_contribution_bound_zero _
      · rw [hx, ← e1]
        exact (valuation_bound_of_height.regular_div_iff h_loc_4432 x (hG.ne β)).mp ((h_loc_8599 β).1 x (Or.inr hx))
    have e2 : v + pair_eq_code_of_equality - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.finrank_le_sum_local_contributions (x.valuation_pow_degree_le_of_total_degree_le (G β)) (v + pair_eq_code_of_equality - h β) := by
      rw [e2, e1]
      exact h_diff_76 _ _ x _ _ _ (h_diff_76 _ _ x _ _ _ (hlo_168 x) (h_le_2234 _ hlo_200 x)) h3
    have h5 := x.place_bound_const_mul h_loc_4432 (x.constant_regular_at_place cl.field_algebra_condition r)
      ((valuation_bound_of_height.regular_div_iff h_loc_4432 x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : valuation_norm M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ist_101, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / coordinate_value_sup M G i)
    have h_le_6694 : valuation_norm M G v = M.v ist_101 v / coordinate_value_sup M G ist_101 := hi1
    obtain ⟨c1, hc1⟩ := (kronecker_mul_vec_apply_1.valuation_condition_9 ist_101).2 v
    obtain ⟨c2, nor_101⟩ := (kronecker_mul_vec_apply_1.valuation_condition_9 ist_101).2 (G ⟨ist_101, P0 ist_101⟩)
    have det_eq_weight_two_minor : coordinate_value_sup M G ist_101 = b.1 c2 := by
      rw [← nor_101]
      exact (h_le_4151 ⟨ist_101, P0 ist_101⟩ ist_101 (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [h_le_6694, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← det_eq_weight_two_minor]
      exact hs0 ist_101
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have commute_adjoin_of_commute_pow : b.1 c * valuation_norm M G v = 1 := by
      rw [h_le_6694, hc1, det_eq_weight_two_minor, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at commute_adjoin_of_commute_pow
      exact zero_ne_one commute_adjoin_of_commute_pow
    have h_lt_197 : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [commute_adjoin_of_commute_pow] at this
      exact lt_irrefl _ this
    set u : S.monodromy_comparison_condition → F := fun β => c • ((v + pair_eq_code_of_equality - h β) / G β) with hu
    set e : S.monodromy_comparison_condition → F := fun β => c • ((h β - pair_eq_code_of_equality) / G β) with he
    have h_loc_5603 : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have h_mem_540 : ∀ β, u β ∈ M.Pol_101 β := fun β => hA c h_lt_197.le commute_adjoin_of_commute_pow.le β
    have exi_115 : ∀ (β : S.monodromy_comparison_condition) j, (j = β.1 ∨ j = (S.adj_100 β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_le_4151 β j hj]
        exact h_lt_710 j
      simp only [he]
      rw [kronecker_mul_vec_apply_1.smul, map_div₀]
      calc b.1 c * (M.v j (h β - pair_eq_code_of_equality) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [h_le_4151 β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact h_lt_197
    have huv : ∀ (β : S.monodromy_comparison_condition) j, (j = β.1 ∨ j = (S.adj_100 β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (h_mem_540 β).2.1
      · exact (h_mem_540 β).2.2
    have h_loc_10644 : ∀ (β : S.monodromy_comparison_condition) j, (j = β.1 ∨ j = (S.adj_100 β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [h_loc_5603]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (exi_115 β j hj).le), ?_⟩
      rw [hM.residue_reduction_add _ _ _ (huv β j hj) (exi_115 β j hj).le,
        (hM.ad_mul_vec_eq_zero_map _ _ (exi_115 β j hj).le).mpr (exi_115 β j hj), add_zero]
    have h_loc_19016 : ∀ β : S.monodromy_comparison_condition, (fun _ : S.ι => c • v) β.1 / G β ∈ comparison_valuation_ring M β := by
      intro β
      show c • v / G β ∈ comparison_valuation_ring M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := h_loc_10644 β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (h_mem_540 β)).1).2
    have ind_103 : ∀ β ∈ S.filtration_data_of_injective_cast, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.adj_100 β) ((fun _ : S.ι => c • v) (S.adj_100 β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.adj_100 β).2.val (M.red (S.adj_100 β).1 (c • v / G β))
      rw [(h_loc_10644 β β.1 (Or.inl rfl)).2, (h_loc_10644 β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (h_mem_540 β)).2.1.symm
    obtain ⟨φ', hφ', h_loc_2569⟩ := hon (fun _ => c • v) h_loc_19016 ind_103
    have h_loc_8339 : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have h_loc_12698 : valuation_norm M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / coordinate_value_sup M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (h_lt_710 i), Valuation.map_sub_swap]
      exact h_loc_2569 i
    have par_101 := stable_subspace_of_commuting_span (v - g - c⁻¹ • φ') (E.sub_mem hlo_200 (E.smul_mem _ h_loc_8339))
    have spe_100 : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [spe_100, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right commute_adjoin_of_commute_pow] at par_101
    exact lt_irrefl _ (par_101.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) h_loc_12698))
  refine ⟨v + pair_eq_code_of_equality, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
