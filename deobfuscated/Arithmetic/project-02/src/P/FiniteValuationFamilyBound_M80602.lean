import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem finite_valuation_family_bound : isolated_place_condition := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have hV := hM.toCompatibleValuationReductions
  have hW := hc.verts
  have eq_of_power_products_eq := (K.local_finite_submodule_condition L Ω F t hB X b).2
  have g1 := fun i => (eq_of_power_products_eq S M.toResidueValuationFamily hV i).2.1
  have g2 := (eq_of_power_products_eq _ _ hW ()).2.1
  obtain ⟨coeff_single_one_mul_2, nat_cast_le_self_indexed_pow, h_loc_12340, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨exists_uniform_arithmetic_bound_1, exists_uniform_valuation_constant_1, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.inv_product_pos_and_le_inv_mul_pow.2 hβ
  have h_le_6229 : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at h_loc_12340
  obtain ⟨h_loc_13692, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, h_le_5496, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.adj_100 β)).2.2.1
  have hy0 : M.par (S.adj_100 β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : IntegralValuationPresentation b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : Place_1 L (C.induced_field_family.K ()) := C.pt l
  let φ : F → ℤ := fun a => eq_zero_of_infinite_zeros_fwd_diff (fun x => M.Over x β ∧ C.τ x = l) a - (C.normal_level_of_local_section.o Ω () P a +
    (if l = none then M.toResidueValuationFamily.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.toResidueValuationFamily.o Ω (S.adj_100 β).1 (S.adj_100 β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.normal_level_of_local_section.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.valuation_algebra_map_le_one r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have spe_100 : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.red_sub (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.valuation_eq_one_of_presentation.le ((hz.weight_algebra_map_1 _).le.trans hb)
      have h2 := hW.reduction_eq_of_close (i := ()) (b.valuation_algebra_map_le_one r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have finite_prime_condition_of_max_valuation_diff := hW.order_eq_of_normalized hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions : C.normal_level_of_local_section.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).valuation_pow_degree_le_of_total_degree_le (C.X.x - algebraMap L C.K r) :=
      finite_prime_condition_of_max_valuation_diff.trans (congrArg _ spe_100)
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := vanishing_of_generator_relations φ ?_ he0 hx0 hu.local_factor_congruence k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.order_eq_of_normalized hC hR _ he₁, ← hV.order_eq_of_normalized hC hR _ he₂]
    have := hW.order_eq_of_normalized hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, valuation_mul_additive hC _ ha ha', hV.order_mul_eq_add_2 hC hR (g1 _) _ ha ha', hW.order_mul_eq_add_2 hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.order_algebra_map_eq_zero_2 hC hR _ he0, hW.order_algebra_map_eq_zero_2 hC hR P he0,
      order_sum_eq_zero fun x _ => hC.field_algebra_condition _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.order_mul_eq_add_2 hC hR (g1 _) (S.adj_100 β).2 hx0 hy0
    rw [hxy, hV.order_algebra_map_eq_zero_2 hC hR _ h_le_5496, hV.local_order_eq_reduction_order hC hR _ hy1, (hM.par (S.adj_100 β)).2.1] at h2
    have map_zeta_ratio_inv_action := order_sum_eq_zero (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => exists_uniform_valuation_constant_1 hβ x hx.1
    simp only [φ, h1, hV.local_order_eq_reduction_order hC hR _ h_loc_12340, hx1, map_zeta_ratio_inv_action]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have mem_subfield_of_algebraic_sequence := hu.2 (S.adj_100 β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.inv_product_pos_and_le_inv_mul_pow hc.mid).1 u hu.local_section_valuation_estimate
    rw [β.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.order_eq_of_small_difference hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [CutOutInWeight_1.normal_level_of_local_section] using h1)
    rw [hW.order_algebra_map_eq_zero_2 hC hR P one_ne_zero] at h2
    have map_zeta_ratio_inv_action := order_sum_eq_zero (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.local_order_eq_reduction_order hC hR _ u1.1, hV.local_order_eq_reduction_order hC hR _ mem_subfield_of_algebraic_sequence.1, β.2.order_eq_zero_of_congr_one hC u1.2,
      (S.adj_100 β).2.order_eq_zero_of_congr_one hC mem_subfield_of_algebraic_sequence.2, map_zeta_ratio_inv_action]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := exists_uniform_arithmetic_bound_1 ξ hmid
    have eva_108 : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have h_ne_zero_246 : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨eva_108, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, h_loc_99⟩ := nat_cast_le_self_indexed_pow ξ hmid
    have map_zeta_ratio_inv_action : eq_zero_of_infinite_zeros_fwd_diff (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [restricted_sum_eq_sum_ite _ _ {y}, Finset.sum_singleton]
      · have := (coeff_single_one_mul_2 y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (h_loc_99 x ⟨hx.1, ?_⟩)
        have r1 := h_loc_13692.1 x hx.1
        have r2 := x.constant_regular_at_place hC.field_algebra_condition ξ
        have add_le_mul_add_div := (x.value_ne_zero_iff_order_eq_zero hC eva_108 (x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 r1 r2)).not.mpr h0
        rw [not_not, x.val_sub_1 hC r1 r2, x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at add_le_mul_add_div
        exact sub_eq_zero.mp add_le_mul_add_div
    have eval_zero_combination_eq_sq : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have ist_100 := hV.order_eq_of_small_difference hC hR (g1 _) (S.adj_100 β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [eval_zero_combination_eq_sq, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.order_algebra_map_eq_zero_2 hC hR _ (neg_ne_zero.mpr h_ne_zero_246)] at ist_100
    simp only [φ, map_zeta_ratio_inv_action, ist_100, hV.local_order_eq_reduction_order hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have h_le_8669 := hc.mid.1.valuation_sub_eq_max hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_le_8669
      have matrix_criterion_of_valuation_reduction := hW.order_eq_of_small_difference hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [eval_zero_combination_eq_sq, hW.ext, Valuation.map_neg]; exact h_le_8669.le.trans_lt hlt)
      rw [hW.order_algebra_map_eq_zero_2 hC hR _ (neg_ne_zero.mpr h_ne_zero_246)] at matrix_criterion_of_valuation_reduction
      rw [matrix_criterion_of_valuation_reduction]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
