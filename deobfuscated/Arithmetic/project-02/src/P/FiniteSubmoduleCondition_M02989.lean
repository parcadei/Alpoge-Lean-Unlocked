import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem finite_submodule_condition_11 : ground_submodule_finiteness_condition := by
  intro G h_loc_21030 h_le_1259 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ a hreg h1
  have cl := G.has_100
  have hV := hM.toCompatibleValuationReductions
  have ha : a ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨-, co, v1, -⟩ := h_loc_21030 L Ω F t hB X b S M hM β
  have exists_common_denominator := (h_le_1259 L Ω F t hB X b S M hM β).1
  obtain ⟨e, k, n, u, -, -, hn, hu, rfl, h_loc_11950⟩ := hF L Ω F t hB X b S M hM β a ha
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have pos : ∀ ξ ∈ n.support, 0 ≤ n ξ := fun ξ h => by
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := co ξ (hn ξ h)
    exact h_loc_11950 x hx ▸ (x.filtration_iff_le_valuation ha).1 (hreg x hx)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := hu.2 β (Set.mem_insert _ _)
  have p1 : ∀ ξ ∈ n.support, M.v β.1 ((M.par β - algebraMap Ω F ξ) ^ n ξ) = 1 := fun ξ h => by
    rw [map_zpow₀, (exists_common_denominator ξ (hn ξ h)).1, one_zpow]
  have p2 : M.v β.1 (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 := by
    rw [Finsupp.prod, map_prod, Finset.prod_eq_one p1]
  have projection_eq_of_bracket_eq_zero : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, v1, one_zpow]
  have he : b.1 e = 1 := by rwa [hV.valuation_smul, map_mul, map_mul, p2, projection_eq_of_bracket_eq_zero, u1, mul_one, mul_one, mul_one] at h1
  have zp : ∀ {K : Type} [CommGroupWithZero K] (y : K), y ≠ 0 →
      ∏ ξ ∈ n.support, y ^ n ξ = y ^ ∑ ξ ∈ n.support, n ξ := by
    intro K _ y hy
    induction n.support using Finset.cons_induction with
    | empty => simp
    | cons ξ T h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hy]
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero v1.le).1 v1
  have ord : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) =
      k + ∑ ξ ∈ n.support, n ξ := by
    have transpose_mul_form_eq_form_mul := hV.valuation_mul_le_one_1 projection_eq_of_bracket_eq_zero.le p2.le
    obtain ⟨l, hl, -, h⟩ := hV.exists_residue_smul_reduction (G.valuation_group_data.mean L Ω t hB) he (hV.valuation_mul_le_one_1 transpose_mul_form_eq_form_mul u1.le)
    rw [h, β.2.valuation_mul_constant cl.intermediate_field_polynomial_condition_holds_6 cl.field_algebra_condition hl, hV.reduce_prime_pow_mul _ _ _ transpose_mul_form_eq_form_mul u1.le, hV.reduce_prime_pow_mul _ _ _ projection_eq_of_bracket_eq_zero.le p2.le,
      hV.residue_zpow_1 v1, Finsupp.prod, (hV.reduction_prod_of_valuation_le_one _ _ fun ξ h => (p1 ξ h).le).1,
      Finset.prod_congr rfl fun ξ h => (hV.residue_zpow_1 (exists_common_denominator ξ (hn ξ h)).1 _).trans (by rw [(exists_common_denominator ξ (hn ξ h)).2.1]),
      zp _ hr0, ← zpow_add₀ hr0, cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (zpow_ne_zero _ hr0) (β.2.ne_zero_of_congruent_one cl mem_subfield_of_algebraic_sequence),
      β.2.order_eq_zero_of_congr_one cl mem_subfield_of_algebraic_sequence, β.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 hr0, (hM.par β).2.1, mul_one, add_zero]
  have main : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b.1 c) → (∀ f ∈ M.Pol_101 β, w f ≤ 1) →
      (∀ ξ ∈ n.support, w (M.par β) ≤ w (M.par β - algebraMap Ω F ξ)) →
      eta_100 (w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) ≤
        (k + ∑ ξ ∈ n.support, n ξ : ℤ) * eta_100 (w (M.par β)) := by
    intro w hw hO hle
    have h0 : w (M.par β) ≠ 0 := by simpa using hx0
    have : w (M.par β) ^ (k + ∑ ξ ∈ n.support, n ξ) ≤
        w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u)) := by
      rw [Algebra.smul_def, map_mul, hw, he, one_mul, map_mul, hu.valuation_eq_one_of_atlas_bounds cl w hO, mul_one, map_mul, map_zpow₀,
        zpow_add₀ h0, ← zp _ h0, Finsupp.prod, map_prod]
      refine mul_le_mul_right (Finset.prod_le_prod' fun ξ h => ?_) _
      rw [map_zpow₀]
      exact zpow_le_zpow_left₀ (pos ξ h) zero_le (hle ξ h)
    have h2 := Real.log_le_log (by exact_mod_cast pos_iff_ne_zero.2 (zpow_ne_zero _ h0)) (NNReal.coe_le_coe.2 this)
    rw [NNReal.coe_zpow, Real.log_zpow] at h2
    unfold eta_100
    linarith
  rw [ord]
  refine ⟨main _ (hV.ext _) (fun f hf => hf.2.2) fun ξ h => ?_, fun c m hc hm => ?_⟩
  · rw [(exists_common_denominator ξ (hn ξ h)).2.2 hβ]
    exact ((hn ξ h).2 hβ).le
  · have hc0 : c ≠ 0 := fun h => by simpa [h] using hc.2 hβ
    have par : m (M.par β) = b.1 c := by simpa using hm.1.valuation_sub_eq_max hc0 0
    rw [← par]
    exact main m hm.1.weight_algebra_map_1 hm.2 fun ξ _ => by rw [par, hm.1.valuation_sub_eq_max hc0]; exact le_max_left _ _

end w_arith.IntermediateFieldIndependence_2.Local_1
