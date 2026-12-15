module
public import P.AdjoinCoordinateRatiosEqTop_M22119
public import P.ValuationEqOneOfUnit_M15460

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem ratio_cover_coordinate_condition {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (h_loc_84 : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    analytic_frame_condition P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := exists_valuation_chart 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.exists_chart_for_parameter_fiber p
  let h_loc_19214 : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.der_117 (u ∘ I) ≠ 0 ∧ (h_loc_19214 → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, h_loc_22759, h_loc_24510⟩ := jacobian_of_shifted_ratios P O b hb
  choose j₁ hj₁ using fun i => (h_loc_84 i b).1
  choose j₂ hj₂ using fun i => (h_loc_84 i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have h_monic_37 : Q I₀ := by
    refine ⟨hI₀ ▸ h_loc_22759, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact h_loc_24510 l
  obtain ⟨I, hIQ, h_loc_16466⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.der_117 (u ∘ I))) ⟨I₀, by simp [h_monic_37]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ h_loc_16466
  set J := P.der_117 (u ∘ I)
  have h_loc_16021 : J ≠ 0 := hIQ.1
  have hs0 : AffineRatioCover.generic_point_compatibility P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, h_loc_16021, fun i => ?_, hIQ.2⟩
  have h_loc_12721 : ∀ a l, P.der_117 (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.der_117 (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact generic_point_chart_compatibility 𝒞 O p hb hps j hj a l l'
    have hle := h_loc_16466 I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (AffineRatioCover.generic_point_compatibility P b (𝒞.s p))⁻¹ *
        ∑ a, AffineRatioCover.generic_point_compatibility P b (𝒞.c p i a) * ∏ l, P.der_117 (𝒞.u p a l) := by
    rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hlo_102 : f i / (P.x b ^ k * J ^ m) = (AffineRatioCover.generic_point_compatibility P b (𝒞.s p))⁻¹ *
      ∑ a, AffineRatioCover.generic_point_compatibility P b (𝒞.c p i a) * ∏ l, (P.der_117 (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [hlo_102]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (affine_ratio_eval_mem P O b hb _) (prod_mem fun l _ => h_loc_12721 a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
