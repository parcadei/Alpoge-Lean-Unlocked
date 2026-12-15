import P.PullbackPlaceIff_M33241

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : FiniteFieldFamily L} {V : ResidueValuationFamily F S} {β : S.monodromy_comparison_condition}

theorem exists_normalizing_scalar {d e t : Ω} (hd : d ≠ 0) (ht : b t ≤ b e) :
    ∃ s : Ω, s ≠ 0 ∧ max (b (s * d)) (b (s * e)) = 1 ∧ b (s * t) ≤ 1 := by
  have noe_100 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hd
  by_cases h : b d ≤ b e
  · have hbe : b e ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 noe_100) h)
    have he : e ≠ 0 := (Valuation.ne_zero_iff b).1 hbe
    refine ⟨e⁻¹, inv_ne_zero he, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbe]
      exact max_eq_right (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact h)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact ht
  · rw [not_le] at h
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ noe_100]
      exact max_eq_left (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 noe_100), mul_one]; exact h.le)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 noe_100), mul_one]; exact ht.trans h.le

theorem valuation_affine_eq_max {w : Valuation F ℝ≥0} {z : F} (hz : ∀ c, w (algebraMap Ω F c) = b c ∧
    w (z - algebraMap Ω F c) = max 1 (b c)) {u e : Ω} (hu : u ≠ 0) :
    w (algebraMap Ω F u * z + algebraMap Ω F e) = max (b u) (b e) := by
  have hbu : b u ≠ 0 := (Valuation.ne_zero_iff b).2 hu
  have h1 : algebraMap Ω F u * z + algebraMap Ω F e = algebraMap Ω F u * (z - algebraMap Ω F (-(e / u))) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [h1, map_mul, (hz u).1, (hz _).2, mul_max_of_nonneg _ _ zero_le, mul_one, Valuation.map_neg,
    map_div₀, mul_div_cancel₀ _ hbu]

theorem normalized_affine_valuation_reduction (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {z : F}
    (hz : ∀ c, V.v β.1 (algebraMap Ω F c) = b c ∧ V.v β.1 (z - algebraMap Ω F c) = max 1 (b c))
    (hX : ¬V.EquivariantDomainMap z β) {u e : Ω} (hu : u ≠ 0) (h_loc_5603 : max (b u) (b e) = 1) :
    V.v β.1 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ ≤ 1 ∧
      V.EquivariantDomainMap (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ β := by
  set w := algebraMap Ω F u * z + algebraMap Ω F e with hw
  have hw1 : V.v β.1 w = 1 := by rw [hw, valuation_affine_eq_max hz hu, h_loc_5603]
  have coordinate_height_bound_one : V.v β.1 z = 1 := by simpa using (hz 0).2
  by_cases hu1 : b u < 1
  · have he : b e = 1 := by
      rcases max_choice (b u) (b e) with h | h <;> rw [h] at h_loc_5603
      · exact absurd h_loc_5603 (ne_of_lt hu1)
      · exact h_loc_5603
    have ht : V.padic_matrix_polynomial_condition β (algebraMap Ω F u * z) :=
      padic_polynomial_condition_of_small hV (by rw [map_mul, hV.ext, coordinate_height_bound_one, mul_one]; exact hu1)
    have hreg : V.v β.1 w ≤ 1 ∧ V.EquivariantDomainMap w β :=
      equivariant_domain_closed_under_addition hC hV ⟨ht.1, equivariant_domain_map_of_padic_condition ht⟩ (integral_constant_compatibility hC hb hV he.le)
    refine (equivariant_domain_inv hC hV hreg fun hvw => ?_).2.2
    have h2 := padic_polynomial_condition_sub hC hV hvw ht
    rw [hw, add_sub_cancel_left, padic_condition_iff_valuation_lt_one hC hb hV] at h2
    exact absurd he (ne_of_lt h2)
  · have hu' : b u = 1 := le_antisymm (h_loc_5603 ▸ le_max_left _ _) (not_lt.1 hu1)
    have hnr : ¬V.EquivariantDomainMap w β := by
      intro hr
      apply hX
      have hz' : z = algebraMap Ω F u⁻¹ * (w + algebraMap Ω F (-e)) := by
        rw [hw, map_neg, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      have hbe : b (-e) ≤ 1 := by rw [Valuation.map_neg]; exact h_loc_5603 ▸ le_max_right _ _
      rw [hz']
      exact (domain_mul hC hV (integral_constant_compatibility hC hb hV (by rw [map_inv₀, hu', inv_one]))
        (equivariant_domain_closed_under_addition hC hV ⟨hw1.le, hr⟩ (integral_constant_compatibility hC hb hV hbe))).2
    have h := padic_condition_inv_of_not_equivariant hC hV hw1 hnr
    exact ⟨h.1, equivariant_domain_map_of_padic_condition h⟩

theorem valued_intermediate_field_principle : valuation_restriction_condition_33 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV x B p β hp π₀ hπ₀ hzx hX π hπ
  have hK' := hK L Ω F b S V hb hV
  obtain ⟨ha, ha', eva_108⟩ := Finset.mem_offDiag.1 hπ₀
  have hd : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm eva_108)
  have hz := hK'.integral_valuation_presentation β.1
  have h_loc_21766 : ¬V.EquivariantDomainMap (V.z β.1) β := by
    unfold ResidueValuationFamily.EquivariantDomainMap; rw [(hV.frame β.1).2]; exact hX
  have ht : b (π.2 - π.1) ≤ b (π₀.1 - p π) := by
    rw [Valuation.map_sub_swap b π₀.1]; exact hp.off π hπ π₀.1 ha
  obtain ⟨s, hs, hmax, hst⟩ := exists_normalizing_scalar (b := b) hd ht
  have module_condition_of_valuation_and_aut : s * (π₀.2 - π₀.1) ≠ 0 := mul_ne_zero hs hd
  have hx : x = algebraMap Ω F (π₀.2 - π₀.1) * V.z β.1 + algebraMap Ω F π₀.1 := by
    rw [hzx, scaled_ball_mean_le_integral, mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 hd), sub_add_cancel]
  have hpr : pair_transform x p π = algebraMap Ω F (s * (π.2 - π.1)) *
      (algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)))⁻¹ := by
    have hs' : algebraMap Ω F s ≠ 0 := (_root_.map_ne_zero _).2 hs
    have h1 : algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)) =
        algebraMap Ω F s * (x - algebraMap Ω F (p π)) := by
      rw [hx]; simp only [map_mul, map_sub]; ring
    rw [h1, pair_transform, map_mul, mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (algebraMap Ω F s),
      mul_comm _ (algebraMap Ω F s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  rw [ResidueValuationFamily.EquivariantDomainMap, hpr]
  exact (domain_mul hC hV (integral_constant_compatibility hC hb hV hst) (normalized_affine_valuation_reduction hC hb hV hz h_loc_21766 module_condition_of_valuation_and_aut hmax)).2

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
