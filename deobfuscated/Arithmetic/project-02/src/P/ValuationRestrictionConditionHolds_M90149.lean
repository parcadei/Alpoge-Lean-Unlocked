import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_restriction_condition_holds_7

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem exists_valuation_subring_of_inverse_dichotomy (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (log_height_add_le_of_finrank_le : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => log_height_add_le_of_finrank_le _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem inverse_reduction_compatibility (hC : Bou_101) {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : ResidueValuationFamily F S}
    (hV : CompatibleValuationReductions b M) {β : S.monodromy_comparison_condition} {a : F} (ha0 : a ≠ 0) (wed_100 : M.v β.1 a ≤ 1)
    (hr : β.2.finrank_le_sum_local_contributions 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.finrank_le_sum_local_contributions 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm wed_100 ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero wed_100).mp e1
  rw [hV.red_inv_of_valuation_one e1] at hr'
  have h1 := (β.2.filtration_iff_le_valuation hr0).mp hr
  have h2 := (β.2.filtration_iff_le_valuation (inv_ne_zero hr0)).mp hr'
  rw [β.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hr0] at h2
  unfold ResidueValuationFamily.ev
  exact (β.2.value_ne_zero_iff_order_eq_zero hC hr0 hr).mpr (by omega)

theorem mem_composite_valuation_ring_iff (hC : Bou_101) {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (hV : CompatibleValuationReductions b M.toResidueValuationFamily) (β : S.monodromy_comparison_condition) :
    ∀ f, f ∈ comparison_valuation_ring M β ↔ M.v β.1 f ≤ 1 ∧ β.2.finrank_le_sum_local_contributions 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.finrank_le_sum_local_contributions 0 (M.red i f) := by
    refine exists_valuation_subring_of_inverse_dichotomy {f | M.v i f ≤ 1 ∧ P.finrank_le_sum_local_contributions 0 (M.red i f)}
      ⟨by simp, by rw [hV.red_zero]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.pow_succ_le_sup]; simpa using P.constant_regular_at_place hC.field_algebra_condition (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_loc_21736, h2'⟩
      exact ⟨hV.valuation_add_le_one_1 h1 h_loc_21736, by
        rw [hV.residue_reduction_add i a a' h1 h_loc_21736]; exact hC.to_add_valuation_1 L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨h_loc_21736, h2'⟩
      exact ⟨hV.valuation_mul_le_one_1 h1 h_loc_21736, by
        rw [hV.reduce_prime_pow_mul i a a' h1 h_loc_21736]; simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.reduction_neg h1]; exact P.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 h2⟩
    · intro f
      by_cases eq_zero_of_rat_mul_integral : f = 0
      · left
        rw [eq_zero_of_rat_mul_integral]
        exact ⟨by simp, by rw [hV.red_zero]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.ad_mul_vec_eq_zero_map i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.valuation_pow_degree_le_of_total_degree_le (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.red_inv_of_valuation_one heq, P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.ad_mul_vec_eq_zero_map i _ hl.le).mpr hl)⟩
  unfold comparison_valuation_ring
  exact Classical.epsilon_spec hex

variable [IsCurveFunctionField Ω F]

theorem cubic_relation_and_two_adic_order (hC : Bou_101) (x : Place_1 Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ induced_valuation_subring x b ↔ x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hA := hC.to_add_valuation_1
  have hK := hC.field_algebra_condition
  have hS := hC.field_extension_condition_31
  have h0 : x.val (0 : F) = 0 := (x.place_val_eq_zero_iff hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1 := by
    refine exists_valuation_subring_of_inverse_dichotomy {f | x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.constant_regular_at_place hK (1 : Ω), by simp [x.val_100 hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_loc_21736, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 h_loc_21736, ?_⟩
      rw [x.has_value_at_add hM hA hK hS h1 h_loc_21736]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨h_loc_21736, h2'⟩
      refine ⟨by simpa using x.place_bound_const_mul hM h1 h_loc_21736, ?_⟩
      rw [x.residue_congr_mul hM hA hK hS h1 h_loc_21736, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.local_bound_neg hM h1, by rwa [x.val_flip_signs hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases eq_zero_of_rat_mul_integral : f = 0
      · left
        rw [eq_zero_of_rat_mul_integral]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.valuation_pow_degree_le_of_total_degree_le g → x.finrank_le_sum_local_contributions 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.place_val_eq_zero_iff hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.valuation_pow_degree_le_of_total_degree_le f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.valuation_exponent_inv_3 hM eq_zero_of_rat_mul_integral]
        omega
      · have height_cons_one_le_sum : x.val f ≠ 0 := (x.value_ne_zero_iff_order_eq_zero hC eq_zero_of_rat_mul_integral (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.inverse_local_contribution hC eq_zero_of_rat_mul_integral hz, ?_⟩
          rw [x.map_inv_of_mem hC eq_zero_of_rat_mul_integral hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold induced_valuation_subring
  exact Classical.epsilon_spec hex

theorem local_section_residue_relation (hC : Bou_101) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (h : IntegralProjectiveFamily X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.monodromy_comparison_condition} {a : F} (ha : a ∈ M.Pol_101 β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.Pol_101 β := by
  have hV := h.toCompatibleValuationReductions
  have hv1 : ∀ γ : S.monodromy_comparison_condition, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ lie_bracket_eq_zero_of_ne
    refine (hV.valuation_eq_one_iff_red_ne_zero hγ).mpr fun h0 => lie_bracket_eq_zero_of_ne ?_
    unfold ResidueValuationFamily.ev
    rw [h0]
    exact (γ.2.place_val_eq_zero_iff hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have h_loc_15568 : M.ev (S.adj_100 β) a ≠ 0 := by
    have := h.reduction_val_transport hb ha
    unfold ResidueValuationFamily.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.adj_100 β) ha.2.2 h_loc_15568
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have com_102 := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact com_102)
    have h_loc_7303 : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.inverse_local_contribution hC ha0 ((x.value_ne_zero_iff_order_eq_zero hC ha0 hx0).mp h_loc_7303)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end valuation_restriction_condition_holds_7

theorem valuation_restriction_condition_holds_7 : valuation_restriction_condition_17 := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : Bou_101 := k.has_100
  have h := k.relation_height_data hB X hM
  have hV := h.toCompatibleValuationReductions
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨valuation_restriction_condition_holds_7.cubic_relation_and_two_adic_order hC x b.1, ?_, fun c _ => x.coefficient_map_eq c, ?_⟩,
    fun β => ⟨valuation_restriction_condition_holds_7.mem_composite_valuation_ring_iff hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [valuation_restriction_condition_holds_7.cubic_relation_and_two_adic_order hC x b.1]
    exact ⟨x.constant_regular_at_place hC.field_algebra_condition c,
      by rwa [x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(valuation_restriction_condition_holds_7.cubic_relation_and_two_adic_order hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.field_algebra_condition_4 Ω F x a).mpr hx0⟩
    have com_102 := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.valuation_algebra_map_le_one _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le com_102.le hcst
  · intro c hc
    rw [valuation_restriction_condition_holds_7.mem_composite_valuation_ring_iff hC hV β]
    have hO := M.algebra_map_mem_of_valuation_le_one hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro szp_100
      refine ⟨fun x hx => (hC.field_algebra_condition_4 Ω F x a).mp (szp_100 x.R (fun c _ => x.coefficient_map_eq c)
        fun a' ha' => (hC.field_algebra_condition_4 Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := szp_100 (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := szp_100 (M.v (S.adj_100 β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have h_loc_19016 : ∀ a' ∈ M.Pol_101 β, a' ∈ comparison_valuation_ring M β := fun a' ha' =>
      (valuation_restriction_condition_holds_7.mem_composite_valuation_ring_iff hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨h_loc_19016 a ha, ?_, ?_, ?_⟩
    · unfold ResidueValuationFamily.ev
      exact (h.reduction_val_transport hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, norm_inv_two_mul_i_le_one⟩ := (valuation_restriction_condition_holds_7.mem_composite_valuation_ring_iff hC hV β _).mp hinv
        exact (valuation_restriction_condition_holds_7.local_section_residue_relation hC h hb ha
          (valuation_restriction_condition_holds_7.inverse_reduction_compatibility hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 norm_inv_two_mul_i_le_one)).2
    · constructor
      · exact valuation_restriction_condition_holds_7.local_section_residue_relation hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact valuation_restriction_condition_holds_7.inverse_reduction_compatibility hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
