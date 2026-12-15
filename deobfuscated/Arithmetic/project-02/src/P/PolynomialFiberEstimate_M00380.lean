import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    {b : Valuation Ω ℝ≥0} (hC : Bou_101) (exists_integral_regular_representation : GaussNormLaws L b) (f a : F) :
    ∃ p : Polynomial Ω, adjoin_image_eq_top_of_base_change b p = 1 ∧ (∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → x.finrank_le_sum_local_contributions 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c ∧ ¬x.finrank_le_sum_local_contributions 0 a := by
  have fin : {x : Place_1 Ω F | x.finrank_le_sum_local_contributions 0 f ∧ ¬x.finrank_le_sum_local_contributions 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, Place_1.finrank_le_sum_local_contributions]
    · exact (hC.algebraic_relation Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.valuation_pow_degree_le_of_total_degree_le a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := exists_integral_regular_representation.exists_strip_exp_power q
  have symmetric_shear_conjugation : adjoin_image_eq_top_of_base_change b q ≠ 0 := fun h => q0 ((exists_integral_regular_representation.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [exists_integral_regular_representation.mul, exists_integral_regular_representation.const, map_inv₀, ← hk, inv_mul_cancel₀ symmetric_shear_conjugation], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.finrank_le_sum_local_contributions 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.local_bound_sum hC.to_add_valuation_1 _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition _) (x.place_condition_pow hC hx n)
    by_cases h : x.finrank_le_sum_local_contributions 0 a
    · simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.valuation_pow_degree_le_of_total_degree_le a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.finrank_le_sum_local_contributions n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.constant_regular_at_place hC.field_algebra_condition 1
        | succ n ih => simpa [pow_succ] using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ih (x.vanishing_order_sub_value hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.place_order_antitone (by omega) (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (h1 _) (reg r)) (Or.inr le_rfl))
  · have com_109 : q.coeff k ≠ 0 := fun h => symmetric_shear_conjugation (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, com_109, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem polynomial_fiber_estimate : polynomial_integrability_property := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have valuation_int_eq_one_of_not_dvd_1 := hI L Ω F b S V hb hV f hf
  have g : ∀ i, IntegralValuationPresentation b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.pow_dvd_of_mem_sup_span i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.monodromy_comparison_condition | V.EquivariantDomainMap f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.algebraic_relation L (S.K i) _
      (sub_ne_zero.2 (((k.pow_dvd_of_mem_sup_span i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.filtration_iff_le_valuation (sub_ne_zero.2 (((k.pow_dvd_of_mem_sup_span i f).1 (g i)).2 _))).1 (P.vanishing_order_sub_value hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx) (hb.1 x hx),
        fun i => hV.valuation_mul_le_one_1 (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.constant_regular_at_place hC.field_algebra_condition 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.to_add_valuation_1 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.valuation_add_le_one_1 (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.constant_regular_at_place hC.field_algebra_condition c, fun i => by rwa [hV.ext]⟩, fun a ha => (valuation_int_eq_one_of_not_dvd_1 a ha).1,
    fun a ha => (valuation_int_eq_one_of_not_dvd_1 a ha).2.1, fun a ha => (valuation_int_eq_one_of_not_dvd_1 a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.eq_of_square_corner_bounds (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold ResidueValuationFamily.ev
    rw [hV.residue_reduction_add _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ((valuation_int_eq_one_of_not_dvd_1 a ha).1 β hβ) ((valuation_int_eq_one_of_not_dvd_1 a' ha').1 β hβ)
  · unfold ResidueValuationFamily.ev
    rw [hV.reduce_prime_pow_mul _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ((valuation_int_eq_one_of_not_dvd_1 a ha).1 β hβ) ((valuation_int_eq_one_of_not_dvd_1 a' ha').1 β hβ)
  · unfold ResidueValuationFamily.ev
    rw [k.const _ c l h, β.2.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
  · have n := ((k.pow_dvd_of_mem_sup_span i f).1 (g i)).2
    obtain ⟨P, hP⟩ := exists_of_prescribed_valuation (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.finrank_le_sum_local_contributions 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.valuation_pow_degree_le_of_total_degree_le (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.finrank_le_sum_local_contributions 0 (V.red i f) := by
      simpa using hC.to_add_valuation_1 _ _ P 0 _ _ (P.place_order_antitone (by norm_num) h1) (P.constant_regular_at_place hC.field_algebra_condition l)
    have h3 := (P.place_val_eq_zero_iff hC (P.place_order_antitone (by norm_num) h1)).2 h1
    rw [P.val_sub_1 hC h2 (P.constant_regular_at_place hC.field_algebra_condition l), P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
