import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace InducedValuation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem divisor_degree_eq_sum_pole_orders (D : CartierDivisor k F) (T : Finset (Place_1 k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.divisor_degree_1 = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold CartierDivisor.divisor_degree_1 Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [IsCurveFunctionField k F] in
private theorem ne_zero_of_not_constant {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem exists_other_place_positive_order (hX : valuation_restriction_condition_8) (hM : intermediate_field_polynomial_condition_52) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : Place_1 k F) :
    ∃ P' : Place_1 k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.valuation_pow_degree_le_of_total_degree_le s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.valuation_exponent_inv_3 hM (ne_zero_of_not_constant ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem exists_function_with_unique_pole_1 (hS : strong_approximation_away_from_place) (hN : constant_of_place_condition) (hX : valuation_restriction_condition_8)
    (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.valuation_pow_degree_le_of_total_degree_le x < 0 ∧
      ∀ P' : Place_1 k F, P' ≠ P → P'.finrank_le_sum_local_contributions 0 x := by
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', aev_102, hs⟩ := exists_other_place_positive_order hX hM htc P
  have hs0 := ne_zero_of_not_constant aev_102
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.valuation_pow_degree_le_of_total_degree_le s + 1)
    (by simpa using hP'.symm)
  have pairing_sub_left : P'.finrank_le_sum_local_contributions (P'.valuation_pow_degree_le_of_total_degree_le s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.finrank_le_sum_local_contributions (P'.valuation_pow_degree_le_of_total_degree_le s) f := by
    have := hA k F P' (P'.valuation_pow_degree_le_of_total_degree_le s) (f - s) s (P'.place_order_antitone (by omega) pairing_sub_left) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.constant_eq_zero_of_vanishing hC (hc ▸ P'.place_order_antitone (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at pairing_sub_left
    have := P'.local_bound_neg hM pairing_sub_left
    rw [neg_neg, P'.filtration_iff_le_valuation hs0] at this
    omega
  have hreg : ∀ Q : Place_1 k F, Q ≠ P → Q.finrank_le_sum_local_contributions 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.place_order_antitone (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [IsCurveFunctionField k F] in
private theorem finrank_adjoin_map_eq_mul {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end InducedValuation

open InducedValuation in
theorem single_pole_valuation_property : function_field_place_condition_1 := by
  intro hR hD hS int_109 hN hX hM hA hC h_loc_3178 k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := exists_function_with_unique_pole_1 hS hN hX hM hA hC P
  have hx0 := ne_zero_of_not_constant hxc
  set x' := algebraMap F E x with hx'
  have h_loc_12108 : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have h_le_2045 := ne_zero_of_not_constant h_loc_12108
  have hlo_102 : ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P ↔ Q.valuation_pow_degree_le_of_total_degree_le x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [h_loc_3178 k F P x, P.filtration_iff_le_valuation hx0]
        omega
      have h_loc_5162 : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [h_loc_3178 k E Q x', Q.filtration_iff_le_valuation h_le_2045] at h_loc_5162
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra eva_108
      have h1 := ((Q.rank_preserving_evaluation_bound F).filtration_iff_le_valuation hx0).mp (hxr _ eva_108)
      have h2 : (0 : ℤ) ≤ (Q.exists_integral_tuple_nonvanishing F : ℤ) * (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le x := by positivity
      omega
  have hfin : {Q : Place_1 k E | Q.valuation_pow_degree_le_of_total_degree_le x' < 0}.Finite :=
    (int_109 k E x' h_le_2045).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [hlo_102], ?_⟩
  obtain ⟨-, h_loc_23264⟩ := hD k F x hxc
  obtain ⟨-, h_loc_13957⟩ := hD k E x' h_loc_12108
  have h_loc_17082 : (hol_100 k x).divisor_degree_1 = -P.valuation_pow_degree_le_of_total_degree_le x := by
    rw [divisor_degree_eq_sum_pole_orders _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, holomorphic_order_eq_valuation_exponent int_109 hx0]
      omega
    · rw [holomorphic_order_eq_valuation_exponent int_109 hx0] at hQ
      by_contra eva_108
      have := (Q.filtration_iff_le_valuation hx0).mp (hxr Q (by simpa using eva_108))
      omega
  have h_loc_19534 : (hol_100 k x').divisor_degree_1 = (∑ Q ∈ hfin.toFinset, (Q.exists_integral_tuple_nonvanishing F : ℤ)) * -P.valuation_pow_degree_le_of_total_degree_le x := by
    rw [divisor_degree_eq_sum_pole_orders _ hfin.toFinset fun Q hQ => by
      rw [holomorphic_order_eq_valuation_exponent int_109 h_le_2045] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.valuation_pow_degree_le_of_total_degree_le x' < 0 := by simpa using hQ
    have hb : Q.rank_preserving_evaluation_bound F = P := (hlo_102 Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [holomorphic_order_eq_valuation_exponent int_109 h_le_2045, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.valuation_pow_degree_le_of_total_degree_le x := by omega
  have h := h_loc_19534
  have hfr := finrank_adjoin_map_eq_mul (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [h_loc_13957, hfr, Nat.cast_mul, ← h_loc_23264, h_loc_17082] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.exists_integral_tuple_nonvanishing F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end w_arith.IntermediateFieldIndependence_2
