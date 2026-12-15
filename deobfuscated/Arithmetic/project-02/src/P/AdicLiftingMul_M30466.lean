import P.ValuationEqExpNegOrder_M93538

noncomputable section
namespace w_arith.EffectiveForm_1.IdealGenerators_1
open IntermediateFieldIndependence_2
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem filtration_bound_algebra_map_eq_zero (c : k) : frobenius_filtration_independence_bound k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, frobenius_filtration_bound_zero]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := pole_bound_eq_sum L hf ∅ (fun P hP => absurd (L.field_algebra_condition k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem filtration_bound_add_le (f g : K) : frobenius_filtration_independence_bound k (f + g) ≤ frobenius_filtration_independence_bound k f + frobenius_filtration_independence_bound k g := by
  by_cases hf : f = 0
  · simp [hf, frobenius_filtration_bound_zero]
  by_cases hg : g = 0
  · simp [hg, frobenius_filtration_bound_zero]
  by_cases hfg : f + g = 0
  · rw [hfg, frobenius_filtration_bound_zero]; exact Nat.zero_le _
  let s := (IntermediateFieldIndependence_2.hol_100 k f).support ∪ (IntermediateFieldIndependence_2.hol_100 k g).support ∪
    (IntermediateFieldIndependence_2.hol_100 k (f + g)).support
  have hs1 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_support_of_order_ne_zero L hf h))
  have det_eq_weight_two_minor : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_of_order_ne_zero L hg h))
  have h_le_7763 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_of_order_ne_zero L hfg h)
  zify
  rw [pole_bound_eq_sum L hfg s h_le_7763, pole_bound_eq_sum L hf s hs1, pole_bound_eq_sum L hg s det_eq_weight_two_minor, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.to_add_valuation_1 k K P (min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem adic_lifting_mul (f g : K) : frobenius_filtration_independence_bound k (f * g) ≤ frobenius_filtration_independence_bound k f + frobenius_filtration_independence_bound k g := by
  by_cases hf : f = 0
  · simp [hf, frobenius_filtration_bound_zero]
  by_cases hg : g = 0
  · simp [hg, frobenius_filtration_bound_zero]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (IntermediateFieldIndependence_2.hol_100 k f).support ∪ (IntermediateFieldIndependence_2.hol_100 k g).support ∪
    (IntermediateFieldIndependence_2.hol_100 k (f * g)).support
  have hs1 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_support_of_order_ne_zero L hf h))
  have det_eq_weight_two_minor : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_of_order_ne_zero L hg h))
  have h_le_7763 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_of_order_ne_zero L hfg h)
  zify
  rw [pole_bound_eq_sum L hfg s h_le_7763, pole_bound_eq_sum L hf s hs1, pole_bound_eq_sum L hg s det_eq_weight_two_minor, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.intermediate_field_polynomial_condition_holds_6 k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem filtration_bound_inv (f : K) : frobenius_filtration_independence_bound k f⁻¹ = frobenius_filtration_independence_bound k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (IntermediateFieldIndependence_2.hol_100 k f).support
  have hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h => mem_support_of_order_ne_zero L hf h
  have hs' : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [valuation_exponent_inv_3 L hf] at h; omega)
  zify
  rw [pole_bound_eq_sum L (inv_ne_zero hf) s hs', pole_bound_eq_sum L hf s hs, ← pole_sum_eq_sum_neg_orders L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [valuation_exponent_inv_3 L hf, neg_neg]

theorem filtration_bound_positive_and_finrank (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    frobenius_filtration_independence_bound k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < frobenius_filtration_independence_bound k f := by
  obtain ⟨hfin, h⟩ := L.divisor_degree_1 k K f hc
  have he : frobenius_filtration_independence_bound k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold frobenius_filtration_independence_bound; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem exceptional_places_ncard_le_filtration_bound (f : K) (hf : f ≠ 0) : {P : Place_1 k K | P.finrank_le_sum_local_contributions 1 f}.Finite ∧
    {P : Place_1 k K | P.finrank_le_sum_local_contributions 1 f}.ncard ≤ frobenius_filtration_independence_bound k f ∧ {P : Place_1 k K | ¬P.finrank_le_sum_local_contributions 0 f}.Finite ∧
    {P : Place_1 k K | ¬P.finrank_le_sum_local_contributions 0 f}.ncard ≤ frobenius_filtration_independence_bound k f := by
  let s := (IntermediateFieldIndependence_2.hol_100 k f).support
  have hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h => mem_support_of_order_ne_zero L hf h
  have e1 : {P : Place_1 k K | P.finrank_le_sum_local_contributions 1 f} = ↑(s.filter fun P => 1 ≤ P.valuation_pow_degree_le_of_total_degree_le f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Place_1.finrank_le_sum_local_contributions]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : Place_1 k K | ¬P.finrank_le_sum_local_contributions 0 f} = ↑(s.filter fun P => P.valuation_pow_degree_le_of_total_degree_le f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Place_1.finrank_le_sum_local_contributions, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.valuation_pow_degree_le_of_total_degree_le f).card : ℕ) : ℤ) ≤ frobenius_filtration_independence_bound k f := by
    rw [pole_bound_eq_sum L hf s hs, ← pole_sum_eq_sum_neg_orders L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.valuation_pow_degree_le_of_total_degree_le f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.valuation_pow_degree_le_of_total_degree_le f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.valuation_pow_degree_le_of_total_degree_le f), max 0 (P.valuation_pow_degree_le_of_total_degree_le f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.valuation_pow_degree_le_of_total_degree_le f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.valuation_pow_degree_le_of_total_degree_le f < 0).card : ℕ) : ℤ) ≤ frobenius_filtration_independence_bound k f := by
    rw [pole_bound_eq_sum L hf s hs]
    calc (((s.filter fun P => P.valuation_pow_degree_le_of_total_degree_le f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.valuation_pow_degree_le_of_total_degree_le f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.valuation_pow_degree_le_of_total_degree_le f < 0), max 0 (-P.valuation_pow_degree_le_of_total_degree_le f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.valuation_pow_degree_le_of_total_degree_le f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem order_nat_abs_le_filtration_bound (f : K) (P : Place_1 k K) : (P.valuation_pow_degree_le_of_total_degree_le f).natAbs ≤ frobenius_filtration_independence_bound k f := by
  by_cases hf : f = 0
  · rw [hf, valuation_eq_exp_neg_order]; simp
  let s := (IntermediateFieldIndependence_2.hol_100 k f).support
  have hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h => mem_support_of_order_ne_zero L hf h
  by_cases h0 : P.valuation_pow_degree_le_of_total_degree_le f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.valuation_pow_degree_le_of_total_degree_le f) ≤ (frobenius_filtration_independence_bound k f : ℤ) := by
    rw [pole_bound_eq_sum L hf s hs, ← pole_sum_eq_sum_neg_orders L hf s hs]
    exact Finset.single_le_sum (f := fun P : Place_1 k K => max 0 (P.valuation_pow_degree_le_of_total_degree_le f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.valuation_pow_degree_le_of_total_degree_le f) ≤ (frobenius_filtration_independence_bound k f : ℤ) := by
    rw [pole_bound_eq_sum L hf s hs]
    exact Finset.single_le_sum (f := fun P : Place_1 k K => max 0 (-P.valuation_pow_degree_le_of_total_degree_le f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.valuation_pow_degree_le_of_total_degree_le f)
  have le_one_sub_inv_mul := le_max_right 0 (-P.valuation_pow_degree_le_of_total_degree_le f)
  omega

theorem pole_degree_le_iff_exists_effective_divisor (f : K) (e : ℕ) :
    frobenius_filtration_independence_bound k f ≤ e ↔ ∃ E : CartierDivisor k K, 0 ≤ E ∧ E.finrank_adjoin_le_card_of_galois_labels ≤ e ∧ f ∈ galois_double_theta_translate k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [frobenius_filtration_bound_zero]; exact Nat.zero_le _⟩
    simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  constructor
  · intro h
    refine ⟨(IntermediateFieldIndependence_2.hol_100 k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : CartierDivisor.finrank_adjoin_le_card_of_galois_labels ((IntermediateFieldIndependence_2.hol_100 k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (IntermediateFieldIndependence_2.hol_100 k f).divisor_degree_1 := by
        unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← degree_eq_divisor_degree]; exact_mod_cast h
    · rw [L.algebraic_extension_condition_1 k K]; intro P
      right
      rw [Finsupp.mapRange_apply, holomorphic_order_eq_valuation_exponent L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.algebraic_extension_condition_1 k K] at hm
    have hle_121 : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (IntermediateFieldIndependence_2.hol_100 k f).support ∪ E.support
    have hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (mem_support_of_order_ne_zero L hf h)
    have h1 : (frobenius_filtration_independence_bound k f : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels := by
      rw [pole_bound_eq_sum L hf s hs, map_ne_zero_and_degree_eq E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := hle_121 P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end w_arith.EffectiveForm_1.IdealGenerators_1
