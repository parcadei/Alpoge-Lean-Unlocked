import P.Core_M30414

namespace w_arith.ValuedFieldExtensions_5.Val.IntegralMinpoly

open IntermediateFieldIndependence_2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem place_order_antitone (P : Place_1 k K) {m n : ℤ} {a : K} (h : P.finrank_le_sum_local_contributions n a) (hmn : m ≤ n) : P.finrank_le_sum_local_contributions m a := by
  unfold Place_1.finrank_le_sum_local_contributions at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem transcendental_of_not_complex [IsCurveFunctionField k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have exists_weighted_homogeneous_monic_relation := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x exists_weighted_homogeneous_monic_relation
  exact hx c hc.symm

variable [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem constant_regular_at_place (P : Place_1 k K) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.field_algebra_condition k K P c hc).ge

theorem not_positive_order_of_constant (P : Place_1 k K) {c : k} (hc : c ≠ 0) : ¬P.finrank_le_sum_local_contributions 1 (algebraMap k K c) := by
  unfold Place_1.finrank_le_sum_local_contributions
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.field_algebra_condition k K P c hc] at h
    exact absurd h (by norm_num)

theorem local_bound_neg (P : Place_1 k K) {n : ℤ} {a : K} (h : P.finrank_le_sum_local_contributions n a) : P.finrank_le_sum_local_contributions n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.intermediate_field_polynomial_condition_holds_6 k K P _ _ ((map_ne_zero _).mpr h1) ha, L.field_algebra_condition k K P _ h1, zero_add]
  exact h

theorem local_bound_sub (P : Place_1 k K) {n : ℤ} {a b : K} (ha : P.finrank_le_sum_local_contributions n a) (hb : P.finrank_le_sum_local_contributions n b) :
    P.finrank_le_sum_local_contributions n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.to_add_valuation_1 k K P n a _ ha (local_bound_neg L P hb)

theorem place_residue_unique (P : Place_1 k K) (x : K) {c c' : k} (h : P.finrank_le_sum_local_contributions 1 (x - algebraMap k K c))
    (h' : P.finrank_le_sum_local_contributions 1 (x - algebraMap k K c')) : c' = c := by
  by_contra eva_108
  have hd := local_bound_sub L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact not_positive_order_of_constant L P (sub_ne_zero.mpr (Ne.symm eva_108)) hd

end w_arith.ValuedFieldExtensions_5.Val.IntegralMinpoly

namespace w_arith.ValuedFieldExtensions_5.Val

open IntermediateFieldIndependence_2 IntegralMinpoly

theorem zmod_linear_independence_criterion : residue_ring_linear_independence_condition := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (Place_1 k K) := L.algebraic_field_condition_1 k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.divisor_degree_1 k K X.x hnc).1
  refine ⟨transcendental_of_not_complex X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.algebraic_relation k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro h_loc_23654
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have h_loc_11950 : ∀ c : k, y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.finrank_le_sum_local_contributions (-1) (X.x - algebraMap k K c) :=
        local_bound_sub L y (hb.inf y) (place_order_antitone y (constant_regular_at_place L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply h_loc_23654
      have h0 : y.finrank_le_sum_local_contributions 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.to_add_valuation_1 k K y 0 _ _ h0 (constant_regular_at_place L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, h_loc_11950⟩
    have := hK 1 0 one_ne_zero (by simpa using (h_loc_11950 0).trans_ne (by norm_num))
    have h0 := h_loc_11950 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.finrank_le_sum_local_contributions 0 (X.x - algebraMap k K c) := place_order_antitone y hc (by norm_num)
    have hx : y.finrank_le_sum_local_contributions 0 X.x := by
      have := L.to_add_valuation_1 k K y 0 _ _ hc0 (constant_regular_at_place L y c)
      rwa [sub_add_cancel] at this
    have com_102 : y.val X.x = c := by
      have hex : ∃ c' : k, y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold Place_1.val
      simp only [hex, ↓reduceDIte]
      exact place_residue_unique L y X.x hc (Classical.choose_spec hex)
    have h_loc_1628 : 1 ≤ y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have h_loc_4297 : X.K y = y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, com_102, h_loc_4297, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (com_102 ▸ hb.exists_integral_tuple_nonvanishing y hx hK0)
    · have h0 : y.finrank_le_sum_local_contributions 0 (X.x - algebraMap k K c') := by
        have := local_bound_sub L y hx (constant_regular_at_place L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (place_residue_unique L y X.x hc (Or.inr (by omega)))

end w_arith.ValuedFieldExtensions_5.Val
