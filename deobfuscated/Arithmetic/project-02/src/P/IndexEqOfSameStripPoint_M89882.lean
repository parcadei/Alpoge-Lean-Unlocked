import P.Curves_M28213

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open Set Filter w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds BoxMeasureSpace
open FiniteGroupActions (FiniteFilterLaws)

private theorem index_eq_of_same_strip_point {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra eva_108
  rcases Nat.lt_or_gt_of_ne eva_108 with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem empty_edge_set_closed (hw : finite_norm_bound_2) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : Closed_1 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : card_le_of_derivative_lower_bound (∅ : Finset (Fin (m + 2))) = 1 := by simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem finite_type_finset_condition : core_premise := by
  intro exists_bounded_integral_vectors finite_filter_laws integer_filter_condition_1 finset_eq polynomial_continuity_eq k d n Q u₀ L a β h_loc_11894
  obtain ⟨O₁, h_loc_11790, h₁⟩ := integer_filter_condition_1 k d n Q u₀ L a β h_loc_11894
  obtain ⟨O₂, h_loc_12713, h₂⟩ := finset_eq k d n Q u₀ L a β h_loc_11894
  obtain ⟨h_arg_10360, h_arg_11640, h₃⟩ := polynomial_continuity_eq k d n Q u₀ L a β h_loc_11894
  refine ⟨O₁ ∩ O₂ ∩ h_arg_10360, inter_mem (inter_mem h_loc_11790 h_loc_12713) h_arg_11640, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have h_loc_1534 := h₂ u hu₂
  have h_loc_20792 := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have h_mem_44 : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine finite_filter_laws.finset_index_eq d (d + n) (Fin k) (Q.j u) (Q.ε u.has_100) (Q.ε' u) (Q.extend u) (bal_100 col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [bal_100]
    · intro p' hp' q' hq' hpj h_ne_zero_254 w hw g hg h_loc_13220
      obtain ⟨i, rfl⟩ := h_mem_44 p' hpj
      obtain ⟨i', rfl⟩ := h_mem_44 q' h_ne_zero_254
      simp only [bal_100, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (h_loc_1534 col (col p) i i' hcol hp' hq' w hw g hg h_loc_13220))
  · intro hgen szp_100
    have hN : u₀.1.RelatedMatrixImages := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases eva_108 : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := eva_108
          obtain ⟨π, σ, -, -, h_loc_2130, hπ⟩ :=
            finite_filter_laws.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.has_100) (Q.ε' u) (Q.extend u)
          obtain ⟨N, lie_103, hN1⟩ := szp_100 (Q.j u i) w
          have hclosed : Closed_1 (Q.ε u.has_100) {i' | Q.j u i' ∈ bal_100 col (Q.j u i)} w := by
            refine ⟨N, lie_103, ?_⟩
            rw [← h_loc_2130, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [bal_100, hi]
        · push Not at eva_108
          convert empty_edge_set_closed exists_bounded_integral_vectors.group_bound_data.translation_bound_of_steps (Q.ε u.has_100) w using 2
          simp [eva_108 _]
      · push Not at hT
        exact (exists_bounded_integral_vectors.polynomial_finset_spec k d Q.toNormalLevelSubgroup u₀.1 L a β h_loc_11894.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra eva_108
    have hε := h_loc_20792 i i' (hgen hN i) h
    obtain ⟨-, v, -, wed_100⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      index_eq_of_same_strip_point h_loc_11894.1.1 h_loc_11894.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact finite_filter_laws.nat_list_eq (d + n) (Fin k) (Q.ε' u) (bal_100 col (Q.m u i)) v (Q.m u i) (by simp [bal_100])
      (Q.m u i') (by simp [bal_100, ht]) (fun e => eva_108 (hm e)) wed_100 (hε.symm.trans wed_100) (szp_100 _ v)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
