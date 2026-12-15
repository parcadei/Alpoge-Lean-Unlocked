import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private noncomputable def residue_triple_value (i : Fin d) : DirectionalValuationData d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem residue_character_generator (i k : Fin d) : residue_triple_value i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem residue_character_word_eq_neg_one_pow_count (i : Fin d) (l : List (Fin d)) :
    residue_triple_value i (exists_eventual_affine_exponent l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons a l ih =>
    have hw : exists_eventual_affine_exponent (a :: l) = gen a * exists_eventual_affine_exponent l := by simp [exists_eventual_affine_exponent]
    rw [hw, map_mul, ih, residue_character_generator, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem residue_triple_value_eq_sign (i : Fin d) (P : Finset (Fin d)) :
    residue_triple_value i (card_le_of_derivative_lower_bound P) = if i ∈ P then -1 else 1 := by
  rw [card_le_of_derivative_lower_bound, residue_character_word_eq_neg_one_pow_count]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem finite_index_set_property : initial_segment_factorization_and_nonpowers := by
  intro d P
  refine ⟨fun eva_108 huniv hmem => ?_, fun hei_109 => ?_⟩
  · obtain ⟨i, hi⟩ := eva_108
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (residue_triple_value i) hn
    have hj' := congrArg (residue_triple_value j) hn
    rw [map_zpow, residue_triple_value_eq_sign, residue_triple_value_eq_sign] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have h_le_562 := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine h_le_562.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact hei_109 a ha b hb
    have szp_100 : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [card_le_of_derivative_lower_bound, card_le_of_derivative_lower_bound, card_le_of_derivative_lower_bound, exists_eventual_affine_exponent, exists_eventual_affine_exponent, exists_eventual_affine_exponent, szp_100, ← List.prod_append, ← List.map_append,
      hsplit]

end w_arith.PolynomialLinearAlgebra_1.Order
