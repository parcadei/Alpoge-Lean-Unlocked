module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem exists_list_leading_data (hC : field_polynomial_relation_4) (n : ℕ) (ρ : List polynomial_part) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (finite_condition_of_radial_contraction : List polynomial_part),
      Ideal.ofList ((ρ ++ finite_condition_of_radial_contraction).map (polynomial_part.exists_homogeneous_dot_product n)) = J →
      ∃ l : List PolynomialLeadingData,
        (∀ t < l.length, (l.getD t default).check n ρ
          (finite_condition_of_radial_contraction ++ (l.map (PolynomialLeadingData.distinguished_polynomial_part n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ finite_condition_of_radial_contraction ++ l.map (PolynomialLeadingData.distinguished_polynomial_part n)).map (polynomial_part.exists_homogeneous_dot_product n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro finite_condition_of_radial_contraction blo_104
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ finite_condition_of_radial_contraction).map (polynomial_part.exists_homogeneous_dot_product n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ finite_condition_of_radial_contraction fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (finite_condition_of_radial_contraction ++ [s.distinguished_polynomial_part n])).map (polynomial_part.exists_homogeneous_dot_product n)) := by
      rw [← blo_104]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (finite_condition_of_radial_contraction ++ [s.distinguished_polynomial_part n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem intermediate_field_polynomial_condition_50 : specialization_of_sparse_polynomial_rules := by
  intro hS hN hC n ρ
  obtain ⟨log_height_add_le_of_finrank_le, -, -, -, hconst, -, -, -, -, hsum, h_arg_9627, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := exists_list_leading_data hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (PolynomialLeadingData.distinguished_polynomial_part n)) (C c) hmem
  have h_loc_842 : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have h_loc_9391 : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (PolynomialLeadingData.distinguished_polynomial_part n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (PolynomialLeadingData.distinguished_polynomial_part n)) := by
    rw [← List.zip_append h_loc_842, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : polynomial_part.compare_polynomial_parts n (polynomial_part.add (polynomial_part.weierstrass_sum_sub_coordinates ((cs.take ρ.length).zip ρ))
      (polynomial_part.weierstrass_sum_sub_coordinates ((cs.drop ρ.length).zip (l.map (PolynomialLeadingData.distinguished_polynomial_part n)))))
      (polynomial_part.const c) = true := by
    rw [h_arg_9627, log_height_add_le_of_finrank_le, hsum, hsum, hconst]
    exact hcs
  have szp_100 : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (PolynomialLeadingData.distinguished_polynomial_part n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [check_polynomial_parts, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, h_loc_842⟩, h_loc_9391⟩, heq⟩, szp_100⟩

end w_arith.AbelianHeights_1
