import P.BoundedMultiIndices_M82585

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

namespace fixed_degree_multiindex_card_bound

theorem mem_bounded_multi_indices_iff_degree (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ bounded_multi_indices q D ↔ μ.degree = D := by
  rw [bounded_multi_indices, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem antidiagonal_restriction_injective (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v wed_100 w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at wed_100 hw
  have h_loc_8421 : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => h_loc_8421 i
  funext i
  refine Fin.lastCases ?_ (fun j => h_loc_8421 j) i
  omega

theorem card_antidiagonal_tuple_le_pow (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (antidiagonal_restriction_injective q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v wed_100
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at wed_100
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end fixed_degree_multiindex_card_bound

open fixed_degree_multiindex_card_bound in
theorem polynomial_system_condition_holds : fixed_degree_multiindex_card_bound := by
  intro q D
  refine ⟨mem_bounded_multi_indices_iff_degree q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [bounded_multi_indices, Finset.card_map, Nat.add_sub_cancel]
  exact card_antidiagonal_tuple_le_pow q' D

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
