module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : AlgebraFiltration k A}

private theorem mem_filtered_polynomial_submodule_iff {n : ℕ} {G : A[X]} :
    G ∈ filtered_polynomial_submodule F n ↔
      ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem nat_degree_le_of_filtered {n : ℕ} {G : A[X]} (hG : G ∈ filtered_polynomial_submodule F n) :
    G.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => (mem_filtered_polynomial_submodule_iff.1 hG j).2 hj

private theorem coeff_mem_of_filtered {n : ℕ} {G : A[X]} (hG : G ∈ filtered_polynomial_submodule F n)
    (j : ℕ) : G.coeff j ∈ F.level (n - j) := by
  rcases le_or_gt j n with h | h
  · exact (mem_filtered_polynomial_submodule_iff.1 hG j).1 h
  · rw [(mem_filtered_polynomial_submodule_iff.1 hG j).2 h]
    exact zero_mem _

theorem polynomial_submodule_absolute_value : absolute_value_bound_28 := by
  intro hF k A _ _ _ F
  obtain ⟨hint, ten_101, -⟩ := hF k A F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine mem_filtered_polynomial_submodule_iff.2 fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · simp
      · simpa using F.one_mem
    · exact coeff_X_of_ne_one hj.ne'
  · refine fun n a ha => mem_filtered_polynomial_submodule_iff.2 fun j => ⟨fun _ => ?_, fun hj => ?_⟩
    · rw [coeff_C]
      split_ifs with h
      · subst h
        simpa using ha
      · exact zero_mem _
    · exact coeff_C_of_ne_zero (by omega)
  · refine fun n G hG => mem_filtered_polynomial_submodule_iff.2 fun j => ⟨fun _ => ?_, fun hj => ?_⟩
    · simpa using hint (n - j) (G.coeff j)
    · rw [coeff_map, coeff_eq_zero_of_natDegree_lt (hG.trans_lt hj), map_zero]
  · intro n b G hb hG
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (nat_degree_le_of_filtered hG))]
    refine Submodule.sum_mem _ fun j hj => ?_
    have h := F.mul_mem (coeff_mem_of_filtered hG j) (ten_101 1 j b hb)
    rwa [mul_one, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))] at h
  · intro n b G hb hG
    have exists_weighted_homogeneous_monic_relation := nat_degree_le_of_filtered hG
    refine mem_filtered_polynomial_submodule_iff.2 fun j => ⟨fun _ => ?_, fun hj => ?_⟩
    · rw [coeff_divByMonic_X_sub_C]
      refine Submodule.sum_mem _ fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.1 hi
      refine F.mono ?_ (F.mul_mem (ten_101 1 _ b hb) (coeff_mem_of_filtered hG i))
      omega
    · rw [coeff_divByMonic_X_sub_C, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end w_arith.scalar_extension_condition_1.FramePoleData
