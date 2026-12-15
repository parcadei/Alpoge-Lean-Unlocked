module
public import P.FiniteFamilyCondition_M17961

public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma contraction_coeff (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → polynomial_algebra_2 ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (vertex_coefficient_transform vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma coboundary_coeff (c : Finset ι → κ → polynomial_algebra_2 ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (alternating_face_sum c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [alternating_face_sum, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma insert_erase_sign_cancel {J : Finset ι} {j v : ι} (hj : j ∈ J) (wed_100 : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have h_ne_41 : j ≠ v := fun h => wed_100 (h ▸ hj)
  have h_mem_1598 : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [wed_100])
    · rfl
  have h_lt_365 : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [h_mem_1598, ← h_lt_365]
  rcases h_ne_41.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem finite_complex_criterion : alternating_face_vertex_homotopy_identity := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coboundary_coeff,
    contraction_coeff]
  by_cases wed_100 : vertex a ∈ J
  · rw [ite_eq_left wed_100, add_zero, Finset.sum_eq_single_of_mem _ wed_100]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase wed_100, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ h_ne_41
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm h_ne_41, wed_100⟩), smul_zero]
  · rw [ite_eq_right wed_100, Finset.sum_insert wed_100, Finset.erase_insert wed_100, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have h_ne_41 : vertex a ≠ j := fun h => wed_100 (h ▸ hj)
    rw [ite_eq_right fun h => wed_100 (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne h_ne_41,
      smul_smul, smul_smul, insert_erase_sign_cancel hj wed_100, neg_smul, add_neg_cancel]

end w_arith.AbelianHeights_1.curve_open_pair_data
