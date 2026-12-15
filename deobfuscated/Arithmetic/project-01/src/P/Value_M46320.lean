import P.ExistsComplementaryRankMinor_M34914

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g} {s : TwoSidedPhaseData g M} {c d : ℂ}

private theorem det_augmented_matrix (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem TwoSidedPhaseData.genus_pair_relation.value_1 (h : s.genus_pair_relation c d P Q) (r : theta_coordinate_index g M) (e : Bool) :
    theta_value_derivative_vector M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.exists_complementary_rank_minor Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem TwoSidedPhaseData.genus_pair_relation.theta_coordinate_value_pow_four_transform (h : s.genus_pair_relation c d P Q) (f : genus_indexed_polynomial_family g → theta_coordinate_index g M) :
    theta_coordinate_value M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.exists_complementary_rank_minor Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, int_109⟩, h⟩ := h
  have e : (of fun i => theta_value_derivative_vector M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.exists_complementary_rank_minor Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have dif_105 : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, int_109]
    ring
  rw [theta_coordinate_value, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, dif_105]
  ring

theorem TwoSidedPhaseData.genus_pair_relation.exists_nearby_value_with_bounded_finset (h : s.genus_pair_relation c d P Q) (f : Option (Fin g) → FiniteRelationWitnesses (Fin g) M) :
    theta_frame_value M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.exists_complementary_rank_minor Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => theta_value_derivative_vector M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.exists_complementary_rank_minor Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.exists_complementary_rank_minor Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [TwoSidedPhaseData.exists_complementary_rank_minor, theta_value_derivative_vector]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [theta_frame_value, e, det_smul, det_mul, det_augmented_matrix, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem theta_polynomial_eq_zero_of_all_left {f : genus_indexed_polynomial_family g → theta_coordinate_index g M} (h : ∀ i, ¬ (f i).isRight) (P : genus_index_1 g) :
    theta_coordinate_value M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [theta_value_derivative_vector, h i]

end NumberFieldEmbeddings_1
