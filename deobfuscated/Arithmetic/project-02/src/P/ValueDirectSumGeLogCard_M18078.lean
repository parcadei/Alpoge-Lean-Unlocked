import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace finite_matrix_field_property

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem value_direct_sum_ge_log_card {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : derivation_coordinate_condition D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem scaled_minor_formula {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : derivation_coordinate_condition D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : row_100 D v = row_100 D z * row_100 D' v := by
  unfold row_100
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [value_direct_sum_ge_log_card h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem derivation_det_cons {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    row_100 D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * row_100 (D ∘ k.succAbove) y := by
  unfold row_100
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem derivation_det_expansion_2 {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    derivation_array_expression D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * row_100 (D ∘ k.succAbove) (y a) := by
  unfold derivation_array_expression
  simp_rw [derivation_det_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end finite_matrix_field_property

theorem finite_matrix_field_property : natural_field_bound_condition := by
  intro h_loc_24243 L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [w_arith.uniform_bombieri_lang.finite_matrix_field_property.derivation_det_expansion_2, w_arith.uniform_bombieri_lang.finite_matrix_field_property.derivation_det_expansion_2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((h_loc_24243 L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, derivation_array_expression D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * row_100 (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [w_arith.uniform_bombieri_lang.finite_matrix_field_property.derivation_det_expansion_2, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [w_arith.uniform_bombieri_lang.finite_matrix_field_property.derivation_det_expansion_2]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold derivation_array_expression
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w_arith.uniform_bombieri_lang.finite_matrix_field_property.scaled_minor_formula hD D (Fin.cons r (y a))]
    ring
  · unfold exists_common_source_indices
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w_arith.uniform_bombieri_lang.finite_matrix_field_property.scaled_minor_formula hD D (Fin.cons (c a) (y a))]

end w_arith.uniform_bombieri_lang
