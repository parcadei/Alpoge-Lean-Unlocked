import P.IndependentEvaluationCriterion_M37953

noncomputable section

open Matrix

namespace w_arith.Hyperbolic_1.Log_1.ComplexMatrixSpan

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.MonomialExpansion_1

theorem determinant_cofactor_expansion {c P : ℕ} (G : Fin (c + 1) → Space_1 P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : Space_1 P) :
    (augmented_minor_matrix G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (augmented_minor_matrix (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (augmented_minor_matrix G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [augmented_minor_matrix, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (augmented_minor_matrix G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      augmented_minor_matrix (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [augmented_minor_matrix]
    · simp [augmented_minor_matrix, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [augmented_minor_matrix, Fin.val_succ]

theorem matrix_relation_of_mem_span {c P : ℕ} (G : Fin (c + 1) → Space_1 P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → Space_1 P) (w : Space_1 P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (augmented_minor_matrix (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (augmented_minor_matrix G (Fin.cons l β) w).det = 0 := by
    have hB : augmented_minor_matrix G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [augmented_minor_matrix]
    rw [hB]
    refine det_eq_zero_of_rows_in_small_span _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [determinant_cofactor_expansion] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (augmented_minor_matrix (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (augmented_minor_matrix (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end w_arith.Hyperbolic_1.Log_1.ComplexMatrixSpan
