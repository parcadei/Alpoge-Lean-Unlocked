import P.Kappa40_M96122
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem successor_vector_apply (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    successor_vector_family (K := K) n r j = 0 ∨ successor_vector_family (K := K) n r j = 1 := by
  unfold successor_vector_family
  split_ifs <;> simp

omit [NumberField K] in
private theorem infinite_norm_binary_cons (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm_1 w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm_1
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem finite_norm_binary_cons (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finite_place_vector_value v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finite_place_vector_value
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem successor_form_height (n : ℕ) (r : Fin (n + 1)) : formHeight_1 (successor_vector_family (K := K) n r) = 0 := by
  unfold formHeight_1 affineHeight_1 relativeLogHeight_1
  simp [infinite_norm_binary_cons _ _ (successor_vector_apply (K := K) n r),
    finite_norm_binary_cons _ _ (successor_vector_apply (K := K) n r)]

theorem fueter_polya_condition_holds_1 : fueter_polya_condition_2 := by
  intro K _ _ n
  have h : listHeight_1 (successor_vector_family (K := K) n) = 0 := by
    unfold listHeight_1
    simp [successor_form_height]
  unfold log_height_linear_family
  rw [h, add_zero]

end ExplicitBounds_1.EffectiveSubspace_1
