module
public import P.RecursiveIndependenceBound_M48537

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem one_le_relative_log_height_cons {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight_1 x := by
  unfold relativeLogHeight_1
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm_1 w x := fun w => by
    unfold infiniteNorm_1
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ finite_place_vector_value v x := fun v => by
    unfold finite_place_vector_value
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem form_height_nonneg_1 {n : ℕ} (α : Fin n → K) : 0 ≤ formHeight_1 α := by
  unfold formHeight_1 affineHeight_1
  exact div_nonneg (Real.log_nonneg (one_le_relative_log_height_cons _ 0 (by simp))) (Nat.cast_nonneg _)

theorem log_abs_number_field_discr_nonneg_1 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem one_le_integer_vector_height {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ integer_vector_height x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold integer_vector_height
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem linear_independence_condition_holds_2 : form_and_integer_vector_height_bounds :=
  ⟨fun F _ _ _ α => ⟨form_height_nonneg_1 α, by
      unfold field_tuple_height
      linarith [log_abs_number_field_discr_nonneg_1 (K := F)]⟩,
    fun _ x hx => one_le_integer_vector_height x hx⟩

end w_arith.Roth_1.Subspace_1
