import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.One (lead)

namespace integral_basis_of_absolute_bounds
variable {F ι : Type} [Field F] {s : ℕ}

theorem mul_initial_columns [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * initial_matrix_columns V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [initial_matrix_columns, Matrix.mul_apply]

theorem formally_etale_derivation_extension (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem nonempty_index_map_of_injective_mul_vec [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have eva_108 : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact eva_108 (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_eq_sum_cast_le_of_tail_zero (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end integral_basis_of_absolute_bounds

open integral_basis_of_absolute_bounds in
theorem uniform_place_bound_holds : integral_basis_of_absolute_bounds := by
  intro h_mem_2065 submodule_integrality F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_arg_14331, analytic_differentiability_13, log_height_le_of_size_bound⟩ := h_mem_2065 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := nonempty_index_map_of_injective_mul_vec V hSt.1
  have key := submodule_integrality F ι j (initial_matrix_columns V C j) Φ S h_arg_14331 analytic_differentiability_13 T o o' ?_ ?_
  · rw [← sum_eq_sum_cast_le_of_tail_zero j (fun k => Real.log (matrix_vector_height V (fun i => C i k)))]
    simpa only [log_height_le_of_size_bound] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := formally_etale_derivation_extension τ₀ j τ
    have h := ho w hw τ'
    rw [mul_initial_columns, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := formally_etale_derivation_extension τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, initial_matrix_columns, Matrix.submatrix_submatrix] using h

end w_arith.FixedDegree_1
