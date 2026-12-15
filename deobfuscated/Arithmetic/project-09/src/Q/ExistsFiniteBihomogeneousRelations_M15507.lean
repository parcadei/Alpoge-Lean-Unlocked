module
public import Q.IndicatorEqZeroOfNot_M67946
public import Q.ExistsCombinedThetaData_M79276
public import Q.PermutedRelationCompatibility_M01956

@[expose] public section

namespace FiniteModularCombinatorics
open Finset

variable {k : ℕ}
lemma ske_100 (x y : modular_matrix_space k) : ∑ t, modular_matrix_1 ℝ k x t * modular_matrix_1 ℝ k y t = algebraic_independent_of_adjoin_eq_top (x = y) * 2 ^ k := by
  rw [← modular_matrix_orthogonality two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [modular_matrix_symm t]; field_simp
lemma modular_matrix_zero_1 (x : modular_matrix_space k) : modular_matrix_1 ℝ k 0 x = 1 := by simp [modular_matrix_1]
lemma exists_admissible_scale_index (f : modular_matrix_space k → ℝ) : ∃ c : modular_matrix_space k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * modular_matrix_1 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * modular_matrix_1 ℝ k ξ v, by simp [modular_matrix_zero_1, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, modular_matrix_symm _ u]
  rw [← sum_indicator_eq_mul u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [modular_matrix_symm _ v, ske_100]; field_simp
lemma conv (c : modular_matrix_space k → ℝ) (g : modular_matrix_space k) :
    ∑ u, (∑ ξ, c ξ * modular_matrix_1 ℝ k ξ u) * (∑ ξ, c ξ * modular_matrix_1 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * modular_matrix_1 ℝ k ξ g := by
  simp only [sum_mul_sum, modular_pairing_add_right]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => algebraic_independent_of_adjoin_eq_top (ξ = η) * (2 ^ k * (c ξ * c η * modular_matrix_1 ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← ske_100, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_indicator_unique, sq]

lemma exists_finite_bihomogeneous_relations (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → modular_matrix_space k, ∀ ξ ≠ 0,
    2 * ∑ p, modular_matrix_1 ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ modular_matrix_space a × modular_matrix_space a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : modular_matrix_space a → modular_matrix_space a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => modular_matrix_1 ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => algebraic_independent_of_adjoin_eq_top (w u = 0) * 2 ^ a) fun u _ => by
      rw [← ske_100]
      refine sum_congr rfl fun v _ => ?_
      simp only [modular_matrix_zero_1, mul_one]
      simp only [modular_matrix_1, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [indicator_eq_zero_of_not (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [indicator_eq_zero_of_not h0, indep_congr_1]; split_ifs <;> simp

end FiniteModularCombinatorics
