module
public import Q.IndicatorEqZeroOfNot_M67946
public import Q.ExistsCombinedThetaData_M79276
public import Q.PermutedRelationCompatibility_M01956

@[expose] public section

namespace FiniteModularCombinatorics
open Finset

variable {k : ℕ}
lemma ske_100 (x y : modular_matrix_space k) : ∑ t, modular_matrix_1 ℝ k x t * modular_matrix_1 ℝ k y t = algebraic_independent_of_adjoin_eq_top (x = y) * 2 ^ k := by
  rw [← modular_matrix_orthogonality two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [modular_matrix_symm t y]; field_simp
lemma modular_matrix_zero_1 (x : modular_matrix_space k) : modular_matrix_1 ℝ k 0 x = 1 := by
  simp [modular_matrix_1]
lemma exists_admissible_scale_index (f : modular_matrix_space k → ℝ) : ∃ c : modular_matrix_space k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * modular_matrix_1 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * modular_matrix_1 ℝ k v ξ), by
    rw [sum_mul]; simp [modular_matrix_symm _ 0, modular_matrix_zero_1], fun u => ?_⟩
  rw [← sum_indicator_eq_mul u f]
  simp only [← modular_matrix_orthogonality (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : modular_matrix_space k → ℝ) (g : modular_matrix_space k) :
    ∑ u, (∑ ξ, c ξ * modular_matrix_1 ℝ k ξ u) * (∑ ξ, c ξ * modular_matrix_1 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * modular_matrix_1 ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * modular_matrix_1 ℝ k ξ u * (c η * (modular_matrix_1 ℝ k η u * modular_matrix_1 ℝ k η g)) =
      algebraic_independent_of_adjoin_eq_top (ξ = η) * (2 ^ k * (c ξ * c η * modular_matrix_1 ℝ k η g)) := by
    rw [← mul_assoc, ← ske_100, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, modular_pairing_add_right]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, sum_indicator_unique]; ring

lemma exists_finite_bihomogeneous_relations (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → modular_matrix_space k, ∀ ξ ≠ 0,
    2 * ∑ p, modular_matrix_1 ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ modular_matrix_space a × modular_matrix_space a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : modular_matrix_space a → modular_matrix_space a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : modular_matrix_space a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : modular_matrix_1 ℝ k ξ (fun t => u (e t).1 * v (e t).2) = modular_matrix_1 ℝ a (w u) v := by
    simp only [modular_matrix_1, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm]
  have hp u : algebraic_independent_of_adjoin_eq_top (w u = 0) + algebraic_independent_of_adjoin_eq_top (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (algebraic_independent_of_adjoin_eq_top (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (algebraic_independent_of_adjoin_eq_top (w (u + δ) = 0) : ℝ))
      (fun u => algebraic_independent_of_adjoin_eq_top (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (algebraic_independent_of_adjoin_eq_top (w u = 0) + algebraic_independent_of_adjoin_eq_top (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : modular_matrix_space a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => modular_matrix_1 ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have wed_100 u : ∑ v, modular_matrix_1 ℝ a (w u) v = algebraic_independent_of_adjoin_eq_top (w u = 0) * 2 ^ a := by simpa [modular_matrix_zero_1] using ske_100 (w u) 0
  simp only [hg, wed_100, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end FiniteModularCombinatorics
