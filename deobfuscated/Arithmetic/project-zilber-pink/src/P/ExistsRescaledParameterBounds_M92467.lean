import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT

variable {N : ℕ → ℕ → ℤ} {o e k s t : ℕ}

structure ChainMatrixConditions (N : ℕ → ℕ → ℤ) (o e : ℕ) : Prop where
  le : o ≤ 2
  l : ∀ i, 3 < i → i ≤ e → N (i - 1) i ≤ -1
  r : ∀ i, 3 ≤ i → i < e → N (i + 1) i ≤ -1
  matrix_bound_of_embedding_weights : ∀ x : ℕ → ℤ, (∀ i, 0 ≤ x i ∧ (x i ≠ 0 → (3 ≤ i ∧ i ≤ e) ∨ i < o)) → ∀ j, x j ≠ 0 → ∃ i, 0 < x i ∧
    ∀ (a b c d : ℕ) (p q u v : ℤ), (a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      (N a i ≤ -p ∨ x a = 0) → (N b i ≤ -q ∨ x b = 0) → (N c i ≤ -u ∨ u = 0) → (N d i ≤ -v ∨ v = 0) →
        p * x a + q * x b + u * x c + v * x d < 2 * x i
namespace ChainMatrixConditions
variable (g : ChainMatrixConditions N o e)
include g
theorem x_coordinate_add_sub_identity (a : 3 ≤ s) (b : s + 1 < t) (c : t ≤ e) (d : N s t ≤ -1) (d' : N t s ≤ -1) : False := by
  obtain ⟨i, p, h⟩ := g.matrix_bound_of_embedding_weights (fun i => if s ≤ i ∧ i ≤ t then 1 else 0) (fun i => by omega) s (by omega)
  have l := g.l i
  have r := g.r i
  by_cases q : i = s
  · subst q
    have := h (i + 1) t 0 1 1 1 0 0
    omega
  by_cases q : i = t
  · subst q
    have := h (i - 1) s 0 1 1 1 0 0
    omega
  have := h (i - 1) (i + 1) 0 1 1 1 0 0
  omega
theorem exists_equal_valuation_of_sum_eq_zero (z : 0 < o) (a : 3 ≤ s) (b : s < t) (c : t ≤ e) (d : N s 0 ≤ -1 ∧ N 0 s ≤ -1) (d' : N t 0 ≤ -1 ∧ N 0 t ≤ -1) : False := by
  obtain ⟨i, p, h⟩ := g.matrix_bound_of_embedding_weights (fun i => if (s ≤ i ∧ i ≤ t) ∨ i = 0 then 1 else 0) (fun i => by omega) s (by omega)
  have l := g.l i
  have r := g.r i
  by_cases q : i = 0
  · subst q
    have := h s t 1 2 1 1 0 0
    omega
  by_cases q : i = s ∨ i = t
  · have := h (i - 1) (i + 1) 0 1 1 1 1 0
    rcases q with rfl | rfl <;> omega
  have := h (i - 1) (i + 1) 0 1 1 1 0 0
  omega
set_option maxHeartbeats 800000 in
theorem exists_rescaled_parameter_bounds (w : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (m : w ∈ [(2, 2, 1, 1, 1, 1), (4, 1, 1, 1, 2, 1), (1, 4, 2, 1, 1, 1), (3, 1, 1, 1, 1, 2),
      (3, 1, 1, 2, 3, 1), (1, 3, 1, 2, 1, 1), (1, 3, 3, 1, 1, 2), (2, 1, 1, 2, 1, 3), (2, 1, 1, 3, 2, 2), (1, 2, 1, 3, 1, 2),
      (1, 2, 2, 2, 1, 3)]) (a : N t (t + 1) ≤ -w.1) (b : N (t + 1) t ≤ -w.2.1) (c : 2 + w.2.2.2.1 ≤ t) (d : t + w.2.2.2.2.2 ≤ e) :
    False := by
  have := g.matrix_bound_of_embedding_weights fun i => if i ≤ t then w.2.2.1 * max 0 (w.2.2.2.1 - t + i) else w.2.2.2.2.1 * max 0 (w.2.2.2.2.2 + t + 1 - i)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only at *
    obtain ⟨i, p, h⟩ := this (fun i => by omega) t (by omega)
    clear this
    have l := g.l i
    have r := g.r i
    by_cases q : i = t
    · subst q
      have := h (i - 1) (i + 1) 0 1 1 _ 0 0 (by omega) (by omega) (.inl b)
      omega
    by_cases q : i = t + 1
    · subst q
      have := h t (t + 1 + 1) 0 1 _ 1 0 0 (by omega) (.inl a)
      omega
    have := h (i - 1) (i + 1) 0 1 1 1 0 0
    omega
set_option maxHeartbeats 800000 in
theorem star (w : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (m : w ∈ [(1, 1, 1, 1, 3, 2, 1), (1, 1, 1, 1, 4, 2, 0), (1, 1, 2, 1, 6, 3, 0),
      (1, 1, 1, 2, 6, 3, 0), (2, 1, 1, 1, 2, 1, 0), (1, 2, 1, 1, 2, 2, 0)]) (z : w.2.2.2.2.2.2 < o) (a : N 0 k ≤ -w.1)
    (b : N k 0 ≤ -w.2.1) (c : w.2.2.2.2.1 ≤ w.2.2.1 * (k - 2)) (d : w.2.2.2.2.1 ≤ w.2.2.2.1 * (e + 1 - k))
    (f : w.2.2.2.2.2.2 = 1 → N 0 1 ≤ -1 ∧ N 1 0 ≤ -1) : False := by
  have := g.matrix_bound_of_embedding_weights fun i => if i = 0 then w.2.2.2.2.2.1 else if i = 1 then w.2.2.2.2.2.2 else
    max 0 (min (w.2.2.2.2.1 - w.2.2.1 * (k - i)) (w.2.2.2.2.1 - w.2.2.2.1 * (i - k)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only at *
    obtain ⟨i, p, h⟩ := this (fun i => by omega) 0 (by omega)
    clear this
    have l := g.l i
    have r := g.r i
    by_cases q : i = 0
    · subst q
      have := h k 1 2 (e + 1) _ 1 0 0 (by omega) (.inl b)
      omega
    by_cases q : i = 1
    · subst q
      have := h 0 2 3 4 1 1 0 0
      omega
    by_cases q : i = k
    · subst q
      have := h (i - 1) (i + 1) 0 1 1 1 _ 0 (by omega) (by omega) (by omega) (.inl a)
      omega
    have := h (i - 1) (i + 1) 0 1 1 1 0 0
    omega
theorem exists_thresholds_for_auxiliary_residue_bounds {y z : ℕ} (m : y + z = 1) (a : 3 ≤ s) (b : s + 1 ≤ t) (c : t + 1 ≤ e)
    (L : (y < o ∧ N y (s + 1) ≤ -1 ∧ N (s + 1) y ≤ -1) ∨ N s (s + 1) ≤ -2 ∨ N (s + 1) s ≤ -2)
    (R : (z < o ∧ N z t ≤ -1 ∧ N t z ≤ -1) ∨ N (t + 1) t ≤ -2 ∨ N t (t + 1) ≤ -2) : False := by
  have l1 := g.l (s + 1)
  have exists_square_decomposition_of_quartic := g.l (t + 1)
  have r1 := g.r s
  have r2 := g.r t
  rw [Nat.add_sub_cancel] at l1 exists_square_decomposition_of_quartic
  obtain ⟨A, P, u, hL, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ : ∃ A P u : ℤ, (A, P, u) ∈ [(1, 1, 1), (1, 0, 2), (2, 0, 1)] ∧ N s (s + 1) ≤ -u ∧
      N (s + 1) s ≤ -A ∧ (P = 1 → y < o ∧ N y (s + 1) ≤ -1 ∧ N (s + 1) y ≤ -1) := by
    rcases L with L | L | L
    exacts [⟨1, 1, 1, by simp, by omega⟩, ⟨1, 0, 2, by simp, by omega⟩, ⟨2, 0, 1, by simp, by omega⟩]
  obtain ⟨B, Q, v, hR, v1, v2, v3⟩ : ∃ A P u : ℤ, (A, P, u) ∈ [(1, 1, 1), (1, 0, 2), (2, 0, 1)] ∧ N (t + 1) t ≤ -u ∧
      N t (t + 1) ≤ -A ∧ (P = 1 → z < o ∧ N z t ≤ -1 ∧ N t z ≤ -1) := by
    rcases R with L | L | L
    exacts [⟨1, 1, 1, by simp, by omega⟩, ⟨1, 0, 2, by simp, by omega⟩, ⟨2, 0, 1, by simp, by omega⟩]
  clear L R l1 exists_square_decomposition_of_quartic r1 r2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hL hR
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, index_le_threshold⟩ : ∃ x : ℕ → ℤ, x y = P ∧ x z = Q ∧ x s = A ∧ x (t + 1) = B ∧ (∀ i, s < i → i ≤ t → x i = 2) ∧
      ∀ i, 2 ≤ i → i < s ∨ t + 1 < i → x i = 0 :=
    ⟨fun i => if i = y then P else if i = z then Q else if i = s then A else if i = t + 1 then B else if s < i ∧ i ≤ t then 2 else 0,
      by grind, by grind, by grind, by grind, fun i => by grind, fun i => by grind⟩
  have cs : ∀ i, i = y ∨ i = z ∨ i = s ∨ i = t + 1 ∨ (s < i ∧ i ≤ t) ∨ x i = 0 := fun i => by have := index_le_threshold i; omega
  have a1 := differential_criterion_of_chordal_bounds (s + 1)
  have a2 := differential_criterion_of_chordal_bounds t
  have a3 := index_le_threshold 2
  obtain ⟨i, p, h⟩ := g.matrix_bound_of_embedding_weights x (fun i => by
    have := differential_criterion_of_chordal_bounds i
    rcases cs i with rfl | rfl | rfl | rfl | _ | _ <;> omega) s (by omega)
  rcases cs i with rfl | rfl | rfl | rfl | q | q
  · have := h (s + 1) 2 z (e + 1) 1 0 0 0
    omega
  · have := h t 2 y (e + 1) 1 0 0 0
    omega
  · have := h (i + 1) 2 0 1 A 0 0 0
    rw [a1 (by omega) b] at this
    omega
  · have := h t 2 0 1 B 0 0 0
    rw [a2 (by omega) le_rfl] at this
    omega
  · have l := g.l i
    have r := g.r i
    have := differential_criterion_of_chordal_bounds i
    have := differential_criterion_of_chordal_bounds (i - 1)
    have := differential_criterion_of_chordal_bounds (i + 1)
    have h_loc_10895 : u * x s + P * x y = 2 := by rcases hL with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have h_le_427 : v * x (t + 1) + Q * x z = 2 := by rcases hR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    by_cases bracket_quadratic_form_le : i = s + 1 <;> by_cases definable_formula_exists_arrays : t = i
    · subst bracket_quadratic_form_le definable_formula_exists_arrays
      have := h s (s + 1 + 1) y z u v P Q
      omega
    · subst bracket_quadratic_form_le
      have := h s (s + 1 + 1) y z u 1 P 0
      omega
    · subst definable_formula_exists_arrays
      have := h (t - 1) (t + 1) y z 1 v 0 Q
      omega
    · have := h (i - 1) (i + 1) y z 1 1 0 0
      omega
  · omega
end ChainMatrixConditions

end finite_scale_index.LT
