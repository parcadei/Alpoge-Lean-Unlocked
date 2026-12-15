module
public import P.ExistsGeometricBoundOfGenerators_M06506
public import P.LogValueAdd_M35036

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace AdditiveGroupFunctorLift

open Classical in
def index_neighborhood (r t : ℕ) (c : Fin (polynomial_order_bound_1 r t + 1)) : Finset (Fin (polynomial_order_bound_1 r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem neighborhood_eq_empty_iff (c : Fin (polynomial_order_bound_1 r t + 1)) :
    index_neighborhood r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold index_neighborhood
  split_ifs with h
  · simp [h]
  · simp [h]

theorem diagonal_generator_formula {c n : Fin (polynomial_order_bound_1 r t + 1)} (h : n ∈ index_neighborhood r t c) :
    n = exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold index_neighborhood at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem center_mem_index_neighborhood {c : Fin (polynomial_order_bound_1 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) :
    exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none ∈ index_neighborhood r t c := by
  simp [index_neighborhood, hc]

theorem positive_neighbor_mem_index_neighborhood {c : Fin (polynomial_order_bound_1 r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (j : Fin t) :
    exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ index_neighborhood r t c := by
  simp [index_neighborhood, hc]

theorem generator_index_reconstruction {c : Fin (polynomial_order_bound_1 r t + 1)} (m : Fin (r + 1))
    (h : exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2 ∈ index_neighborhood r t c) :
    exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(neighborhood_eq_empty_iff c).2 hc] at h
  rcases diagonal_generator_formula h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := generator_indices_eq h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := generator_indices_eq h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def bounded_order_polynomial_family (c : Fin (polynomial_order_bound_1 r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k)
    (κ : Fin t → k) : Fin (polynomial_order_bound_1 r t + 1) → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k :=
  ∑ m, Pi.single (exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem coordinate_polynomial_homogeneous_succ (c : Fin (polynomial_order_bound_1 r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (polynomial_order_bound_1 r t + 1)) : (bounded_order_polynomial_family c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (polynomial_order_bound_1 r t + 1)) (p : MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [bounded_order_polynomial_family, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem off_diagonal_evaluation {L : Type} [Field L] [Algebra k L] {c : Fin (polynomial_order_bound_1 r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k)
    (κ : Fin t → k) {x : Fin (polynomial_order_bound_1 r t + 1) → L} (y : Fin (polynomial_order_bound_1 r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    logValue_1 (d + 1) (bounded_order_polynomial_family c d Q κ) (index_neighborhood r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2) -
          x (exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none) /
              x (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2 ∈ index_neighborhood r t c then
      x c / x (exists_geometric_bound_of_generators r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [generator_index_reconstruction m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ index_neighborhood r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [bounded_order_polynomial_family, log_value_sub, log_value_add, log_value_sum, log_value_single, hw, hcc,
    if_pos (center_mem_index_neighborhood hc), if_pos (positive_neighbor_mem_index_neighborhood hc _), map_mul, map_sum, map_pow,
    aeval_X, aeval_C, mul_one]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [show ∀ A B C D : L, A - B + C - D = (A - B) + (C - D) by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := hj j
    field_simp
    ring

end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
