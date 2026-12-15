module
public import P.LocalMeanSquareMono_M26352
public import P.GradedWittDyadicSumBound_M11369

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1}

theorem witt_action_sum_bound (b : SubobjectRealization M T) (G : GradedWittAction M) {P : ℕ} (hP : P.Prime) (h_loc_14065 : T.matrix_measure_condition P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.Bounded_1 x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have h_loc_14323 : T.o ∈ T.L Unit := by
    have := T.mem_valuation_subring_of_is_integral_2 Unit
    rwa [Closed_1.pow_unit_1] at this
  have h_loc_4813 : T.o ∈ T.C Unit := T.matrix_card_le Unit h_loc_14323
  have hxC : x ∈ T.C Unit := T.matrix_card_le Unit hx
  have four_mul_sq_le_size : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) x ∈ T.L Unit := Closed_1.transform_mem_of_mem _ hx
  have hon : T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) x := by
    have h1 : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) x :=
      (Closed_1.transform_le_transform_iff (-φ) (T.iterate_mem_ratio_closure _ _ h_loc_4813) hxC).2 hxb.1
    rwa [← Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813, neg_add_cancel, Closed_1.zero_stage_eq_self h_loc_4813] at h1
  have h_loc_10796 : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) x ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(2 ^ (K + 1))) T.o := by
    have h2 : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) x ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) :=
      (Closed_1.transform_le_transform_iff (-φ) hxC (T.iterate_mem_ratio_closure _ _ h_loc_4813)).2 hxb.2
    rw [← Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813] at h2
    exact h2.trans (Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813)
  have h_loc_22284 : T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(2 ^ (K + 1))) T.o := by
    have h3 := Closed_1.span_power_bound_antitone_1 (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) h_loc_4813
    rwa [Closed_1.zero_stage_eq_self h_loc_4813] at h3
  have key : ∀ j : ℕ, T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib (v₀ + P * j))) x ≤
      T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib (v₁ + P * j))) x +
        local_component_lifting b (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        local_component_lifting b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (lifting_weight_le_relative_weight b hE four_mul_sq_le_size hon h_loc_10796 G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (lifting_weight_le_relative_weight b hE four_mul_sq_le_size hon h_loc_10796 G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := Closed_1.relative_weight_shift (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := Closed_1.relative_weight_shift (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.fiber_rank_eq] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := graded_witt_dyadic_sum_bound b hP h_loc_14065 hE four_mul_sq_le_size hon h_loc_10796 G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := graded_witt_dyadic_sum_bound b hP h_loc_14065 hE h_loc_14323 le_rfl h_loc_22284 G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end com_125.Field.NumberFieldPrimeSets
