module

public import P.MaxEntryValuationLtInverseBound_M95262
import Q.ExistsFiniteBihomogeneousRelations_M15507

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5

open FiniteModularCombinatorics PolynomialEliminationData

variable {k D : ℕ}

private theorem sum_shift_disagreement (S : modular_matrix_space k → Prop) [DecidablePred S] {c : modular_matrix_space k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * modular_matrix_1 ℝ k ξ u) (g : modular_matrix_space k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * modular_matrix_1 ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem modular_matrix_count_bound (g : Fin D → modular_matrix_space k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, modular_matrix_1 ℝ k ξ (g p) ≤ D) (S : modular_matrix_space k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := exists_admissible_scale_index fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have finset_condition : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := sum_shift_disagreement S hc 0
    simp only [add_zero, ite_true, sum_const_zero, modular_matrix_symm _ (0 : modular_matrix_space k), modular_matrix_zero_1, mul_one] at this
    linarith
  have weight_difference_bound : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, modular_matrix_1 ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, modular_matrix_zero_1]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at weight_difference_bound
  simp only [sum_shift_disagreement S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left weight_difference_bound (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * finset_condition + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem modular_boundary_card_lower_bound (g : Fin D → modular_matrix_space k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, modular_matrix_1 ℝ k ξ (g p) ≤ D) (S : modular_matrix_space k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : modular_matrix_space k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := modular_matrix_count_bound g hg S
  have h_loc_11894 : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : modular_matrix_space k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have h_le_3987 : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [h_loc_11894, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast h_le_3987.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : modular_matrix_space k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have stable_subspace_of_commuting_span : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← h_le_3987]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D stable_subspace_of_commuting_span]

theorem cut_bound_of_generators (hD : 0 < D) {g : Fin D → Fin k → joint_observable_filtration}
    (hg : ∀ (S : (Fin k → joint_observable_filtration) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → joint_observable_filtration) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → joint_observable_filtration) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → joint_observable_filtration) (hu : S u) : S v := by
  classical
  by_contra wed_100
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem exists_generators_with_cut_bound (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → joint_observable_filtration, Submodule.span joint_observable_filtration (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → joint_observable_filtration) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → joint_observable_filtration) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := exists_finite_bihomogeneous_relations (k := a * a) a le_rfl
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := fun S [DecidablePred S] => modular_boundary_card_lower_bound g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩
  refine cut_bound_of_generators (by positivity) parabolic_lie_automorphism_exp_of_nilpotent_ad (· ∈ Submodule.span joint_observable_filtration (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5
