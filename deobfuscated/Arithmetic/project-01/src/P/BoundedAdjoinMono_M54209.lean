import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace polynomial_degree_of_elimination_conditions

theorem boa_100 (exists_bihomogeneous_coordinates : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c' a := fun j hj =>
  (exists_bihomogeneous_coordinates p K n η S w).1 (by gcongr) (ha j hj)

theorem split_index_representation_bound (exists_bihomogeneous_coordinates : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : SplitIndexSystem s r φ)
    (z : WeightedLevelRepresentation s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, bounded_adjoin_representation p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : bounded_adjoin_representation p K n w g (P.valuation_comparison_of_linear_forms z j l a) := by
  have hint := (exists_bihomogeneous_coordinates p K n η S w).2.2.2.2.1
  have h0 : bounded_adjoin_representation p K n w g (0 : WittVector p S) :=
    boa_100 exists_bihomogeneous_coordinates (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : bounded_adjoin_representation p K n w g (1 : WittVector p S) :=
    boa_100 exists_bihomogeneous_coordinates (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end polynomial_degree_of_elimination_conditions

theorem polynomial_degree_bound_holds_2 : polynomial_degree_of_elimination_conditions := by
  intro exists_bihomogeneous_coordinates normal valuation_mono weight h_arg_10663 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    h_le_2504 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.indexed_block_matrix z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_le_2504 hI ?_
  · have hrel : witt_coordinate_span_1 p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (witt_vector_mv_polynomial_eval p K z.x (ρ i.1))
          fun a => ∑ l, witt_vector_mv_polynomial_eval p K z.x (pderiv l (ρ i.1)) * P.indexed_block_matrix z s l a) ≤ witt_coordinate_span p m k ρ z := by
      have h := h_arg_10663 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (witt_constraint_polynomials (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold witt_coordinate_span
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [witt_constraint_polynomials, witt_vector_mv_polynomial_eval, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, witt_constraint_polynomials, SplitIndexSystem.indexed_block_matrix, SplitIndexSystem.valuation_comparison_of_linear_forms,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.witt_auxiliary_polynomial_of_char_p.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact valuation_mono p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.vanishes_iff_valuation_lt_one
  · intro l
    have hx : bounded_adjoin_representation p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨polynomial_degree_of_elimination_conditions.boa_100 exists_bihomogeneous_coordinates hle hx, fun a => ?_⟩
    have h := (exists_bihomogeneous_coordinates p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (polynomial_degree_of_elimination_conditions.split_index_representation_bound exists_bihomogeneous_coordinates P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show bounded_adjoin_representation p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.valuation_comparison_of_linear_forms z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.witt_jacobian_condition
    exact ⟨polynomial_degree_of_elimination_conditions.boa_100 exists_bihomogeneous_coordinates hle h1, a', ha', polynomial_degree_of_elimination_conditions.boa_100 exists_bihomogeneous_coordinates hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.deg_101.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end w_arith.FixedDegree_1
