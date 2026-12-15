import P.QuadraticGrowthSequence_M47429

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module Height w_arith.V.EffectiveForm_1
open Fintype (card)

namespace arithmetic_polynomial_reduction

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem one_add_sum_pos_and_ge (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem genus_bound_pos (a k : ℕ) : 0 < submodule_dimension_bound_of_span a k := by unfold submodule_dimension_bound_of_span; positivity

theorem genus_bound_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold Bounded_1 at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem sq_le_polynomial_size_bound (a β : ℕ) : a ^ 2 ≤ polynomial_size_bound_4 a β := by
  unfold polynomial_size_bound_4
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem polynomial_size_bound_pos (a β : ℕ) : 0 < polynomial_size_bound_4 a β := by
  unfold polynomial_size_bound_4
  positivity

theorem polynomial_size_bound_le_quadratic_growth (hM : matrix_independence_hypothesis) (a β : ℕ) : polynomial_size_bound_4 a β ≤ quadratic_growth_sequence a β := by
  unfold quadratic_growth_sequence
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem depth_pos_1 (hM : matrix_independence_hypothesis) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (genus_bound_pos _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem genus_bound_le_depth (hM : matrix_independence_hypothesis) (a β : ℕ) : submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 3 ≤ depth a β := by
  unfold depth
  exact (genus_bound_mono _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem depth_power_mul_growth_le_bound (hM : matrix_independence_hypothesis) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * quadratic_growth_sequence a β ≤ coefficient_degree_bound_1 a β := by
  unfold coefficient_degree_bound_1
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (depth_pos_1 hM a β) (by omega))

theorem square_le_polynomial_bound (hM : matrix_independence_hypothesis) (a β : ℕ) : a ^ 2 ≤ coefficient_degree_bound_1 a β :=
  ((sq_le_polynomial_size_bound a β).trans (polynomial_size_bound_le_quadratic_growth hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (depth_pos_1 hM a β)))

end arithmetic_polynomial_reduction

open arithmetic_polynomial_reduction in
theorem minimal_polynomial_theorem : arithmetic_polynomial_reduction := by
  unfold arithmetic_polynomial_reduction
  intro hMin _ h_arg_3723 hM h_arg_11011 h_loc_9909
  unfold exceptional_or_directional_valuation_estimate
  intro F σ _ _ _ _ a β r R x V hP blo_104
  generalize h_loc_2352 : ∑ i, logHeight₁ (x (.inl i)) = J at blo_104 ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold polynomial_coordinate_lift_1 at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_loc_3728 : a ^ 2 ≤ quadratic_growth_sequence a β := (sq_le_polynomial_size_bound a β).trans (polynomial_size_bound_le_quadratic_growth hM a β)
  have hpos : 0 < quadratic_growth_sequence a β := (polynomial_size_bound_pos a β).trans_le (polynomial_size_bound_le_quadratic_growth hM a β)
  have hE := depth_power_mul_growth_le_bound (β := β) hM hτ
  obtain ⟨h_loc_21800, hs0, h_le_6357⟩ := h_arg_3723.2
  have h0 := h_le_6357 (quadratic_growth_sequence a β) (quadratic_growth_sequence a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * quadratic_growth_sequence a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (polynomial_size_bounds_mono_2 hE)) blo_104)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, h_lt_575⟩ :=
    h_arg_11011 h_loc_21800 (quadratic_growth_sequence a β) 2 (quadratic_growth_sequence a β) (depth a β) J (σ × Fin (finrank ℚ F)) (rational_basis_coordinate x)
      (by rw [hs0, zero_add]; exact hτ.trans h_loc_3728) (genus_bound_le_depth hM a β) h0
  have hme_102 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (rational_basis_coordinate x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have stable_subspace_of_commuting_span := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [AbcStatement_1.ht, finrank_self, Nat.cast_one, div_one] at stable_subspace_of_commuting_span
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at stable_subspace_of_commuting_span
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      h_loc_2352 ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ blo_104
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (coefficient_degree_bound_1 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ coefficient_degree_bound_1 a β := square_le_polynomial_bound hM a β
          _ ≤ size (coefficient_degree_bound_1 a β) := one_add_sum_pos_and_ge _
          _ ≤ 2 ^ size (coefficient_degree_bound_1 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases h_loc_9909 F σ a β X' L' r J R x V 𝒢' c hP h_lt_575 hme_102 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine exceptional_mono_1 (Nat.pow_le_pow_right (by norm_num) (polynomial_size_bounds_mono_2 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * quadratic_growth_sequence a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * quadratic_growth_sequence a β := by ring
      _ ≤ coefficient_degree_bound_1 a β := hE
  · exact Or.inr hx

end w_arith.V.number_field_polynomial_2
