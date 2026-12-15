import P.LocalizedIndicatorWeightSubEq_M02111

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem absolute_value_condition_holds_3 : absolute_value_bound_of_uniform_height_bound := by
  intro pl V cg lm d
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨2 * A, by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 ⟨κ, hκ, h_arg_6368, h_loc_15533⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_arg_6368 ∅
  have hn : 0 ≤ ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l := Finset.sum_nonneg fun l _ => (P.coordinate_bound_pos_and_attained l).le
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ l)) → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c w).det ≠ 0) ∧
          ∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b (homogeneous_elimination_estimate n₀ n₁) (aeval_preserves_congruence e c) (ν l) := fun l => by
    by_cases hl : l ∈ S
    · obtain ⟨v, t, wed_100, ht, ev, h_loc_19040⟩ := h_loc_15533 l (hS l hl).1
      obtain ⟨c₀, h⟩ := lm F K n C X s N g (ν l) b l _ e v t (κ l) hex_100 hgen hg (fun w => elimination_indices_mem h₀ h₁)
        (by simp [homogeneous_elimination_estimate]) (hS l hl).1 (hS l hl).2 log_height_rat_cast_le_1 wed_100 ht (hκ l) ev h_loc_19040
      exact ⟨c₀, fun _ => h⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose c₀ hc₀ using h1
  have h2 : ∀ k : Fin g, ∃ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c w i j)) ≤ 2 * A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1)) ∧
      ∀ l ∈ S, ν l = k → ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ i j, l (c w i j - c₀ l w i j) < Real.exp (-κ l) := fun k => by
    choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) (S.filter fun l => ν l = k)
      (fun l x => c₀ l w x.1 x.2) κ fun l hl => ⟨hκ l, fun x => (hc₀ l (Finset.mem_filter.1 hl).1).1 w _ _⟩
    have h_loc_12379 : ∀ w, ht (fun x => up (z w x)) ≤ 2 * A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) := fun w => by
      have mixed_anticommutator_eq_scaled_delta := h_arg_6368 (S.filter fun l => ν l = k)
      have y2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => ν l = k) S)
        fun l _ _ => (P.coordinate_bound_pos_and_attained l).le
      refine (hz' w).trans ?_
      rw [Finset.sum_add_distrib, mul_comm 2 A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    by_cases hk : ∃ l ∈ S, ν l = k
    · obtain ⟨l₀, hl₀, hk⟩ := hk
      have h3 : ∀ l ∈ S, ν l = k → ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ i j,
          l (Matrix.of (fun i j => z w (i, j)) i j - c₀ l w i j) < Real.exp (-κ l) :=
        fun l hl hk w _ i j => hz w l (Finset.mem_filter.2 ⟨hl, hk⟩) (i, j)
      exact ⟨fun w => .of fun i j => z w (i, j), fun w hw => ⟨((hc₀ l₀ hl₀).2 _ (h3 l₀ hl₀ hk)).1 w hw, fun i =>
        (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_loc_12379 w)⟩, h3⟩
    · exact ⟨fun _ => 1, fun w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_loc_12379 w)⟩, fun l hl h => (hk ⟨l, hl, h⟩).elim⟩
  choose c hc hc' using h2
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ 2 * A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) sum_sq_norm_inner_matrix_mul_vec_eq fun l _ =>
      ⟨(P.coordinate_bound_pos_and_attained l).le, fun _ => (P.valuation_prime_and_root_lt_one l).le.trans (Real.one_le_exp (P.coordinate_bound_pos_and_attained l).le)⟩
    have h_loc_12379 : ht (fun x => up (z x)) ≤ 2 * A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_comm 2 A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have mixed_anticommutator_eq_scaled_delta := hz l hl ()
      rw [← P.size] at mixed_anticommutator_eq_scaled_delta
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_le_4472 := l.add_le (z ()) (P.π l - z ())
      have distinguished_value_2 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right mixed_anticommutator_eq_scaled_delta.le] at y2
      rw [add_sub_cancel, distinguished_value_2] at h_le_4472
      exact le_antisymm y2 ((le_max_iff.1 h_le_4472).resolve_right mixed_anticommutator_eq_scaled_delta.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_loc_12379, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.localized_indicator_weight_sub_eq l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_loc_12379, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  refine ⟨c, q, hq, hq', hc, fun l hl => ⟨hq'' l hl, fun v wed_100 => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.valuation_compatibility_16 base_field v (nat_cast_le_one_of_nonarchimedean_1 wed_100.1)
  refine cg F K n C P X s r N g (ν l) n₀ n₁ b u η _ q v β l hex_100 hmo (by omega) hodd wed_100 hβ hq
    (hq'' l hl ▸ P.valuation_prime_and_root_lt_one l) (fun w hw j γ hγ => ?_) (((hc₀ l hl).2 _ (hc' _ l hl rfl)).2 v β wed_100 hβ)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, hγ, log_height_rat_cast_le_1 w hw i γ hγ]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
