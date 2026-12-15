import P.TorsionBound_M63091

namespace NumberFieldEmbeddings_1

open Finset ArithmeticAnalysis ind_102

private theorem computable_tower_exponent_bound :
    Computable fun p : ℕ × ℕ => exponent_bound_1 (tower_constants_binary_op p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable period_matrix_size_bound := by
    unfold period_matrix_size_bound
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => tower_constants_binary_op (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (wed_100 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold tower_constants_binary_op
    generalize period_matrix_size_bound = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => exponent_bound_1 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold exponent_bound_1
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem computable_double_range_sum {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    val_166.computable_list_sum_3 (val_166.map (by fun_prop) (val_166.computable_list_sum_3 (val_166.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_finite_constructions (he : Computable e) (hC : Computable₂ C) :
    Computable (torsion_iteration_bound e) ∧ Computable (index_count e C) := by
  obtain ⟨N, hN, lie_adjoint_matrix⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * matrix_dimension_bound_1 x.1 :=
    ⟨_, by unfold matrix_dimension_bound_1; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, exists_valuation_witnesses⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = integral_degree_bound_7 x.1 x.2 (N x) :=
    ⟨_, by unfold integral_degree_bound_7; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = galois_matrix_bound x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold galois_matrix_bound polynomial_level_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, eval_sum_smul_basis⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = alternating_expansion_bound (n x) :=
    ⟨_, by unfold alternating_expansion_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, antilinear_part_eq⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = integral_degree_bound_of_estimates e (n x) (s x * d x + 1) :=
    ⟨_, (NumberFieldPolynomials_6.computable_field_bound_of_components he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, map_partial_sum⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      val_166.computable_list_sum_3 (val_166.map (val_166.exists_preimage_of_polynomial_relation hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, weighted_idempotent_presentation⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = cardinality_bound x.1 (N x) :=
    ⟨_, Computable₂.comp (f := cardinality_bound) (computable_polynomial_complexity.comp computable_tower_exponent_bound) .fst hN, fun _ => rfl⟩
  refine ⟨val_166.mul (.const 2) (val_166.counting_profile_condition_factorial (computable_double_range_sum ?_)), computable_double_range_sum ?_⟩
  · simp only [← lie_adjoint_matrix, ← exists_valuation_witnesses, ← en, galois_matrix_bound_2, ← eval_sum_smul_basis, ← antilinear_part_eq]
    fun_prop
  · simp only [← lie_adjoint_matrix, ← exists_valuation_witnesses, ← en, galois_matrix_bound_1, alternating_expansion_integral_degree_bound, ← eval_sum_smul_basis, ← antilinear_part_eq, ← map_partial_sum, ← weighted_idempotent_presentation]
    fun_prop

attribute [local irreducible] Computable torsion_iteration_bound index_count in
theorem computable_torsion_bound (he : Computable e) (hC : Computable₂ C) : Computable₂ (torsionBound_1 e C) := by
  obtain ⟨hr, hB⟩ := computable_finite_constructions he hC
  have hz : Computable logarithmic_error_term := by
    unfold logarithmic_error_term polynomial_level_bound
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := val_166.exists_level_three_translate .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := val_166.add .fst k
  have a := val_166.counting_profile_condition_factorial (hz.comp (val_166.add t (hr.comp t)))
  have p := val_166.pow (val_166.mul a k) .fst
  have step : Computable fun G => ((pullback_blowup_step e C G)^[G + 1] (1, 1)).2 := val_166.snd (val_166.iterate (h := pullback_blowup_step e C)
    ((val_166.mul (val_166.mul k k) a).pair (val_166.mul (val_166.snd .snd) (val_166.add (val_166.add (hB.comp t) (val_166.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * torsion_growth_bound (x.1 + x.2)) (by unfold torsion_growth_bound; fun_prop)

end NumberFieldEmbeddings_1
