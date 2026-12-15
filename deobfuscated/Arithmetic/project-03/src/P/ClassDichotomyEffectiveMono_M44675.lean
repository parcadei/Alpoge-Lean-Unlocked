import P.SkolemPositivityCriterion_M16422

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem class_dichotomy_effective_mono {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : ClassDichotomyEffective_1 P) : ClassDichotomyEffective_1 P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem stable_or_oscillating_of_degree_zero {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : dominantDegree_1 β Q = 0) : IsStableClass_1 β Q ∨ IsOscillatingClass_1 β Q := by
  by_cases hL : ∃ m, dominantLead_1 β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have exists_weighted_homogeneous_monic_relation : ∀ i ∈ dominantIndices_1 β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ dominantDegree_1 β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have shear_error_le_max : dominantPart_1 β Q x m = dominantLead_1 β Q m := by
      unfold dominantPart_1 dominantLead_1
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, exists_weighted_homogeneous_monic_relation i hi]
      simp
    rw [shear_error_le_max]
    exact hL m

theorem effective_polynomial_criterion (h_loc_10636 : skolem_positivity_property) (h_le_2249 : skolem_root_condition)
    (h_arg_13997 : skolem_positivity_condition_6) (hRoot : skolem_sequence_condition_2) (h_loc_6447 : skolem_growth_condition)
    (h_arg_4221 : skolem_sign_condition) (h_loc_24298 : SignThresholdEffective_1)
    (h_arg_12538 : skolem_positivity_condition) (h_loc_11430 : skolem_positivity_condition_1) (h_arg_3205 : skolem_dominance_condition)
    (h_loc_14658 : skolem_eventual_positivity) (h_arg_9445 : skolem_positivity_criterion_1)
    (listHeight_1 : skolem_threshold_condition) :
    ClassFormExists_1 ∧ ClassFormCount_1 ∧ SignThresholdEffective_1 ∧ PositivityStableOrOscillating_1 ∧
      PositivitySimpleDominant_1 ∧ PositivityTame_1 ∧ PositivityOrderFive_1 := by
  have h_loc_13888 : skolem_positivity_criterion_3 := h_arg_13997 h_loc_10636 h_le_2249
  have h_loc_10044 : skolem_sign_condition_1 := h_arg_4221 h_loc_13888 hRoot h_loc_6447
  have hT : ClassDichotomyEffective_1 fun _ β Q => IsTameClass_1 β Q := h_loc_14658 h_loc_10044 h_arg_12538 h_loc_11430 h_arg_3205
  have special_linear : ClassDichotomyEffective_1 fun _ β Q => IsStableClass_1 β Q ∨ IsOscillatingClass_1 β Q :=
    class_dichotomy_effective_mono (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have h_loc_22387 : ClassDichotomyEffective_1 fun _ β Q => dominantDegree_1 β Q = 0 :=
    class_dichotomy_effective_mono (fun _ _ _ h => stable_or_oscillating_of_degree_zero h) special_linear
  refine ⟨?_, ?_, h_loc_24298, ⟨special_linear, h_arg_9445 _ special_linear⟩, h_arg_9445 _ h_loc_22387, ⟨hT, h_arg_9445 _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := h_le_2249 k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (h_loc_13888 k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (h_arg_9445 _ hT).1
    obtain ⟨g, hg, mem_bot_of_is_algebraic⟩ := (h_arg_9445 _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have nonvanishing_on_closed_ball_of_frequently : ClassesSatisfy_1 (fun _ β Q => IsTameClass_1 β Q) a.length (listRecurrence_1 a init) := by
      intro r hr s β Q complex_function_pairing _
      right; right; left
      have hc := (h_loc_13888 _ _ _ _ (listHeight_1 a init hl) r hr s β Q complex_function_pairing).1
      have hsub : dominantCount_1 β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold dominantCount_1 dominantIndices_1
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl nonvanishing_on_closed_ball_of_frequently, mem_bot_of_is_algebraic a init hl nonvanishing_on_closed_ball_of_frequently⟩

end w_arith.Roth_1.Positivity_1
