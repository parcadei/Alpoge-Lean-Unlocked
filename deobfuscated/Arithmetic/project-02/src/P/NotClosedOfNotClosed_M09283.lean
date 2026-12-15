import P.ModelLiftingPrinciples_M96740

noncomputable section

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

variable {k d : ℕ}

private lemma column_unique {R : OrderedRootData d} {u : Num_100 k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : prime_window_condition_2 R u L a col) (h' : prime_window_condition_2 R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, prime_window_condition_2 R u L a c → prime_window_condition_2 R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma closed_empty {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : finite_norm_bound_2)
    (v : V) : Closed_1 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show card_le_of_derivative_lower_bound (∅ : Finset (Fin (d + 2))) = 1 by simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent], one_pow]
  exact (hw d V ε v).2.2.1

private lemma closed_univ_of_closed_vertex {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : finite_norm_bound_2) (hε : edge_family_condition ε) {v : V} (wed_100 : Closed_1 ε .univ v) (x : V) : Closed_1 ε .univ x := by
  obtain ⟨n, hn, h1⟩ := wed_100
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := card_le_of_derivative_lower_bound (Finset.univ : Finset (Fin (d + 2)))
  have h_loc_13220 : paired_branch_step ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, h_loc_13220, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma component_count_positive {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < selected_edge_count ε S := by
  have : Finite (Quot fun v w => paired_branch_step ε v (card_le_of_derivative_lower_bound S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => paired_branch_step ε v (card_le_of_derivative_lower_bound S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma not_closed_of_not_closed (group_bound_data : CarryLiftHypotheses) (Q : NormalLevelSubgroup k (d + 2)) (w : Num_100 k (d + 2)) (v : Fin k) :
    ¬Closed_1 (Q.ε w) .univ v := by
  intro wed_100
  have h_loc_10373 := (Q.edges w).1
  have szp_100 := closed_univ_of_closed_vertex group_bound_data.translation_bound_of_steps h_loc_10373 wed_100
  have hf := (group_bound_data.system_condition d (Fin k) (Q.ε w) .univ h_loc_10373.1).2 szp_100
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := component_count_positive (Q.ε w) .univ
  have hk := Q.prime_matrix_condition_of_siegel_geometry
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem auxiliary_estimate_holds : auxiliary_estimate_1 := by
  intro group_bound_data polynomial_finset_spec separated k d Q u L a β v hu h_loc_11894 hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : Num_100 k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    prime_window_condition_2 Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, Closed_1 (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + selected_edge_count (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ fg_adjoin_and_is_transcendence_basis {i | col i = t}, ∃ n : ℕ, paired_branch_step (Q.ε w) x g = paired_branch_step (Q.ε w) x (card_le_of_derivative_lower_bound {i | col i = t} ^ n)
  by_contra h_loc_9509
  rw [Filter.not_eventually] at h_loc_9509
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine h_loc_9509.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases group_bound_data.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (not_closed_of_not_closed group_bound_data Q w v) with
      ⟨n, t, h⟩ | ⟨i, nonvanishing_on_closed_ball_of_frequently, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, nonvanishing_on_closed_ball_of_frequently, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have szp_100 : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 szp_100)).exists
    exact hs t ht hB
  obtain ⟨t, h_le_2284, h_exists_106⟩ := h2
  obtain ⟨hnorm, O, hO, h_arg_7625⟩ := polynomial_finset_spec k d Q (u 0) L a β h_loc_11894
  obtain ⟨s, ⟨w, col, hw, hcol, nonvanishing_on_closed_ball_of_frequently, hcard, -⟩, h_loc_7349⟩ := (h_exists_106.and_eventually (hu hO)).exists
  obtain ⟨col', h_loc_11338, h_gt_5⟩ := h_arg_7625 w (by rw [hw]; exact h_loc_7349)
  obtain rfl := column_unique h_loc_11894.1 hcol h_loc_11338
  refine hcusp ⟨β t, selected_edge_count (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (h_gt_5 t h_le_2284).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu h_loc_11894 h_le_2284 hb
      (h_exists_106.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have h_loc_16547 : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((h_gt_5 t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact nonvanishing_on_closed_ball_of_frequently j h_loc_16547 x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact closed_empty group_bound_data.translation_bound_of_steps x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (h_gt_5 t h_le_2284).1]
    omega

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
