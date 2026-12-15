module

public import P.SequenceBound_M61491
public import P.HeightMulLe_M31838
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Real AbcStatement_1 Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1

private lemma exists_eval_ne_zero_on_grid {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (exists_weighted_homogeneous_monic_relation : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans exists_weighted_homogeneous_monic_relation)) hs

private lemma exists_finset_avoiding {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
    (hT : ((n + M : ℕ) : ℕ∞) < T.encard) :
    ∃ s : Finset K, n + 1 ≤ s.card ∧ ∀ x ∈ s, x ∈ T ∧ ∀ a, x ≠ e a := by
  classical
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe (k := n + M + 1) hU).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hU
  have hu : u.card = n + M + 1 := by exact_mod_cast hU
  have hsub : (u.filter fun x ↦ ¬ ∀ a, x ≠ e a) ⊆ Finset.univ.image e := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    push Not at hx
    obtain ⟨a, rfl⟩ := hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  have eva_108 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem multivariate_intermediate_field_property : intermediate_field_height_condition_12 := by
  intro h_loc_6968 h_mem_1894 M d t n C hF K _ _ e e' T hd he lie_bracket_eq_zero_of_ne hT
  obtain ⟨G, hne_106, h_le_8386, h_arg_2169⟩ := hF K hd e he
  obtain ⟨s, hs, h_loc_23778⟩ := exists_finset_avoiding e T hT
  obtain ⟨x, hxs, h_ne_zero_1114⟩ := exists_eval_ne_zero_on_grid G hne_106 h_le_8386 s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (h_loc_23778 _ (hxs i)).2
  obtain ⟨h_loc_18314, h_loc_7363⟩ := h_loc_6968 K M _ e e' x he lie_bracket_eq_zero_of_ne hxe
  have h_loc_3471 := h_arg_2169 x hxe h_ne_zero_1114
  have hb := h_mem_1894 K M e he
  have hb' := h_mem_1894 K M e' lie_bracket_eq_zero_of_ne
  rw [Finset.sum_sub_distrib] at h_loc_18314
  have blo_104 : 0 ≤ finite_tuple_height e := Finset.sum_nonneg fun a _ ↦ ht_nonneg_of_number_field (e a)
  have hJ' : 0 ≤ finite_tuple_height e' := Finset.sum_nonneg fun a _ ↦ ht_nonneg_of_number_field (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have h_le_2598 : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD exists_normalized_moment_derivative
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have exc_101 : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have congruent_one_pow : ε ≤ 1 := by
    rw [hε, div_le_one exc_101]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := finite_tuple_height e + finite_tuple_height e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (exists_large_parameter_threshold e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left h_loc_7363 hε0
    have h_loc_11264 : ε * finite_tuple_height e ≤ finite_tuple_height e := mul_le_of_le_one_left blo_104 congruent_one_pow
    have h_loc_17268 : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have matrix_comparison_of_local_data : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have h_loc_21451 : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ matrix_comparison_of_local_data.ne']
  have eva_108 : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le eva_108 (hsum.trans_eq h_loc_21451.symm)
  refine ⟨x i, (h_loc_23778 _ (hxs i)).1, hxe i, ?_⟩
  have h_le_8451 : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have h_le_3745 : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ matrix_comparison_of_local_data]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_le_8451]
    linarith
  push_cast
  linarith

end Corollaries_1.ArithmeticHeights_1
