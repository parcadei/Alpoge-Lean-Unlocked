module

public import P.FieldRangeLeOfRatiosGenerate_M08430

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L}

theorem prime_matrix_mem_ideal : (ProjectiveKobayashiChain.o : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X) ∈ tower_subset (h.eval_sum_elim_eq_algebra_map_mul p) := by
  refine ⟨(h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.map_origin_eq_zero, (ProjectiveKobayashiChain.o : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X).pt.2, 0, ?_⟩
  have e : (ProjectiveKobayashiChain.o : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X).pt.1 = (h.eval_sum_elim_eq_algebra_map_mul p).T.o := by
    show (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.o.pow Unit = (h.eval_sum_elim_eq_algebra_map_mul p).T.o
    exact Closed_1.pow_unit_1 _
  have hm : (h.eval_sum_elim_eq_algebra_map_mul p).T.o ∈ (h.eval_sum_elim_eq_algebra_map_mul p).T.L Unit := e ▸ (ProjectiveKobayashiChain.o : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X).pt.2
  have hz := Closed_1.zero_stage_eq_self ((h.eval_sum_elim_eq_algebra_map_mul p).T.matrix_card_le _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem RationalShadowApproximation.minor_block_membership_bound {SmallRangeSequence : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (h_loc_5708 : ∀ z ∈ SmallRangeSequence, admissible_field_set z ∧ filtration_condition_1 z ∧ isi_100 z ≤ r' ∧ ∃ I : Finset prime_measure_index, uniform_number_field_property_2 I ∧ supported_on_variables I z)
    {k : ℕ} {Λ : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X}
    (hΛ : Λ ∈ (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).reachable_vertex_lift SmallRangeSequence ProjectiveKobayashiChain.o k) :
    ∃ s : RationalShadowApproximation h p, s.field_range_le_of_ratios_generate = Λ ∧ s.bounded_complexity_polynomial_locus.length ≤ k ∧ s.sum_nat_abs_coeff_le ≤ k * r' ∧ ∀ z ∈ s.bounded_complexity_polynomial_locus, z ∈ SmallRangeSequence := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = ProjectiveKobayashiChain.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [RationalShadowApproximation.sum_nat_abs_coeff_le], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, h_le_8549⟩ := h_loc_5708 z hz
      refine ⟨⟨s.bounded_complexity_polynomial_locus ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.integral_mul_sum_sub_pow_eq_zero w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.nonproportional_of_distinct_unit_residues w hw
        · rw [List.mem_singleton.1 hw]
          exact h_le_8549
      · show (s.bounded_complexity_polynomial_locus ++ [z]).foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) ProjectiveKobayashiChain.o = difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) (s.bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) ProjectiveKobayashiChain.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.bounded_complexity_polynomial_locus ++ [z]).map isi_100).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h_loc_24669 : (s.bounded_complexity_polynomial_locus.map isi_100).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end ExtendedRiemannHypothesis_1.Sub_100
