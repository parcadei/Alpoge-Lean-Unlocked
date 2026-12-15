module
public import P.DegreeGrowthCondition_M60167
public import P.PolynomialConsequenceOfRelations_M87580

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

private theorem common_level_pos {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < combined_polynomial_bound_3 L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem dvd_of_common_level {L L' : ℕ → ℕ} {g M : ℕ}
    (h : combined_polynomial_bound_3 L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have h_le_2234 : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans h_le_2234, (Nat.dvd_lcm_right _ _).trans h_le_2234⟩

theorem polynomial_coordinate_index_bound : polynomial_complexity_condition_1 := by
  intro h_arg_4887 hprime h_loc_11411 h_le_3177 L L' hB hS g
  obtain ⟨hdesc, h_arg_6268⟩ := uniform_matrix_bound_of_local_bounds polynomial_elimination_criterion_2
    polynomial_relation_lemma polynomial_relation_condition_holds_7 polynomial_level_condition_holds
    uniform_level_condition_holds level_polynomial_bound
    (fun g M => bounded_polynomial_condition_holds (g := g) (M := M)) level_polynomial_condition_holds
    finite_fourier_identity (fun g M => polynomial_level_condition_holds_1 (g := g) (M := M))
    polynomial_family_hypothesis_holds matrix_bound_of_level_pos level_polynomial_criterion
  refine ⟨common_level_pos (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact chart_polynomial_condition_holds M hM
  obtain ⟨h_loc_17252, h4, h_loc_13903, h_le_8710⟩ := dvd_of_common_level hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_loc_17252
  exact polynomial_factor_condition_holds polynomial_support_condition_holds_1 hprime h_loc_11411
    polynomial_presentation_estimate polynomial_coefficient_condition_holds_9 g M hM hg h2 h_loc_17252
    (h_arg_4887 polynomial_degree_condition_holds_4 theta_polynomial_condition_holds h_le_3177 complex_arithmetic_bound g M hM h4
      ((hB g).2 M hM h_loc_13903) ((hS g).2 M hM h_le_8710)
      (polynomial_system_lemma complex_polynomial_criterion g M hM (hdesc g M)
        (h_arg_6268 g M hM)))

end w_arith.AbelianHeights_1
