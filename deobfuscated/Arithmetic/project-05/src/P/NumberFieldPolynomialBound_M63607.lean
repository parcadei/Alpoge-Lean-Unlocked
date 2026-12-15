module
public import P.PolynomialDegreeGrowthBound_M43542
public import P.AdditionLawSubstitutionBound_M20199

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module w_arith.V.EffectiveForm_1

theorem number_field_polynomial_bound_97 : arithmetic_polynomial_condition_62 := by
  intro Γ Γ' blo_104 hL g k _ _ θ r ι ι' _ ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hlo_122 h_loc_23921 K _ _ o ζ hgen σ hσ log_height_le_of_size_bound F E _ _ _ _ _ _ _ _ N
  have hΓ : Num_100 Γ := blo_104.1
  have hr : r + 1 ≤ g := hlo_122.2.2.2.1
  set d := finrank ℚ F with h_arg_11332
  set polynomial_ideal_point_set_condition := (discr F).natAbs with h_arg_8737
  have hd : d ≤ polynomial_ideal_point_set_condition := finrank_le_nat_abs_discr F
  have h_exists_127 : 1 ≤ polynomial_ideal_point_set_condition := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := addition_law_substitution_bound hΓ G σ (a := Γ g) (hr.trans (hΓ.le_iterate_of_growth 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * polynomial_ideal_point_set_condition) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP h_loc_9292 hN => ?_⟩
  · set b := g + N + polynomial_ideal_point_set_condition
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.apply_le_iterate_succ hg
    have hlo_156 : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.iterate_le_iterate_add_1 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.thousand_le_majorant b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.mat_101 h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have h_loc_11898 : Γ g * N ≤ Γ^[2] b := hΓ.mat_101 h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.pow_le_span_bounded_monomials h3 h_loc_11898
    have h3D : 3 * polynomial_ideal_point_set_condition ≤ Γ^[3] b := hΓ.mat_101 h3 (hΓ.up (show polynomial_ideal_point_set_condition ≤ Γ^[0] b by show polynomial_ideal_point_set_condition ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.apply_le_iterate_succ (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * polynomial_ideal_point_set_condition) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.pow_le_span_bounded_monomials h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * polynomial_ideal_point_set_condition) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.mat_101 (hΓ.up hp1 (by norm_num)) hp2
    have h_loc_16078 : Γ g * d + 3 ^ (Γ g * N) * (3 * polynomial_ideal_point_set_condition) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.lev_100 (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.iterate_le_iterate_add_1 9 h_loc_16078
    have ten_101 : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * polynomial_ideal_point_set_condition) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.pow_le_span_bounded_monomials hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (blo_104.lift (i := 0)).le (hΓ.mat_101 (hΓ.up hlo_156 (by norm_num)) ten_101) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, h_loc_111, exists_weighted_homogeneous_monic_relation, h_loc_19600⟩ :=
      hL g k θ r ι ι' ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hlo_122 h_loc_23921 K o ζ hgen σ hσ log_height_le_of_size_bound F E z P hP h_loc_9292
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ h_loc_111 ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation
    · refine mul_height_le_of_log_height_le y h_exists_127 (x := Γ g * ω.filtered_finite_place_log_norm_sum z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (polynomial_ideal_point_set_condition : ℝ) := by
          rw [h_arg_8737, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [faltings_coset_bound, h2] using h_loc_19600

end Corollaries_1.LogCotangent_1
