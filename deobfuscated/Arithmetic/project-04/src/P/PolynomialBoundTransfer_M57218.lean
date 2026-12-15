import P.ExistsIntegralPolynomialRelation_M22223
import P.ExistsUniformTraceBound_M18476
import P.ValuationSubringEqTopOfDimZero_M62411

namespace w_arith.ArithmeticExtensions_1

open MvPolynomial NumberField Height Module V.EffectiveForm_1 HeightTransfer_1

theorem polynomial_bound_transfer (two : archimedean_log_sum_bound) {G G₁ G' : ℕ → ℕ} (hG : Num_100 G) (hL : Lift G₁ G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G)
    (exists_supported_symplectic_reduction : polynomial_relation_condition_1 G G₁) (height_bound_of_error_estimate : valuation_condition_on_number_fields_1 G) : log_height_bound_in_terms_of_discriminant G' := by
  intro g M E ρ hM hE fin exi_138 F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := exists_supported_symplectic_reduction (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.apply_le_iterate_succ (i := 1) (hL.1.add_two_le_majorant_1 _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.le_iterate_of_growth i s
  have hz : X.x ∈ eq_zero_of_infinite_zeros_fwd_diff E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 X.reconstruction_field s _ X.x X.T P rfl hX
      (effective_form_bound_mono (by omega) (hE P hP)) h
    exact free ⟨H, H₀, effective_form_bound_mono (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, ContainsSpecialLinear_1 X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.valuation_subring_eq_top_of_dim_zero n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := geodesic_functional_estimate X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨complex_coordinate_relation_1.period_jacobian_relation h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.mat_101 (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        special_linear_of_regular_product X exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := exi_138 X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (height_bound_of_error_estimate (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.lev_100 (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, bounded_of_variable_or_constant⟩, fun i => effective_form_bound_mono one (degree_coeff_bound_variable i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).weighted_frame_of_homogeneous_eval) F y sp).resolve_left
    fun h => free (exceptional_mono_1 (hG.up (hG.apply_le_iterate_succ le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.apply_le_iterate_succ (hG.lev_100 le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.lev_100 hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (one_le_one_add_log_discr_1 F))
  rw [show count_1 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count_1]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end w_arith.ArithmeticExtensions_1
