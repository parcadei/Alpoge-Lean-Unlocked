import P.SubspaceDegree_M87475
import P.ValuationSubringEqTopOfDimZero_M62411
import P.PowerGrowthEstimate_M87602

namespace w_arith.Brody_1

open MvPolynomial NumberField Height Module V.EffectiveForm_1 HeightTransfer_1

def ContainsSpecialLinear_1 (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → EquivariantResidueModel M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M), g ≤ s → Data_1 s B e ![] →
    X.Pol_100 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.residue_model_polynomial_vector_condition B a 0 X.x

theorem polynomial_criterion_of_many_equations {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → EquivariantResidueModel M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (exists_small_relation_of_card_bound : intermediate_field_condition) (integral_coordinate_specialization : subgroup_growth_of_polynomial_size_bounds G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M), g ≤ s →
      Data_1 s B e ![] → X.Pol_100 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, residue_polynomial_condition X B v) :
    ContainsSpecialLinear_1 G' Q := by
  intro g s M r B e X integral_and_residue_independent hd hX ne pos hQ
  obtain ⟨v, wed_100, hm⟩ := many g s M r B e X integral_and_residue_independent hd hX ne pos hQ
  refine ⟨_, ?_, exists_small_relation_of_card_bound M r _ v B X hm (integral_coordinate_specialization s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.independent_germ_family_bound
  have two : s + 2 ≤ G^[1] s := hG.add_two_le_majorant_1 s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.lev_100 two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.mat_101 (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.pow_le_span_bounded_monomials (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.mat_101 (hG.mat_101 (hG.up a (by norm_num)) wed_100) (hG.up b (by norm_num))
  have d := hG.lev_100 c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.mat_101 (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.pow_le_span_bounded_monomials (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem residue_model_reduction_of_lift {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → EquivariantResidueModel M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : Num_100 G) (hL : Lift G₁ G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (exists_supported_symplectic_reduction : HeightTransfer_1.polynomial_relation_condition_1 G G₁) (height_bound_of_error_estimate : number_field_mv_polynomial_hypothesis G)
    (exi_138 : ContainsSpecialLinear_1 G Q) : equivariant_residue_condition G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := exists_supported_symplectic_reduction (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.add_two_le_majorant_1 _
    exact b.trans (hL.le (h₁.apply_le_iterate_succ (le_trans (by omega) (h₁.lev_100 two two))) (by norm_num))
  have hc := count_add_log_discr_nonneg (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have integral_and_residue_independent : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.add_two_le_majorant_1 s
  obtain ⟨m, hm, effective_form_of_parameter_identities⟩ : ∃ m ≤ G s, X.residue_model_polynomial_vector_condition B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.valuation_subring_eq_top_of_dim_zero n₀ O hO.1) hO.2.1⟩
    refine exi_138 g s M r B e X integral_and_residue_independent ⟨by omega, fun j => ⟨(hd.2.1 j).1, effective_form_bound_mono integral_and_residue_independent (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 X.reconstruction_field s _ X.x X.T ρ rfl hX (effective_form_bound_mono integral_and_residue_independent hρ) h
    exact free ⟨H, H₀, effective_form_bound_mono (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.apply_le_iterate_succ (hG.lev_100 (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (height_bound_of_error_estimate (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, effective_form_bound_mono (by omega) (hd.2.1 j).2⟩, fun i => effective_form_bound_mono (by omega) (degree_coeff_bound_variable i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using effective_form_of_parameter_identities.polynomial_condition_of_system) F y sp).resolve_left
    fun h => free (exceptional_mono_1 (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.lev_100 hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.add_two_le_majorant_1 _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have mat_110 : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right mat_110 hc, mul_le_mul_of_nonneg_right mat_110 hh]

end w_arith.Brody_1
