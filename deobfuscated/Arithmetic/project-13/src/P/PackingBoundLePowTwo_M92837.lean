import P.PolynomialSizeBounds_M30886

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open Fintype (card)

private theorem auxiliary_index_card_le {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have prime_measure_eq_4 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have spe_100 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [spe_100]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have finite_prime_condition_of_max_valuation_diff : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [finite_prime_condition_of_max_valuation_diff, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem packing_bound_le_pow_two {G G' : ℕ → ℕ} {k y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y)
    (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (auxiliary_index_card_le hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (Nat.pow_le_pow_right (by omega) hE))

private theorem le_of_scaled_growth {G G' : ℕ → ℕ} {y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y) :
    G y ≤ G' y := by
  nlinarith

private theorem log_residue_norm_zero (F : Type) [Field F] [NumberField F] : log_residue_norm (0 : 𝓞 F) = 0 := by
  simp [log_residue_norm, w_arith.derivation_finset_prod]

private theorem relative_form_bound_mono (h_loc_23921 : number_field_extension_condition_5) {G G' : ℕ → ℕ}
    (hG : ∀ y, (2 * y + 3) * G y + 1 ≤ G' y) (h_loc_14243 : RelativeForm_1.number_field_polynomial_threshold_bound G) :
    RelativeForm_1.exists_weighted_witt_specialization G' := by
  intro ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_arg_14383
  set b := y + k with h_arg_11181
  set c := 4 * k with h_arg_3144
  have hc : 0 < c := by omega
  have residue_matrix_finset_property : k ≤ b := by omega
  have h_le_8571 : k ≤ c * b := residue_matrix_finset_property.trans (Nat.le_mul_of_pos_left b hc)
  have hlo_123 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := packing_bound_le_pow_two (hG y) hk
  set Q : ℕ := (c * b + 2) ^ G y with h_arg_4172
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M exists_bounded_automorphy_factor_1 hz hr hg hM h_loc_9014
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, h_loc_11455⟩ := h_loc_23921 F
  have coefficient_norm_4 : 1 ≤ number_field_bound (G y) F := (h_loc_11455 (G y)).1
  have hmono : number_field_bound (G y) F ≤ number_field_bound (G' y) F :=
    (h_loc_11455 (G y)).2.2 _ (le_of_scaled_growth (hG y))
  have h_loc_11438 := scale _ exists_bounded_automorphy_factor_1
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have val_151 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_arg_3144]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_le_2654 : J ≤ c * J := by nlinarith
  have h_loc_1268 : (k : ℝ) ≤ b := by exact_mod_cast residue_matrix_finset_property
  have h_loc_5254 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_le_2507 : ((c * b + 2 : ℕ) : ℝ) ^ G y * number_field_bound (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [h_arg_4172]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_loc_14243 F ι κ n s y (c * b) (c * J) le_rfl hlo_123 hn (by exact_mod_cast h_le_2507)
  obtain ⟨p, hp, σ, h_loc_18412, hkp, h_loc_13536⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_le_8571, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ lie_hom_of_commutator ((r i).coeff a) := w_arith.translated_modular_norm.integer_invariant_nonneg _
      have h2 : (Q : ℝ) * lie_hom_of_commutator ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_le_2654)
    (fun j hj => by
      obtain ⟨hg1, h_ne_zero_669, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_le_8571, fun h0 => ?_, div_nonneg h_ne_zero_669 hcpos.le, ?_⟩
      · rw [h0, log_residue_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (log_residue_norm (z (u j)) / (c * J)) =
            (g j * (log_residue_norm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_loc_5254]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_loc_1268 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_loc_5254]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_le_2654 h_loc_16021.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_loc_18412, lt_of_le_of_lt h_le_8571 hkp, fun P hP =>
    h_loc_13536 P (w_arith.exists_symplectic_action_with_shift.Core.polynomial_atlas_estimate p _ n h_le_8571 hcpos _ _ γ _ s hP)⟩

private theorem trace_congruence_growth_bound (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (y : ℕ) :
    (2 * y + 3) * hom_congruence_of_trace_nondegenerate 0 1 y + 1 ≤ (y + 2) ^ (6 * 10 ^ 18) := by
  have h1 : hom_congruence_of_trace_nondegenerate 0 1 y ≤ (0 + y + 2) ^ (0 + 11) ^ (2 * 9) := by
    unfold hom_congruence_of_trace_nondegenerate
    rw [pow_one]
    exact (exists_bihomogeneous_coordinates 0).2.1 9 y
  rw [zero_add, zero_add] at h1
  set E : ℕ := 11 ^ (2 * 9) with hE
  have double_block_equiv_1 : E + 2 ≤ 6 * 10 ^ 18 := by rw [hE]; norm_num
  set X : ℕ := (y + 2) ^ E with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hsq : (y + 2) ^ (E + 2) = (y + 2) ^ 2 * X := by rw [pow_add, mul_comm]
  calc (2 * y + 3) * hom_congruence_of_trace_nondegenerate 0 1 y + 1 ≤ (2 * y + 3) * X + 1 := by gcongr
    _ ≤ (y + 2) ^ 2 * X := by nlinarith [Nat.zero_le (y * y * X)]
    _ = (y + 2) ^ (E + 2) := hsq.symm
    _ ≤ (y + 2) ^ (6 * 10 ^ 18) := Nat.pow_le_pow_right (by omega)  double_block_equiv_1

theorem symplectic_polynomial_condition_holds : symplectic_polynomial_condition := fun h_loc_23921 core_criterion_2 h_loc_14243 =>
  relative_form_bound_mono h_loc_23921 (trace_congruence_growth_bound core_criterion_2) h_loc_14243

end w_arith.FixedDegree_1
