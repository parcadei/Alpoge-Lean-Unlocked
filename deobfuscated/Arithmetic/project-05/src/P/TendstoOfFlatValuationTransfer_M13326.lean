import P.GramFormEqDivergencePow_M59200
import P.OrbitTermInr_M50919
import P.FiveLeOfMatrixBound_M58495

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

private theorem norm_relation_coeff (b : paired_residue_indices (Fin g) M) : ‖complex_relation_coefficient b‖ = 1 := by
  rw [complex_relation_coefficient, complexify_dot_product_2, norm_complex_phase_eq_one]

private theorem norm_theta_term_eq_exp (b : period_coordinate_space (Fin g)) (l : Fin g → ℤ) :
    ‖complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * matrix_form_value P fun i => l i + b.1 i)) := by
  rw [norm_mul, norm_theta_term_2, norm_complex_phase_eq_exp, ← Real.exp_add, matrix_form_value, period_quadratic_value]
  simp [exists_uniform_model_threshold, dotProduct, im_sum, mul_add, add_comm]

private theorem feature_vector_norm_le_exp (e : Bool) (x : Fin g → ℝ) (t : genus_indexed_polynomial_family g) :
    ‖quadratic_feature_vector e (complexify_vector_1 x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖complexify_vector_1 x j‖ ≤ Real.exp (∑ i, |x i|) := analytic_weight_option (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [quadratic_feature_vector]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [quadratic_feature_vector]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem ThetaQuadraticLowerBound.theta_summand_norm_bound {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : ThetaQuadraticLowerBound M R P)
    (e : Bool)
    (b : paired_residue_indices (Fin g) M) (t : genus_indexed_polynomial_family g) :
    ‖theta_summand_1 e P.1 P.2 (residue_period_coordinates b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := summable_exp_neg_lattice_norm (residue_period_coordinates b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by
    gcongr)
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (residue_period_coordinates b).1 i := by
    simp only [residue_period_coordinates]
    push_cast
    field_simp
  have e2 : exists_uniform_model_threshold (residue_period_coordinates b) l = complexify_vector_1 fun i =>
    l i + (residue_period_coordinates b).1 i := by
    funext i
    simp [exists_uniform_model_threshold, complexify_vector_1]
  rw [norm_mul, norm_theta_term_eq_exp, e2]
  refine (mul_le_mul_of_nonneg_right (feature_vector_norm_le_exp e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((residue_period_coordinates b).1 _)]
  have h3 : 3 * ∑ i, |l i + (residue_period_coordinates b).1 i| ≤ 3 * ((∑ i,
    (l i + (residue_period_coordinates b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by
      simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ tendsto_inv_pow_at_top_zero]
    nlinarith [sq_nonneg (2 * |l i + (residue_period_coordinates b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (residue_period_coordinates b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le tendsto_inv_pow_at_top_zero.le]

theorem norm_theta_derivative_vector_le (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) :
    ∀ P : genus_index_1 g, is_period_matrix P.1 →
    ThetaQuadraticLowerBound M R P → ∀ r t, ‖theta_value_derivative_vector M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [theta_relation_eq_smul hP, Pi.smul_apply, norm_smul, norm_relation_coeff, one_mul]
    refine ThetaQuadraticLowerBound.theta_summand_norm_bound (P := (P.1, 0)) hM hR ⟨h.reciprocal_radius_condition, fun l => ?_⟩ _ _ _
    have := h.reciprocal_radius_condition fun i => l i / M
    simp only [matrix_form_value, period_quadratic_value, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero,
      add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [orbit_term_inr hP, Pi.smul_apply, norm_smul, norm_relation_coeff, one_mul]
    exact h.theta_summand_norm_bound hM hR _ _ _

private theorem period_coordinate_add (h : is_period_matrix Ω) (a c : period_coordinate_space (Fin g))
    (j : Option (Fin g)) : complex_phase (real_pairing c a) * period_coordinate_2 Ω (a + c) j =
    complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a) * (j.elim 0 (fun i =>
      theta_summand_1 true Ω (period_vector Ω a) c (.inl (.inr i))) +
      j.elim 1 (complexify_vector_1 a.1) * theta_summand_1 true Ω (period_vector Ω a) c (.inl (.inl true))) := by
  have hs t := (norm_theta_term_formula h.2 true (period_vector Ω a) c t).of_norm
  rw [period_coordinate_eq_tsum, ← tsum_mul_left]
  simp only [mul_left_comm (complex_phase (real_pairing c a)), theta_term_translate_2 h.1,
    mul_left_comm _ (complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [theta_summand_1, quadratic_feature_vector]
  | some i =>
    simp only [Option.elim_some, theta_summand_1]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [quadratic_feature_vector, exists_uniform_model_threshold, complexify_vector_1, Prod.fst_add, Pi.add_apply, ofReal_add,
      ite_true]
    ring

private theorem eval_endomorphism_mod (h : is_period_matrix P.1) (b : paired_residue_indices (Fin g) M) :
    the_102 M P.1 P.2 b = complex_relation_coefficient b * theta_summand_1 true P.1 P.2 (residue_period_coordinates b)
      (.inl (.inl true)) :=
  congrFun (orbit_term_inr h b) (.inl (.inl true))

private theorem period_quadratic_add (h : Ω.IsSymm) (a : period_coordinate_space (Fin g)) (x : Fin g → ℝ) :
    (period_quadratic_value Ω fun i => a.1 i + x i) = period_quadratic_value Ω a.1 + matrix_form_value (Ω, period_vector Ω a) x := by
  have e (i) : (period_vector Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    simp [period_vector, complexify_vector_1, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change period_quadratic_value Ω (a.1 + x) = _
  simp only [matrix_form_value, period_quadratic_value, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem ReducedThetaPoint.scaled_matrix_form_lower_bound (h : ReducedThetaPoint M P) (hM : matrix_dimension_bound_1 g ≤ M)
    (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ matrix_form_value P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have dot_product_singleton_words : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (matrix_form_value P fun i => c * n i) =
      c ^ 2 * period_quadratic_value P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change matrix_form_value P (c • fun i => (n i : ℝ)) = _
    simp only [matrix_form_value, period_quadratic_value, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.exists_field_extension_of_integral fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize period_quadratic_value P.1 (fun i => n i) = y at k a ⊢
  have frame_residual : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have mul_106 := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by
    positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have scaled_product_le_scaled_sq : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right scaled_product_le_scaled_sq frame_residual]

theorem ReducedThetaPoint.exists_theta_norm_ge_half_1 (h : ReducedThetaPoint M P) (hM : matrix_dimension_bound_1 g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖the_102 M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have h_mem_2487 : is_period_matrix Ω := h.reduced.exi_130
  have first_period_eq : M ≠ 0 := ((show 0 < matrix_dimension_bound_1 g by unfold matrix_dimension_bound_1; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := h_mem_2487.exists_period_linear_equiv
  obtain ⟨a, rfl⟩ : ∃ a, period_vector Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk first_period_eq
  obtain ⟨b, hb⟩ :=
    Finite.exists_max fun b : paired_residue_indices (Fin g) M => ‖the_102 M Ω (period_vector Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := coordinate_sum_eq_period_sum first_period_eq a 0
  have one : analytic_weight_condition_2 fun _ : Fin g → ℝ => 1 := analytic_weight_option none
  have e := hu Ω _ _ h.reduced.exists_field_extension_of_integral one
  have hs := h.reduced.exists_field_extension_of_integral.summable_weighted_theta one first_period_eq a.2 a.1
  simp only [period_matrix_sum, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * period_quadratic_value Ω a.1)) with hG
  have period_function_space : 0 < G := Real.exp_pos _
  have up (c : paired_residue_indices (Fin g) M) :
    ‖plane_curve_coordinates Ω (a + residue_period_coordinates c) fun _ =>
    1‖ = G * ‖the_102 M Ω (period_vector Ω a) c‖ := by
    have k := congrArg norm (period_coordinate_add h_mem_2487 a (residue_period_coordinates c) none)
    rw [period_coordinate_eq_plane_coordinate, norm_mul, norm_complex_phase_eq_one, one_mul] at k
    rw [eval_endomorphism_mod (P := (Ω, period_vector Ω a)) h_mem_2487, norm_mul, norm_relation_coeff, one_mul]
    refine k.trans ?_
    simp [norm_complex_phase_eq_exp, hG, period_vector, period_quadratic_value, complexify_vector_1, dotProduct, mulVec, im_sum]
  have mem_subfield_of_algebraic_sequence : ‖∑' n :
    Fin g → ℤ, theta_phase_1 Ω a.2 fun i =>
    a.1 i + M * n i‖ ≤ G * ‖the_102 M Ω (period_vector Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) period_function_space.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := summable_exp_neg_lattice_norm (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have triple_sub_one_mul_eq_zero := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else theta_phase_1 Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have shifted_commutator_sandwich_eq_zero : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have mul_106 := h.scaled_matrix_form_lower_bound hM n
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [norm_theta_phase, period_quadratic_add h_mem_2487.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) mul_106)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at mem_subfield_of_algebraic_sequence
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at mem_subfield_of_algebraic_sequence
  have h_loc_20248 := (norm_le_add_norm_add _ _).trans (add_le_add mem_subfield_of_algebraic_sequence (triple_sub_one_mul_eq_zero.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [norm_theta_phase, ← hG, mul_assoc] at h_loc_20248
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 period_function_space.le]) period_function_space

theorem Med_100.matrix_polynomial_directional_deriv (h : Med_100 P.1) (hM : matrix_dimension_bound_1 g ≤ M)
    (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => matrix_polynomial_eval M (P + t • Q) (.inl b))
      (c * matrix_polynomial_eval M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => matrix_polynomial_eval M (P + t • Q) (.inr b))
      (d * matrix_polynomial_eval M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have h_mem_2487 : is_period_matrix Ω := h.exi_130
  have phase (b : paired_residue_indices (Fin g) M) : complex_relation_coefficient b ≠ 0 := complex_phase_ne_zero _
  obtain rfl : D = 0 := h.period_variation_of_differentiability hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => theta_value_at_level M (Ω + t • D) b) (c * theta_value_at_level M Ω b) 0 :=
      hc b
    simp only [fun t : ℂ => theta_value_factorization (h_mem_2487.1.add (hQ.smul t)) b,
      theta_value_factorization h_mem_2487.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (complex_relation_coefficient b)⁻¹
  obtain ⟨E, hE⟩ := h_mem_2487.exists_period_linear_equiv
  obtain ⟨a, rfl⟩ : ∃ a, period_vector Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, blo_104⟩ := h.period_matrix_norm_bound hM a
  have hW : (period_matrix_factor Ω fun i => a + residue_period_coordinates (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at blo_104
    exact blo_104.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j =>
    j.elim (-(d / (2 * Real.pi * I) + complexify_vector_1 a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (complex_phase_ne_zero (real_pairing (residue_period_coordinates (J i)) a))
      <| by
      have k := hd (J i)
      simp only [matrix_polynomial_eval, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero,
        add_zero] at k
      have e := k.unique (theta_directional_derivative_1 (P := (Ω, period_vector Ω a)) h_mem_2487 (J i) w)
      simp only [eval_endomorphism_mod (P := (Ω, period_vector Ω a)) h_mem_2487,
        orbit_term_inr (P := (Ω, period_vector Ω a)) h_mem_2487, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (complex_relation_coefficient (J i)),
          mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, period_coordinate_add h_mem_2487]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none,
        Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (complexify_vector_1 a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

theorem derivation_finset_family_compatibility.tendsto_of_flat_valuation_transfer : derivation_finset_family_compatibility 1 (1 : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem derivation_finset_family_compatibility.mul {c d : ℂ} {A B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ}
    (hA : derivation_finset_family_compatibility c A)
    (hB : derivation_finset_family_compatibility d B) : derivation_finset_family_compatibility (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, int_109⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, int_109, hZ']

private theorem exponential_term_product_identity (h : is_period_matrix Ω) (e : Bool) (z : Fin g →
    ℂ) (b : period_coordinate_space (Fin g))
    (B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ) (t : genus_indexed_polynomial_family g) :
      (theta_summand_1 e Ω z b ᵥ* B) t =
      ∑' l, (quadratic_feature_vector e (exists_uniform_model_threshold b l) ᵥ* B) t *
        (complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [theta_summand_1, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ =>
    (norm_theta_term_formula h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, quadratic_feature_vector e (exists_uniform_model_threshold b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem period_translation_formula_1 (h : is_period_matrix Ω) (z : Fin g → ℂ) (a : period_coordinate_space (Fin g)) :
    ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    derivation_finset_family_compatibility 1 B ∧ ∀ b, theta_summand_1 false Ω 0 b = theta_summand_1 false Ω 0 b ᵥ* B ∧
      theta_summand_1 true Ω (z + period_vector Ω a) b = (d * complex_phase (real_pairing b a)) • theta_summand_1 true
        Ω z (a + b) ᵥ* B := by
  let α := complexify_vector_1 a.1
  let B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, quadratic_feature_vector false x ᵥ* B = quadratic_feature_vector false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, quadratic_feature_vector, one_apply]
  have h₂ : ∀ x, quadratic_feature_vector true (α + x) ᵥ* B = quadratic_feature_vector true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, quadratic_feature_vector]
    · simp [B, vecMul, dotProduct, quadratic_feature_vector, one_apply]
    · simp [B, vecMul, dotProduct, quadratic_feature_vector, one_apply, mul_sub]
      ring
  refine ⟨complex_phase (-(α ⬝ᵥ period_vector Ω a) - 2 * (α ⬝ᵥ z)), B, complex_phase_ne_zero _, ⟨_, _, _, _, rfl, by
    simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [exponential_term_product_identity h, h₁, theta_summand_1]
  · rw [Pi.smul_apply, exponential_term_product_identity h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : exists_uniform_model_threshold (a + b) l = α + exists_uniform_model_threshold b l :=
      funext fun i => by simp [exists_uniform_model_threshold, complexify_vector_1, α]; ring
    have e₂ : complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ (z + period_vector Ω a))) = complex_phase
      (-(α ⬝ᵥ period_vector Ω a) - 2 * (α ⬝ᵥ z)) *
        complex_phase (2 * ((α + exists_uniform_model_threshold b l) ⬝ᵥ z)) * (complex_phase (α ⬝ᵥ period_vector Ω a) * complex_phase
          (2 * (exists_uniform_model_threshold b l ⬝ᵥ period_vector Ω a))) := by
      simp only [← complex_phase_add, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(quadratic_feature_vector true (exists_uniform_model_threshold b l) t * complex_phase (-(α ⬝ᵥ period_vector Ω a) - 2 *
      (α ⬝ᵥ z)) *
      complex_phase (2 * ((α + exists_uniform_model_threshold b l) ⬝ᵥ z)))) * theta_term_translate_2 h.1 b a l

theorem IntegralSymplecticAffineMap.symplectic_period_relation.symplectic_theta_transform {W : Matrix (Fin g) (Fin g) ℂ} {T : IntegralSymplecticAffineMap (Fin g)} {κ : ℂ}
    (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : is_period_matrix Ω) (hW : is_period_matrix W) :
      ∃ B, derivation_finset_family_compatibility κ B ∧ ∀ e c, theta_summand_1 e Ω 0 c =
      (κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c))) • theta_summand_1 e W 0
        (T.map c + torsion_card_le_degree_pow 2 T.mat_110) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, int_109, hq⟩ := exists_symmetric_square_matrix A
  choose δ hδ using h.theta_quadratic_moment_series h_mem_2487 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [int_109, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, is_period_matrix U → ∀ b, ∑' l,
    term U b l = theta_value_1 U b := fun hU b => by
    simp [← period_coordinate_none_1 hU.1, period_coordinate_eq_tsum]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, theta_summand_1, quadratic_feature_vector, complex_phase_zero, null h_mem_2487, null hW, h.2.2 c,
        stable_of_integral_pairing, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, theta_summand_1, quadratic_feature_vector]
    · simpa [vecMul, dotProduct, theta_summand_1, quadratic_feature_vector, complex_phase_zero,
        period_coordinate_eq_tsum] using h.symplectic_period_transform h_mem_2487 hW hper c j
  · have s₁ := (summable_norm_weighted_term hW.2 (T.map c + torsion_card_le_degree_pow 2 T.mat_110) []).of_norm.mul_left
      (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : upper_triangular_indices g) _ =>
      (summable_norm_weighted_term hW.2 (T.map c + torsion_card_le_degree_pow 2 T.mat_110) [q.1.1, q.1.2]).of_norm.mul_left
        (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [exponential_term_product_identity hW]
    simp only [theta_summand_1, quadratic_feature_vector, dotProduct_zero, mul_zero, complex_phase_zero, one_mul, e₁,
      ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, quadratic_feature_vector]

end NumberFieldEmbeddings_1

end
