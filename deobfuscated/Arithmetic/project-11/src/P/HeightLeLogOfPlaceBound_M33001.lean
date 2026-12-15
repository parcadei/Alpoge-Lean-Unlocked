import P.Kappa26_M04381
import P.FueterPolyaIntegralityConditionHolds_M71112
import P.MinkowskiBoundLe_M46933

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith


private theorem exp_neg_add_exp_neg_le {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤
    Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_sub_one_le_exp_sub_exp {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section MarkedSubalgebraFamily
variable {F : Type} [Field F] [NumberField F]

private theorem height_le_log_of_place_bound {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : translated_modular_norm.lie_hom_of_commutator x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

private theorem infinite_place_mul (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

private theorem infinite_place_sub_le_add (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem house_le_matrix_family_height {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ integral_matrix_family_height B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

private theorem infinite_place_det_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

private theorem infinite_place_adjugate_le {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine infinite_place_det_le_factorial_mul_pow w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

private theorem infinite_place_row_eval_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (matrix_row_evaluation B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold matrix_row_evaluation
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem infinite_place_matrix_action_le {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (h_le_5751 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, h_loc_20177⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← h_loc_20177]
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have hN : 0 < N := Fin.pos j
  have h_loc_19003 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := h_loc_20177 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have dif_105 : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, h_loc_20177]
    exact infinite_place_det_le_factorial_mul_pow v M (h_le_5751 v)
  have hlh : translated_modular_norm.lie_hom_of_commutator M.det ≤ Real.log P := height_le_log_of_place_bound (Real.log_nonneg hP1) dif_105
  have hei_109 := (fueter_polya_integrality_condition_holds d F hd M.det).2 hM w
  have h_loc_2247 : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have h_loc_4402 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log h_loc_2247, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have local_valuation_transfer_of_variable_family : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have height_linear_forms_le : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← infinite_place_mul, local_valuation_transfer_of_variable_family]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [infinite_place_mul, h_loc_20177]
          exact mul_le_mul (infinite_place_adjugate_le w M hH (h_le_5751 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← h_loc_20177]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right h_loc_4402 (apply_nonneg _ _)).trans height_linear_forms_le
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log h_loc_19003]
      ring

private theorem infinite_place_pow_mul (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

private theorem coe_sum_integers {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ,
    (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end MarkedSubalgebraFamily

set_option maxHeartbeats 1000000 in
theorem linear_independence_of_exponential_bound (hC : fueter_polya_conjecture_6) : relation_presentation_bound packing_parameter_bound := by
  intro N q d t u hN F _ _ hd B hB h_loc_6440 y _hy c J hc1 nor_101 hL blo_104
  classical
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_19003 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have hle_101 : 1 ≤ integral_matrix_family_height B := le_max_left _ _
  have h_ne_zero_173 : 0 < integral_matrix_family_height B := lt_of_lt_of_le one_pos hle_101
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_le_6487 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have h_le_6254 : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg hle_101
  have h_loc_12741 : packing_matrix_height B = 1 + Real.log |(discr F : ℝ)| + Real.log (integral_matrix_family_height B) := rfl
  have h_le_3732 : 1 ≤ packing_matrix_height B := by linarith
  have h_loc_11949 : number_field_degree_constant F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [number_field_degree_constant, kappa3_1]
  have map_polynomial_coefficients_2 : number_field_degree_constant F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * packing_matrix_height B := by
    rw [h_loc_11949]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_le_818 : 0 ≤ number_field_degree_constant F d := by rw [h_loc_11949]; positivity
  obtain ⟨P, h_loc_20177⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * integral_matrix_family_height B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := h_loc_20177 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hle_101)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have h_loc_20049 : (N : ℝ) ≤ N * packing_matrix_height B := le_mul_of_one_le_right h_le_1119.le h_le_3732
  have h_loc_10486 : (d : ℝ) ≤ d * packing_matrix_height B := le_mul_of_one_le_right (by linarith) h_le_3732
  have residue_comparison_coordinate_transform : Real.log N ≤ N * packing_matrix_height B := by
    have := Real.log_le_sub_one_of_pos h_le_1119
    linarith
  have h_loc_20596 : Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B := by linarith
  have pd : Real.log d ≤ d * packing_matrix_height B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have h_le_110 : Real.log P ≤ ((N : ℝ) ^ 2 + N) * packing_matrix_height B := by
    have hle_118 : P ≤ ((N : ℝ) * integral_matrix_family_height B) ^ N := by
      rw [h_loc_20177, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N)
          (pow_nonneg h_ne_zero_173.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (integral_matrix_family_height B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * integral_matrix_family_height B) ^ N) := Real.log_le_log hP0 hle_118
        _ = N * (Real.log N + Real.log (integral_matrix_family_height B)) := by
          rw [Real.log_pow, Real.log_mul h_le_1119.ne' h_ne_zero_173.ne']
    have h2 : Real.log N + Real.log (integral_matrix_family_height B) ≤ N * packing_matrix_height B + packing_matrix_height B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (integral_matrix_family_height B)) := h1
      _ ≤ N * (N * packing_matrix_height B + packing_matrix_height B) := mul_le_mul_of_nonneg_left h2 h_le_1119.le
      _ = ((N : ℝ) ^ 2 + N) * packing_matrix_height B := by ring
  have h_le_5078 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have h_le_2168 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h_le_7442 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, h_loc_21456⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have h_mem_1528 : 0 ≤ Y := by rw [h_loc_21456]; positivity
  have self_adjoint_lie_projection_reindex : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * packing_matrix_height B := by
    have := mul_le_mul_of_nonneg_left h_le_110 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [h_loc_21456]
    linarith
  obtain ⟨Z, h_arg_7554⟩ : ∃ Z : ℝ, Z = (kappa24_1 N d : ℝ) * packing_matrix_height B := ⟨_, rfl⟩
  have hsum : number_field_degree_constant F d + Y + Real.log N + Real.log (integral_matrix_family_height B) + Real.log d + 2 ≤ Z := by
    have hW : (kappa24_1 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 +
        ((d : ℝ) + 1) * N +
        2 * N + d + 3 := by simp [kappa24_1]
    rw [h_arg_7554, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (lie_derivation_defects N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ lie_derivation_defects N q d t := by
      unfold lie_derivation_defects
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have h_loc_24945 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (packing_parameter_bound N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (kappa24_1 N d : ℝ) := by
      simp [packing_parameter_bound, he]
    rw [hc] at blo_104
    rw [h_arg_7554]
    linarith
  have h_le_6224 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg h_le_1119.le (by linarith)) (by linarith)
  have h_le_967 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have h_loc_11407 : 0 ≤ (N : ℝ) * Z := mul_nonneg h_le_1119.le (by linarith)
  have h_loc_1769 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have h_le_5158 : 2 * e * Z ≤ J := by linarith
  have h_le_295 : Z ≤ J := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have prime_bound_le : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have h_le_1782 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (kappa9_1 N q t : ℝ) with hl
  set s : ℝ := (kappa8_1 N q : ℝ) with hs
  set A : ℝ := (kappa11_1 N q d t : ℝ) with hA
  have h_mem_1180 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, kappa11_1]
  have hlo_200 : 0 ≤ l := Nat.cast_nonneg _
  have h_le_354 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (kappa8_1 N q : ℝ) := by
      unfold kappa8_1; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (kappa6_1 N q), Nat.cast_nonneg (α := ℝ) (kappa7_1 N q)]
    linarith
  have hg : ∀ w, weighted_coefficient_sum q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have h_le_7875 : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_le_1985 : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => nor_101 w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h_loc_3388 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have h_le_3948 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have h_loc_9660 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) :=
      mul_le_mul_of_nonneg_right hN2 (by linarith)
  have h_ne_zero_180 : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 hlo_200
  have h_loc_6966 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left h_le_354 h_le_3948
    linarith
  have h_le_3237 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg h_le_3948 hlo_200
  have h_loc_13084 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have h_mem_1729 : 0 ≤ (N : ℝ) * s := mul_nonneg h_le_1119.le (by linarith)
  have hA1 : 1 ≤ A := by rw [h_mem_1180]; linarith
  have extend_with_witnesses : ∀ w, 1 ≤ A - weighted_coefficient_sum q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_le_7875 w) hlo_200
    rw [hg, h_mem_1180]
    linarith
  have G2 : ∀ w, 1 ≤ A + weighted_coefficient_sum q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h_le_1985 w) hlo_200
    rw [hg, h_mem_1180]
    linarith
  have assemble_complex_blocks : ∀ w v, weighted_coefficient_sum q t (c w) - weighted_coefficient_sum q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (h_le_7875 w) hlo_200
    have h2 := mul_le_mul_of_nonneg_left (h_le_1985 v) hlo_200
    rw [hg, hg, h_mem_1180]
    linarith
  have level_subgroup : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := nor_101 w i
    rw [h_mem_1180]
    linarith
  have h_le_6112 : ∀ w, J ≤ (A - weighted_coefficient_sum q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (extend_with_witnesses w)) h_loc_16021
    linarith
  have h_le_5482 : ∀ w, J ≤ (A + weighted_coefficient_sum q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) h_loc_16021
    linarith
  have h_le_7714 : ∀ w v, (weighted_coefficient_sum q t (c w) - weighted_coefficient_sum q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (assemble_complex_blocks w v) h_loc_16021
  have h_le_4493 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J :=
      fun w i => mul_le_mul_of_nonneg_right (level_subgroup w i) h_loc_16021
  have h_loc_16765 : J ≤ A * J := le_mul_of_one_le_left h_loc_16021 hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, h_loc_10794⟩ := hC d F hd (fun w => Real.exp ((A - weighted_coefficient_sum q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - weighted_coefficient_sum q t (c v)) * J)| ≤
      Real.exp (number_field_degree_constant F d) := fun v => h_loc_10794 v
  have h_loc_4254 : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (number_field_degree_constant F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose h_mem_216 h_loc_4254 using h_loc_4254
  obtain ⟨ε, h_arg_3884⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then h_mem_216 ρ else 0 :=
    ⟨_, rfl⟩
  have h_loc_5504 : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [h_arg_3884]; simp only [if_neg h]
  have congruent_one_pow : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤
      Real.exp (number_field_degree_constant F d) := fun v => by
    have h := h_loc_4254 (num v) v
    rw [if_pos rfl] at h
    rw [h_arg_3884]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (number_field_degree_constant F d) :=
      fun ρ v h => by
    rw [h_arg_3884]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := h_loc_4254 ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have h_le_6765 : number_field_degree_constant F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have h_loc_11402 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (congruent_one_pow v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (number_field_degree_constant F d)).trans
      (exp_neg_add_exp_neg_le (by linarith))
  have h_loc_8359 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (congruent_one_pow v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := number_field_degree_constant F d) (by linarith)).trans (by linarith)
  have h_loc_16637 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact h_loc_11402 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have h_loc_23638 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - weighted_coefficient_sum q t (c v)) * J + 1) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - weighted_coefficient_sum q t (c v)) * J) + Real.exp (number_field_degree_constant F d)).trans
      (exp_neg_add_exp_neg_le (by linarith [h_le_6112 v]))
  have h_loc_22250 : ∀ v : InfinitePlace F, Real.exp ((A - weighted_coefficient_sum q t (c v)) * J - 1) ≤ v (θ : F) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := number_field_degree_constant F d) (by linarith [h_le_6112 v])).trans (by linarith)
  have h_lt_921 : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ integral_matrix_family_height B :=
    fun v f i j => (infinite_place_apply_le_house _ v).trans (house_le_matrix_family_height B f i j)
  have height_bihomogeneous_le : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) =
      matrix_row_evaluation B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [matrix_row_evaluation, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := infinite_place_matrix_action_le hd v (B (h_loc_6440 v)) (hB (h_loc_6440 v)) hle_101 (fun v' => h_lt_921 v' (h_loc_6440 v)) (y b)
      (R := J) (fun i => by
        rw [height_bihomogeneous_le]
        have := mul_le_mul_of_nonneg_right (hc1 v i) h_loc_16021
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← h_loc_20177] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [h_loc_21456]; linarith))
  have h_loc_20726 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤
      Real.exp (2 * A * J + 1 + Real.log d) := fun v => by
    rw [coe_sum_integers]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ h_arg_9018 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => h_loc_16637 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.exp_add (2 * A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have h_loc_1547 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) :=
      fun v => by
    rw [coe_sum_integers, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have h_mem_588 : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤
        Real.exp (number_field_degree_constant F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ h_arg_9018 ∈ Finset.univ.erase (num v), Real.exp (number_field_degree_constant F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (number_field_degree_constant F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (number_field_degree_constant F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := infinite_place_sub_le_add v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_sub_one_le_exp_sub_exp (a := 2 * A * J - 1) (b := number_field_degree_constant F d + Real.log d)
        (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [h_loc_8359 v]

  have h_loc_13641 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ lie_derivation_defects N q d t * v (θ : F) := fun v => infinite_place_pow_mul v _ _ _
  have h_lt_523 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ : 𝓞 F) : F) := fun v => by
    rw [h_loc_13641]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (h_loc_1547 v)) _)
      ((Real.exp_pos _).trans_le (h_loc_22250 v))
  refine ⟨num, ε, θ, ⟨num.injective, h_loc_5504, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine height_le_log_of_place_bound (mul_nonneg (by positivity) h_loc_16021) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine height_le_log_of_place_bound (mul_nonneg (by linarith) h_loc_16021) fun v => (h_loc_16637 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine height_le_log_of_place_bound (mul_nonneg (by linarith) h_loc_16021) fun v => (h_loc_23638 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [h_le_5482 v])
  ·
    intro w i b
    refine height_le_log_of_place_bound (mul_nonneg (by linarith [level_subgroup w i]) h_loc_16021) fun v => ?_
    rw [infinite_place_mul, height_bihomogeneous_le]
    by_cases wed_100 : v = w
    · subst wed_100
      calc v (ε (num v) : F) * v (matrix_row_evaluation B (h_loc_6440 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (h_loc_11402 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have eva_108 : num v ≠ num w := fun h => wed_100 (num.injective h)
      calc v (ε (num w) : F) * v (matrix_row_evaluation B (h_loc_6440 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (number_field_degree_constant F d) * ((N : ℝ) * integral_matrix_family_height B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v eva_108)
              (infinite_place_row_eval_le B (h_loc_6440 w) i v (y b) h_ne_zero_173.le (fun j => h_lt_921 v _ i j)
                  (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (number_field_degree_constant F d + Real.log N + Real.log (integral_matrix_family_height B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log h_le_1119, Real.exp_log h_ne_zero_173]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h_le_4493 w i])
  ·
    intro w
    refine height_le_log_of_place_bound (mul_nonneg (by linarith [extend_with_witnesses w]) h_loc_16021) fun v => ?_
    rw [infinite_place_mul]
    by_cases wed_100 : v = w
    · subst wed_100
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - weighted_coefficient_sum q t (c v)) * J + 1) :=
            mul_le_mul (h_loc_11402 v) (h_loc_23638 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have eva_108 : num v ≠ num w := fun h => wed_100 (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (number_field_degree_constant F d) * Real.exp ((A - weighted_coefficient_sum q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v eva_108) (h_loc_23638 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [h_le_7714 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have h_loc_6027 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have h_le_6383 : e * (1 + Real.log d) ≤ e * Z :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine height_le_log_of_place_bound (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith))
      h_loc_16021) fun v => ?_
    rw [h_loc_13641]
    have h_loc_6551 : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (h_loc_23638 v).trans (Real.exp_le_exp.mpr (by linarith [h_le_5482 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ lie_derivation_defects N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ lie_derivation_defects N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (h_loc_20726 v) _) h_loc_6551 (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := h_lt_523 v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have h_loc_4177 : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - weighted_coefficient_sum q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (h_loc_1547 v)
      have h_ne_zero_1249 := (Real.exp_pos _).trans_le (h_loc_22250 v)
      rw [h_loc_13641, Real.log_mul (pow_pos hs0 _).ne' h_ne_zero_1249.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (h_loc_1547 v)
      have h2 : (A - weighted_coefficient_sum q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le h_ne_zero_1249).mpr (h_loc_22250 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have h_loc_2456 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult :
        ℝ) * ((2 * A * J - 2) * e + ((A - weighted_coefficient_sum q t (c v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have h_loc_19144 : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have h_loc_5449 : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left h_loc_19144 (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (h_lt_523 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult :
          ℝ) * ((2 * A * J - 2) * e + ((A - weighted_coefficient_sum q t (c v)) * J - 1)) := by
          rw [hsplit, h_loc_2456]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_loc_4177 v) (Nat.cast_nonneg _)

theorem independence_constant_bound : relation_presentation_bound packing_parameter_bound :=
  linear_independence_of_exponential_bound exists_integer_approximating_infinite_places

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
