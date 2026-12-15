import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 NumberField

variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem one_sub_ratio_bounds (hN : L.ScaleSeparationBounds) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.hundred_le_u_of_scale_separation.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold ArithmeticScaleData.κ₁
  exact ⟨add_nonneg L.S.parameter_nonneg_4 (by positivity), by linarith⟩

private theorem cubic_error_bound (hN : L.ScaleSeparationBounds) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨matrix_comparison_of_local_data, val_151⟩ := one_sub_ratio_bounds hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.hundred_le_u_of_scale_separation.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.hundred_le_u_of_scale_separation.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have dedekind_valuation : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have h_loc_369 : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ dedekind_valuation (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have blo_104 : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have log_height_linear_family : 0 ≤ L.h := by
    unfold ArithmeticScaleData.h
    exact div_nonneg (mul_nonneg hl blo_104) (by positivity)
  refine ⟨log_height_linear_family, ?_, ?_⟩
  · unfold ArithmeticScaleData.h
    rw [le_div_iff₀ h_loc_369]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have h_le_3732 : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold ArithmeticScaleData.h
      exact div_le_self (by positivity) (one_le_pow₀ dedekind_valuation)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl blo_104) (by linarith)
    unfold ArithmeticScaleData.top
    nlinarith

private theorem arithmetic_count_log_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ ArithmeticScaleData.encard_ge_of_short_vector z ∧ Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) + 1 ∧ 0 ≤ Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ∧
      (ArithmeticScaleData.encard_ge_of_short_vector z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ ArithmeticScaleData.encard_ge_of_short_vector z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ ArithmeticScaleData.encard_ge_of_short_vector z := by exact_mod_cast hu
  have hle : (ArithmeticScaleData.encard_ge_of_short_vector z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < ArithmeticScaleData.encard_ge_of_short_vector z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * ArithmeticScaleData.encard_ge_of_short_vector z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem constant_projective_direction (P : A.IntegralFieldRealization) : projective_direction_relation P (fun _ _ : Unit => (1 : A.Pol_101)) := by
  unfold projective_direction_relation IntegralDifferentialBasis
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem estimate_of_scale_separation (hN : L.ScaleSeparationBounds) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_loc_15676 : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.AffineRelationSystem z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.hundred_le_u_of_scale_separation.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, h_loc_15676, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem signed_weight_le_one {j : Fin n} (q : Bool × Fin n) : signed_coordinate_weight_1 j q ≤ 1 := by
  unfold signed_coordinate_weight_1
  split_ifs <;> simp

private theorem linear_scale_estimate {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (h_le_4657 : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h_le_4657 (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have abv_100 : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul h_le_4657 hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem local_bound_combine (h_arg_12437 : prime_degree_condition_3) (h_loc_2605 : scale_lift_block_sum_laws) (hN : L.ScaleSeparationBounds) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (prime_parameter_2 h_le_8102 : 𝒜 → ℝ) (w : 𝒜 → A.Pol_101) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (h_loc_2816 : L.AffineRelationSystem (Sum.elim prime_parameter_2 h_le_8102) (sum_weights (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift prime_parameter_2 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift h_le_8102 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim prime_parameter_2 h_le_8102) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (signed_coordinate_weight_1 j)
      (D + D') (c + c' + 1) := by
  have hS := h_loc_2605 L hN prime_parameter_2 h_le_8102 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' h_loc_2816 hX hY
  have h1 := (((h_arg_12437 L hN).2 (Sum.elim prime_parameter_2 h_le_8102) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [sum_weights, signed_coordinate_weight_1, Pi.single_apply]

private theorem local_bound_of_unit_weight (h_arg_12437 : prime_degree_condition_3) (h_arg_13406 : prime_splitting_condition_3) (hN : L.ScaleSeparationBounds)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (prime_parameter_2 h_le_8102 : 𝒜 → ℝ) (w : 𝒜 → A.Pol_101) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (h_loc_2816 : L.AffineRelationSystem (Sum.elim prime_parameter_2 h_le_8102)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        signed_coordinate_weight_1 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (prime_parameter_2 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (h_le_8102 i₀))
    (h : L.Lift (Sum.elim prime_parameter_2 h_le_8102)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.Pol_101) * w l)) (signed_coordinate_weight_1 j) D c) :
    L.Lift (Sum.elim prime_parameter_2 h_le_8102) (fun _ : Unit => Sum.elim w fun l => (u : A.Pol_101) * w l)
      (fun q => signed_coordinate_weight_1 j (false, q.2)) D (c + 1) := by
  have h1 := (((h_arg_12437 L hN).2 (Sum.elim prime_parameter_2 h_le_8102) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.Pol_101) w) (Sum.elim w fun l => (u : A.Pol_101) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.Pol_101) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.Pol_101) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have dif_105 : (Matrix.of fun β β' : Unit => gram_form_eq_quadratic_of_sum (fun _ : Unit => Sum.elim (0 : 𝒜 → A.Pol_101) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine h_arg_13406 L hN (Sum.elim prime_parameter_2 h_le_8102) (fun _ : Unit => Sum.elim w fun l => (u : A.Pol_101) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      signed_coordinate_weight_1 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c h_loc_2816 ?_ ?_ (by rw [dif_105]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.hundred_le_u_of_scale_separation.1
  · intro α β
    simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [dif_105]
    simp only [log_residue_norm, derivation_finset_prod, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem comparison_condition_holds : comparison_condition_1 := by
  intro h_arg_12437 h_loc_2605 h_arg_8568 h_arg_13406 h_arg_7474 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.hundred_le_u_of_scale_separation.1) hN.size.2.2.2
  have h_loc_8439 : 0 ≤ z := by linarith
  obtain ⟨hu1, h_arg_7593, h_arg_7798, h_le_2543, h_loc_5603⟩ := arithmetic_count_log_bounds h_loc_8439
  generalize ArithmeticScaleData.encard_ge_of_short_vector z = u at hY hu1 h_arg_7593 h_arg_7798 h_le_2543 h_loc_5603
  obtain ⟨matrix_comparison_of_local_data, -⟩ := one_sub_ratio_bounds hN
  obtain ⟨log_height_linear_family, h_le_3732, h_loc_110⟩ := cubic_error_bound hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨h_loc_3471, htop⟩ := linear_scale_estimate matrix_comparison_of_local_data hj0 hjn (by linarith) h_arg_7593 h_arg_7798 h_loc_8439 hzJ h_le_3732 h_loc_110
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have h_ne_zero_9 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 matrix_comparison_of_local_data) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg matrix_comparison_of_local_data h_le_2543
  have h_le_928 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.Pol_101))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((h_arg_12437 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.Pol_101))).1 constant_projective_direction
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((h_arg_12437 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have h_loc_15676 : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := local_bound_combine h_arg_12437 h_loc_2605 hN _ _ (fun _ : Unit => (1 : A.Pol_101)) j _ _ c c' hD0 h_ne_zero_9
    (estimate_of_scale_separation hN _ _ _ _ hcard h_loc_15676 (by
      rintro ⟨(_ | _), k⟩ <;> simp only [sum_weights, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX h_le_928
  have h_loc_24376 := h_arg_8568 L hN _ _ (fun _ : Unit => (1 : A.Pol_101)) j u _ (c + c' + 1)
    (estimate_of_scale_separation hN _ _ _ _ hcard h_loc_15676 signed_weight_le_one (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have h_le_8075 := local_bound_of_unit_weight h_arg_12437 h_arg_13406 hN _ _ (fun _ : Unit => (1 : A.Pol_101)) () rfl j u _
    (c + c' + 1 + 1) (estimate_of_scale_separation hN _ _ _ _ hcard h_loc_15676 (fun q => signed_weight_le_one _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) h_loc_24376
  have h_loc_14659 := h_arg_7474 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.Pol_101)) _ u _
    (c + c' + 1 + 1 + 1)
    (estimate_of_scale_separation hN _ _ _ _ hcard h_loc_15676 (fun q => signed_weight_le_one _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) h_le_8075
  have hfin := (((h_arg_12437 L hN).2 _ _).2 _ _ _ h_loc_14659).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [signed_coordinate_weight_1, Pi.single_apply]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
