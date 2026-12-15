import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

section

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

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace block_frame_and_weight_action_laws
variable {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n)

theorem row_empty (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [BlockMatrixModel.row, K.mon_empty]

theorem empty_minor_delta {σ : Type} [DecidableEq σ] [exponent_vector_bound σ] (α γ : σ) :
    K.exists_complementary_rank_minor σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [BlockMatrixModel.exists_complementary_rank_minor]
  split_ifs <;> simp [row_empty]

theorem minor_row_apply {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] (α : σ) (v : σ × K.C → ℤ) :
    gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α v = ∑ I, K.row (exponent_vector_bound.int α) I * (v (α, I) : A.Pol_101) := by
  simp only [gram_form_eq_quadratic_of_sum, BlockMatrixModel.exists_complementary_rank_minor, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem gram_form_empty {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] {α : σ}
    (h : exponent_vector_bound.int α = true) (v : σ × K.C → ℤ) : gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α v = v (α, ∅) := by
  simp [minor_row_apply, BlockMatrixModel.row, h]

theorem weighted_incidence_apply {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    gram_form_eq_quadratic_of_sum (weighted_incidence_operator top bot e w) α v = gram_form_eq_quadratic_of_sum w α v + ∑ β with top β = α, e β * gram_form_eq_quadratic_of_sum w (bot β) v := by
  simp only [gram_form_eq_quadratic_of_sum, weighted_incidence_operator, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem incidence_apply_of_not_top {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : weighted_incidence_operator_1 top bot c v l = v l := by
  simp [weighted_incidence_operator_1, h]

theorem weighted_incidence_comp {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    weighted_incidence_operator_1 top bot c' (weighted_incidence_operator_1 top bot c v) = weighted_incidence_operator_1 top bot (c + c') v := by
  funext l
  simp only [weighted_incidence_operator_1, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem weighted_incidence_zero {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : weighted_incidence_operator_1 top bot 0 v = v := by
  funext l
  simp [weighted_incidence_operator_1]

theorem weighted_incidence_row_condition {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : matrix_row_condition (weighted_incidence_operator_1 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨weighted_incidence_operator_1 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [weighted_incidence_operator_1, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [weighted_incidence_comp h, neg_add_cancel, weighted_incidence_zero]

theorem top_ne_bot_of_int_flag {σ B : Type} [exponent_vector_bound σ] {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] {B : Type} [Fintype B]

theorem gram_incidence_update {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α (weighted_incidence_operator_1 top bot c v) =
      gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.Pol_101) := by
  rw [minor_row_apply, minor_row_apply]
  simp only [weighted_incidence_operator_1, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [BlockMatrixModel.val, Finset.sum_mul, BlockMatrixModel.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem weighted_incidence_complementary_minor {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.Pol_101) : weight_map_compatible (weighted_incidence_operator_1 top bot c) (weighted_incidence_operator top bot e (K.exists_complementary_rank_minor σ))
      (weighted_incidence_operator top bot (fun β => e β + K.val (c β)) (K.exists_complementary_rank_minor σ)) := by
  refine ⟨weighted_incidence_row_condition (top_ne_bot_of_int_flag hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) (bot β) u = u (bot β, ∅) :=
    fun β u => gram_form_empty K (hk β).2 u
  have hs : ∀ β, weighted_incidence_operator_1 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    incidence_apply_of_not_top top bot c v fun β' => top_ne_bot_of_int_flag hk β' β
  rw [weighted_incidence_apply, weighted_incidence_apply, gram_incidence_update K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [exponent_vector_bound σ] in
theorem projective_direction_of_constant_coeff_indep {𝒜 : Type} (P : A.IntegralFieldRealization) (w : σ → 𝒜 → A.Pol_101)
    (h : ∀ g : σ → Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    projective_direction_relation P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem weighted_incidence_preserves_condition {σ : Type} [Finite σ] [DecidableEq σ] [exponent_vector_bound σ] {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) (e : B → A.Pol_101) (P : A.IntegralFieldRealization) :
    projective_direction_relation P (weighted_incidence_operator top bot e (K.exists_complementary_rank_minor σ)) := by
  have hbot : ∀ (β : B) (γ : σ), exponent_vector_bound.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), exponent_vector_bound.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine projective_direction_of_constant_coeff_indep P _ fun g hg => ?_
  have h1 : ∀ γ, exponent_vector_bound.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [weighted_incidence_operator, empty_minor_delta, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : exponent_vector_bound.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [weighted_incidence_operator, empty_minor_delta, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : exponent_vector_bound.int α
    · simp [h1 α hα']
    · simp [weighted_incidence_operator, empty_minor_delta, Ne.symm hα, htop _ α hα']
  · simp

theorem block_frame_compatibility : BlockFrameCompatibility K σ where
  frame P := by
    refine projective_direction_of_constant_coeff_indep P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [empty_minor_delta, Ne.symm hα]) (by simp)] at this
    simpa [empty_minor_delta] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) (f β) v = _
    rw [minor_row_apply, minor_row_apply, hk]
    rfl
  add α γ u eva_108 hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨theta_addition_condition_of_plane_curve (transfer_exponent α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [theta_addition_condition_of_plane_curve, transfer_exponent, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [theta_addition_condition_of_plane_curve, transfer_exponent, Function.update_apply, eva_108.symm]
      · simp [theta_addition_condition_of_plane_curve, transfer_exponent, Function.update_apply, h1]
    · simp only [weighted_incidence_apply, minor_row_apply]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, theta_addition_condition_of_plane_curve, transfer_exponent,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [theta_addition_condition_of_plane_curve, transfer_exponent, hβ, Ne.symm hβ]
  finite_polynomial_system_estimate top bot c hsep := by
    refine ⟨fun v => ?_, weighted_incidence_row_condition (fun β β' => hsep.2 β β') c, fun hk e => weighted_incidence_complementary_minor K hk c e⟩
    rw [weighted_incidence_comp (fun β β' => hsep.2 β β'), add_neg_cancel, weighted_incidence_zero]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem weight_matrix_minor_bound (z : ι → K.C → ℤ) : normalized_weight_polynomial K dep z = weighted_incidence_operator (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep))
    (fun β => (β, true)) (fun β => K.val (z (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [normalized_weight_polynomial, w_arith.G.exists_fraction_of_adjoin_eq, weighted_incidence_operator]

theorem has_value_at_add (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [BlockMatrixModel.val, add_mul, Finset.sum_add_distrib]

end block_frame_and_weight_action_laws

open block_frame_and_weight_action_laws in
theorem core_hypothesis_holds_6 : prime_splitting_hypothesis := by
  intro A n K
  refine ⟨fun σ _ _ _ => block_frame_compatibility K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : FilteredNilpotentGenerators dep, exponent_vector_bound.int (((β, false) : NormalizedWeightCoordinates dep)) = false ∧
      exponent_vector_bound.int (((β, true) : NormalizedWeightCoordinates dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_ne_bot_of_int_flag hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, weight_matrix_minor_bound K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [normalized_weight_polynomial, w_arith.G.exists_fraction_of_adjoin_eq, BlockMatrixModel.val]
  · funext v l
    simp [weight_coordinate_operator, weighted_incidence_operator_1]
  · simp only [weight_coordinate_operator]
    rw [weighted_incidence_comp hsep]
    have h0 : ((fun β : FilteredNilpotentGenerators dep => z (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) + fun β => (-z) (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = 0 := by
      funext β I
      simp
    rw [h0, weighted_incidence_zero]
  · have he : (fun β : FilteredNilpotentGenerators dep => K.val ((z' + z) (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))) =
        fun β => K.val (z' (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) + K.val (z (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) := by
      funext β
      rw [Pi.add_apply, has_value_at_add]
    rw [weight_matrix_minor_bound, weight_matrix_minor_bound, he]
    exact weighted_incidence_complementary_minor K hk _ _
  · rw [weight_matrix_minor_bound]
    exact weighted_incidence_preserves_condition K hk _ P

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
