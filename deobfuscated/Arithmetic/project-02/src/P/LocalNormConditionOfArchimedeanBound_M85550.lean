import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem nonarchimedean_coeff_prod_sub_nat_le_one (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) (T : Finset ℕ) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : base_field))).coeff j) ≤ 1 := by
  have hA : ∀ a : ℕ, v (a : base_field) ≤ 1 := fun a =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    rw [Finset.prod_insert ha, mul_comm]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg]
      exact (mul_le_mul (ih 0) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (wed_100 _ _).trans (max_le (ih j) ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_mul (ih (j + 1)) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)

theorem coeff_prod_sub_nat_le_pow (v : AbsoluteValue base_field ℝ) (wed_100 : ∀ j : ℕ, v j = j) (N : ℕ)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ N) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : base_field))).coeff j) ≤ ((N : ℝ) + 1) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    have ih' := ih (fun m hm => hT m (Finset.mem_insert_of_mem hm))
    have haN : (a : ℝ) ≤ N := by exact_mod_cast hT a (Finset.mem_insert_self a T)
    have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ T.card := by positivity
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha, pow_succ]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg,
        wed_100]
      exact mul_le_mul (ih' 0) (by linarith) (by positivity) h0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (v.add_le _ _).trans ?_
      rw [AbsoluteValue.map_neg, map_mul, wed_100]
      have h1 := ih' j
      have h2 := mul_le_mul (ih' (j + 1)) haN (by positivity) h0
      nlinarith

theorem nonarchimedean_factorial_le_factor (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) {N k : ℕ}
    (hk : 0 < k) (h_loc_21313 : k ≤ N) : v (N.factorial : base_field) ≤ v (k : base_field) := by
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hk h_loc_21313
  rw [hr, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _)
    (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100)

theorem abs_cast_sub_eq_abs_cast (v : AbsoluteValue base_field ℝ) {N l m : ℕ} (hl : l ≤ N) (hm : m ≤ N)
    (hlm : l ≠ m) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ v ((l : base_field) - m) = v (k : base_field) := by
  rcases le_total m l with h | h
  · refine ⟨l - m, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h]
  · refine ⟨m - l, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h, ← AbsoluteValue.map_neg, neg_sub]

theorem local_norm_condition_of_archimedean_bound : local_norm_condition_1 := by
  intro v p c e N Λ t he hΛ exists_weighted_homogeneous_monic_relation
  set q : base_field[X] := (taylor c p).comp (C e * X) with h_arg_1052
  have hqc : ∀ j, q.coeff j = (taylor c p).coeff j * e ^ j := fun j => comp_C_mul_X_coeff
  have h_loc_5649 : ∀ l : ℕ, q.eval (l : base_field) = p.eval (c + l * e) := by
    intro l
    rw [h_arg_1052, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]
    ring_nf
  have h_loc_3709 : q.degree < Λ.card := by
    have h1 : q.natDegree ≤ p.natDegree := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_taylor, natDegree_C_mul_X e he, mul_one]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h1.trans_lt exists_weighted_homogeneous_monic_relation)
  have hinj : Set.InjOn (fun l : ℕ => (l : base_field)) (Λ : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hq := Lagrange.eq_interpolate (v := fun l : ℕ => (l : base_field)) hinj h_loc_3709
  rw [Lagrange.interpolate_apply] at hq
  have hcoeff : ∀ j, q.coeff j = ∑ l ∈ Λ, q.eval (l : base_field) *
      (∏ m ∈ Λ.erase l, ((l : base_field) - m))⁻¹ * (∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j := by
    intro j
    conv_lhs => rw [hq]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, coeff_C_mul, Finset.prod_inv_distrib]
  have h_loc_17349 : ∀ j, v ((taylor c p).coeff j) * v e ^ j = v (q.coeff j) := by
    intro j; rw [hqc, map_mul, map_pow]
  have eva_108 : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Λ.card ≤ N + 1 := by
    calc Λ.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (hΛ l hl).1)
      _ = N + 1 := Finset.card_range _
  have h_loc_11165 : ∀ l ∈ Λ, (Λ.erase l).card ≤ N := by
    intro l hl; rw [Finset.card_erase_of_mem hl]; omega
  have hmem : ∀ l ∈ Λ, ∀ m ∈ Λ.erase l, m ≤ N ∧ m ≠ l := fun l _ m hm =>
    ⟨(hΛ m (Finset.mem_of_mem_erase hm)).1, Finset.ne_of_mem_erase hm⟩
  have exc_101 : 0 ≤ t := by
    obtain ⟨l, hl⟩ := eva_108
    exact (v.nonneg _).trans (hΛ l hl).2
  constructor
  · intro wed_100
    have eq_zero_of_rat_mul_integral : 0 < v (N.factorial : base_field) :=
      v.pos (by exact_mod_cast (Nat.factorial_pos N).ne')
    have hf1 : v (N.factorial : base_field) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100
    have hpos : 0 < v (N.factorial : base_field) ^ N := pow_pos eq_zero_of_rat_mul_integral N
    have h_loc_5629 : ∀ j, ∀ l ∈ Λ, v (N.factorial : base_field) ^ N * v (q.eval (l : base_field) *
        (∏ m ∈ Λ.erase l, ((l : base_field) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j) ≤ t := by
      intro j l hl
      have hD : v (N.factorial : base_field) ^ N ≤ v (∏ m ∈ Λ.erase l, ((l : base_field) - m)) := by
        rw [map_prod]
        calc v (N.factorial : base_field) ^ N ≤ v (N.factorial : base_field) ^ (Λ.erase l).card :=
              pow_le_pow_of_le_one eq_zero_of_rat_mul_integral.le hf1 (h_loc_11165 l hl)
          _ = ∏ m ∈ Λ.erase l, v (N.factorial : base_field) := (Finset.prod_const _).symm
          _ ≤ ∏ m ∈ Λ.erase l, v ((l : base_field) - m) := by
            refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun m hm => ?_
            obtain ⟨k, matrix_comparison_of_local_data, h_loc_21313, hk⟩ :=
              abs_cast_sub_eq_abs_cast v (hΛ l hl).1 (hmem l hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk]; exact nonarchimedean_factorial_le_factor v wed_100 matrix_comparison_of_local_data h_loc_21313
      have hlt_101 : 0 < v (∏ m ∈ Λ.erase l, ((l : base_field) - m)) := hpos.trans_le hD
      rw [map_mul, map_mul, map_inv₀, h_loc_5649]
      have hc := nonarchimedean_coeff_prod_sub_nat_le_one v wed_100 (Λ.erase l) j
      have hp := (hΛ l hl).2
      have height_ratio_le : v (N.factorial : base_field) ^ N * (v (∏ m ∈ Λ.erase l, ((l : base_field) - m)))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hlt_101]; exact hD
      calc v (N.factorial : base_field) ^ N * (v (p.eval (c + l * e)) *
            (v (∏ m ∈ Λ.erase l, ((l : base_field) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j))
          = (v (N.factorial : base_field) ^ N * (v (∏ m ∈ Λ.erase l, ((l : base_field) - m)))⁻¹) *
              v (p.eval (c + l * e)) * v ((∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j) := by ring
        _ ≤ 1 * t * 1 := by
          gcongr
        _ = t := by ring
    have hle : pow_dvd_of_mem_sup_span v p c (v e) ≤ t / v (N.factorial : base_field) ^ N := by
      refine ciSup_le fun j => ?_
      rw [h_loc_17349, le_div_iff₀ hpos, mul_comm, hcoeff]
      obtain ⟨l, hl, hb⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun l : ℕ => q.eval (l : base_field) * (∏ m ∈ Λ.erase l, ((l : base_field) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j) wed_100 eva_108
      exact (mul_le_mul_of_nonneg_left hb hpos.le).trans (h_loc_5629 j l hl)
    rw [le_div_iff₀ hpos] at hle
    linarith
  · intro wed_100
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have h_loc_5629 : ∀ j, ∀ l ∈ Λ, v (q.eval (l : base_field) * (∏ m ∈ Λ.erase l, ((l : base_field) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j) ≤ t * ((N : ℝ) + 1) ^ N := by
      intro j l hl
      have hD : 1 ≤ v (∏ m ∈ Λ.erase l, ((l : base_field) - m)) := by
        rw [map_prod]
        calc (1 : ℝ) = ∏ m ∈ Λ.erase l, (1 : ℝ) := by simp
          _ ≤ _ := by
            refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun m hm => ?_
            obtain ⟨k, matrix_comparison_of_local_data, h_loc_21313, hk⟩ :=
              abs_cast_sub_eq_abs_cast v (hΛ l hl).1 (hmem l            hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk, wed_100]; exact_mod_cast matrix_comparison_of_local_data
      have hc := (coeff_prod_sub_nat_le_pow v wed_100 N (Λ.erase l) (fun m hm => (hmem l hl m hm).1) j).trans
        (pow_le_pow_right₀ hN1 (h_loc_11165 l hl))
      rw [map_mul, map_mul, map_inv₀, h_loc_5649]
      have hp := (hΛ l hl).2
      have hinv : (v (∏ m ∈ Λ.erase l, ((l : base_field) - m)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
      calc v (p.eval (c + l * e)) * (v (∏ m ∈ Λ.erase l, ((l : base_field) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : base_field))).coeff j)
          ≤ t * 1 * ((N : ℝ) + 1) ^ N := by
            gcongr
        _ = t * ((N : ℝ) + 1) ^ N := by ring
    refine ciSup_le fun j => ?_
    rw [h_loc_17349, hcoeff]
    refine (v.sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (h_loc_5629 j)).trans ?_
    rw [nsmul_eq_mul, pow_succ]
    have : (Λ.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
    have h0 : 0 ≤ t * ((N : ℝ) + 1) ^ N := by positivity
    nlinarith

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
