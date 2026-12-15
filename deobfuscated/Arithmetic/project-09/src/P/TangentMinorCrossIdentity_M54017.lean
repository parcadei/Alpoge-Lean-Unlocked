import P.CompatibleLevelOperators_M49103

open scoped BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.submodule_growth_condition

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem sup_pow_add_le (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem prod_mem_ideal_pow_sum {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem pow_le_of_prod_mem {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem centralizer_image_pos : 0 < centralizer_commute_image k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold centralizer_commute_image; positivity

theorem tangent_minor_cross_identity : 0 < assemble_modular_levels k / (k : ℝ) ^ 2 ∧ assemble_modular_levels k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold assemble_modular_levels
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem degree_coeff_bound_pos (j : ℕ) : 0 < tot_100 k s (j + 1) := by
  have := centralizer_image_pos hk
  have := (tangent_minor_cross_identity hk).1
  rw [tot_100, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem twelve_mul_degree_le_succ {j : ℕ} (hj : j < s) : 12 * tot_100 k s j ≤ tot_100 k s (j + 1) := by
  cases j with
  | zero => rw [tot_100, if_pos rfl, mul_zero]; exact (degree_coeff_bound_pos hk 0).le
  | succ j =>
    have e : tot_100 k s (j + 1) = tot_100 k s (j + 1 + 1) * (assemble_modular_levels k / (k : ℝ) ^ 2) := by
      rw [tot_100, tot_100, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (tangent_minor_cross_identity hk).2 (degree_coeff_bound_pos (s := s) hk (j + 1)).le
    linarith

theorem degree_bound_le_twice {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, tot_100 k s (i + 1) ≤ 2 * tot_100 k s j := by
  induction j with
  | zero => simp [tot_100]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := twelve_mul_degree_le_succ hk (show j < s by omega)
    have h3 := degree_coeff_bound_pos (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem scaled_degree_le_quarter (j : ℕ) : centralizer_commute_image k * tot_100 k s j ≤ 1 / 4 := by
  have hq := centralizer_image_pos hk
  rw [tot_100]
  split_ifs
  · norm_num
  · have h1 : (assemble_modular_levels k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (tangent_minor_cross_identity hk).1.le (by linarith [(tangent_minor_cross_identity hk).2])
    have e : centralizer_commute_image k * (1 / (4 * centralizer_commute_image k) * (assemble_modular_levels k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (assemble_modular_levels k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem theta_translate_eq_exp_mul : period_point_functional k s = tot_100 k s 1 * (assemble_modular_levels k / (k : ℝ) ^ 2) / 20 := by
  rw [period_point_functional]; ring

theorem complex_transform_pos : 0 < period_point_functional k s := by
  have := degree_coeff_bound_pos (s := s) hk 0
  have := (tangent_minor_cross_identity hk).1
  rw [theta_translate_eq_exp_mul hk]; positivity

theorem automorphic_norm_le {j : ℕ} (hj : j < s) : 240 * period_point_functional k s ≤ tot_100 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (tangent_minor_cross_identity hk).2 (degree_coeff_bound_pos (s := s) hk 0).le
    rw [theta_translate_eq_exp_mul hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := twelve_mul_degree_le_succ hk hj
    have h3 := degree_coeff_bound_pos (s := s) hk j
    linarith

omit hk in
theorem degree_bound_recurrence {j : ℕ} (hj : j < s) : polynomial_weight k s j = polynomial_weight k s (j + 1) + centralizer_commute_image k * tot_100 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [polynomial_weight, polynomial_weight, e, Finset.sum_insert (by simp)]
  ring

theorem polynomial_weight_antitone {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : polynomial_weight k s j ≤ polynomial_weight k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := degree_bound_recurrence (k := k) (show j < s by omega)
    have := mul_pos (centralizer_image_pos hk) (degree_coeff_bound_pos (s := s) hk j)
    linarith [ih (by omega)]

theorem sqrt_error_le_log_bound (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : polynomial_weight k s j ≤ 2 / 3 := by
  refine (polynomial_weight_antitone hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, tot_100 k s i = ∑ i ∈ Finset.range s, tot_100 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (tot_100 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (degree_bound_le_twice hk (le_refl s)) (centralizer_image_pos hk).le
  have h2 := scaled_degree_le_quarter (s := s) hk s
  have h3 := automorphic_norm_le hk hs
  have h4 := scaled_degree_le_quarter (s := s) hk (0 + 1)
  have h5 : 1 ≤ centralizer_commute_image k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold centralizer_commute_image; nlinarith
  have abv_100 := le_mul_of_one_le_left (degree_coeff_bound_pos (s := s) hk 0).le h5
  rw [polynomial_weight, e]
  linarith

theorem degree_weight_gap {i j : ℕ} (h : i < j) (hj : j ≤ s) : degree_weight_2 k s j + 2 * period_point_functional k s ≤ degree_weight_2 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (complex_transform_pos (s := s) hk).le
  unfold degree_weight_2
  linarith

theorem three_le_transform_mul_size (hs : s ≤ k) : 3 ≤ period_point_functional k s * constantSizeC_1 k := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : period_point_functional k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : assemble_modular_levels k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [assemble_modular_levels]; field_simp
    rw [theta_translate_eq_exp_mul hk, tot_100, if_neg one_ne_zero, e1, centralizer_commute_image, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC_1 k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have abv_100 : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine abv_100.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h_loc_9582 : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h_loc_9582
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end w_arith.ConstantTuple_1.submodule_growth_condition
