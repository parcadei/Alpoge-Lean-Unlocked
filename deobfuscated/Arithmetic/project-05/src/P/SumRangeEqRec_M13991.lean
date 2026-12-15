module
public import P.NumberFieldEstimate_M11679
public import P.ValuationAlgebraMap_M45196
public import P.HtNatCastLeLog_M45908
public import P.ValuationEqExpNegCount_M31468
public import P.DedekindNormConditionHolds_M50559

@[expose] public section

namespace IntegralModel

open AbcStatement_1 Corollaries_1 Polynomial

def dedekind_growth_bound (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem finset_degree_bound_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    dedekind_growth_bound c d k ≤ dedekind_growth_bound c' d k := by
  unfold dedekind_growth_bound
  gcongr with j
  exact h j

private theorem sum_range_eq_rec (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_tower_sum_bound {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (dedekind_growth_bound c) := by
  have exists_mvpolynomial_of_bivariate : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have exists_square_parameter_configuration : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) exists_square_parameter_configuration
  show Computable fun p : ℕ × ℕ => dedekind_growth_bound c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) exists_mvpolynomial_of_bivariate.to_comp).of_eq fun p => ?_
  simp only [dedekind_growth_bound, sum_range_eq_rec]

section Proof

open NumberField IsDedekindDomain Module Corollaries_1.uniform_hyperelliptic_point_bound

private theorem cast_tower_sum_bound (c : ℕ → ℕ) (d k : ℕ) :
    (dedekind_growth_bound c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * towerConst_1 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [dedekind_growth_bound, towerConst_1]
  push_cast
  ring

theorem tower_sum_bound_spec {c : ℕ → ℕ} (hc : polynomial_bound_condition_10 c) :
    prime_polynomial_degree_bound_spec (dedekind_growth_bound c) := by
  classical
  intro d k hk F _ _ hd f hfm h_inj_122 hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := polynomial_height f with h_arg_11003
  set Q := 1 + H + Real.log |(discr F : ℝ)| + finite_prime_weight S with h_loc_22225
  set h_loc_11771 := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with h_loc_23327
  set K : ℝ := 10 + 5 * towerConst_1 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have h_ne_zero_173 : 0 ≤ H := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  have h_ne_zero_829 := log_abs_number_field_discr_nonneg_1 F
  have h_le_6533 := finite_place_sum_nonneg S
  have h_loc_3705 : 1 ≤ Q := by linarith
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have h_le_8131 : 0 ≤ h_loc_11771 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_le_893 : 0 ≤ towerConst_1 d k := by
    simp only [towerConst_1]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [cast_tower_sum_bound]
  change ht x ≤ (1 + h_loc_11771) * K * Q
  have h_loc_2650 : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      height_le_of_monic_root (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + h_loc_11771) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, h_le_2137, h_arg_12758⟩ :=
    exists_extension_of_height_bounds dedekind_norm_condition_holds_1 hfm (by omega) h_loc_3705 (by linarith) h_loc_2650
  rw [hd, h_inj_122] at h_le_2137 h_arg_12758
  set p := f.map (algebraMap F L) with h_loc_5588
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have projection_intertwines_matrix : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := is_integral_of_monic_relation projection_intertwines_matrix hp hr₁
  have hi₂ := is_integral_of_monic_relation projection_intertwines_matrix hp hr₂
  have hi₃ := is_integral_of_monic_relation projection_intertwines_matrix hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have h_loc_18440 : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_loc_18440 _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_loc_18440 _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (h_loc_18440 _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have h_loc_9456 : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (height_le_of_monic_root hfm (h_loc_9456 he)).trans h_loc_2650
  have has_deriv_at_radial_eval : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (h_loc_9456 he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with h_arg_13908
  have prime_bound_le : δ ≠ 0 := by
    simp only [h_arg_13908, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨has_deriv_at_radial_eval hr₁, has_deriv_at_radial_eval hr₂⟩, has_deriv_at_radial_eval hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := primes_above L S ∪ prime_support δ with h_arg_14208
  have h_mem_2306 : ∀ v ∉ T, v.valuation L δ = 1 := fun v wed_100 => by
    by_contra eva_108
    exact wed_100 (Finset.mem_union_right _ ((mem_valuation_support_iff prime_bound_le).2 eva_108))
  set X₀ := algebraMap F L x
  have h_loc_732 : is_integral_outside T X₀ :=
    integral_outside_mono (is_integral_outside.prime_support_algebra_map hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [h_loc_5588, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := integral_roots_local_condition hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ h_loc_732 h_mem_2306 hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with h_loc_20177
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [h_loc_20177] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, global_bound_of_local_estimates⟩ := height_one_discriminant_estimate L T 2 P (by norm_num) hP0 hPow
  have h_le_7061 : is_integral_outside T P := fun v wed_100 => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (h_loc_732 v wed_100) (valuation_le_one_of_is_integral_of_bounded v he))
    rw [h_loc_20177, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have h_loc_12477 : is_integral_outside T (a * β) := by
    refine is_integral_outside.integral_outside_of_pow (n := 2) two_pos fun v wed_100 => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (valuation_le_one_of_is_integral_of_bounded v haI) (h_le_7061 v wed_100)
  have h_loc_2947 := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ h_loc_732
    h_loc_12477 (by rw [← h_loc_20177, hPa]; ring)
  rw [height_algebra_map] at h_loc_2947
  have h_ne_zero_172 : ht a ≤ finite_prime_weight T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := global_bound_of_local_estimates
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_24113 : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := height_eval_derivative_le h_inj_122 (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right matrix_comparison_of_local_data h_loc_3705
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) h_loc_3705
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, h_loc_2650]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [height_sub_le_1 a b, hte ha, hte hb, exc_100, h_loc_3705]
  have h_le_7123 : ht δ ≤ K₁ * Q := by
    have m₁ := height_mul_le_2 (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := height_mul_le_2 (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := height_mul_le_2 (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := height_mul_le_2 ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have h_loc_20820 := height_mul_le_2 (e₁ - e₂) (e₁ - e₃)
    have d₁ := h_loc_24113 hr₁
    have d₂ := h_loc_24113 hr₂
    have d₃ := h_loc_24113 hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have h_loc_8196 : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, h_loc_20820, d₁, d₂, d₃, s₁, s₂, s₃, h_loc_8196]
  have hle_123 : finite_prime_weight T ≤ finite_prime_weight S + 2 * ht δ :=
    (ideal_bound_union_le _ _).trans
      (add_le_add (prime_weight_above_le S) (ideal_height_le_twice_height δ))
  have h_loc_985 := log_abs_number_field_discr_nonneg_1 L
  have adj_101 := finite_place_sum_nonneg T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + finite_prime_weight T := by
    linarith [ht_nonneg_of_number_field a, ht_nonneg_of_number_field e₁, ht_nonneg_of_number_field e₂, ht_nonneg_of_number_field e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + finite_prime_weight T ≤
      K * Q := by
    have h_le_4909 : K * Q = 10 * Q + 5 * (towerConst_1 d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, h_ne_zero_172, h_arg_12758, hle_123, h_le_7123, h_loc_22225, h_ne_zero_173, h_ne_zero_829, h_loc_3705, h_le_4909]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ h_loc_11771 :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        finite_prime_weight T) := h_loc_2947
    _ ≤ h_loc_11771 * (K * Q) := mul_le_mul hc' hB hB0 h_le_8131
    _ ≤ (1 + h_loc_11771) * K * Q := by
      have : (1 + h_loc_11771) * K * Q = h_loc_11771 * (K * Q) + K * Q := by ring
      have h_le_7052 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end IntegralModel
