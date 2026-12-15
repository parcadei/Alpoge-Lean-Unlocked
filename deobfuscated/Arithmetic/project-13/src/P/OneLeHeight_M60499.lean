import P.RadicalMapMaximalIdealOfReducedFibers_M83655

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem ceil_mul_bounds {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem absolute_value_constant_bounds (d : NumberFieldBoundParameters F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.absolute_value_constant ∧ d.absolute_value_constant ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with h_arg_1444
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have intertwine_transformed_operator : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have height_linear_forms_le : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold NumberFieldBoundParameters.absolute_value_constant NumberFieldBoundParameters.eval_weighted_homogeneous_scale
  rw [← h_arg_1444]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans height_linear_forms_le)
      _ = x + 1 := Real.log_exp _

private def number_field_bound_at_index (d : NumberFieldBoundParameters F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem sum_fin_filter_eq_range (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem sum_initial_eq_range (d : NumberFieldBoundParameters F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, number_field_bound_at_index d i := by
  rw [← sum_fin_filter_eq_range (number_field_bound_at_index d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [number_field_bound_at_index, k.2]

private theorem size_log_bounds (d : NumberFieldBoundParameters F s r) (hl : 0 < d.absolute_value_constant) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.absolute_value_constant ∧
      (d.size j i : ℝ) * d.absolute_value_constant ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.absolute_value_constant := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold NumberFieldBoundParameters.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact ceil_mul_bounds (add_nonneg (hL _).le hN) hl

private theorem size_mul_absolute_value_bounds (d : NumberFieldBoundParameters F s r) (hl : 0 < d.absolute_value_constant) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.absolute_value_constant ∧
      (d.size j i : ℝ) * d.absolute_value_constant ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.absolute_value_constant := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold NumberFieldBoundParameters.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact ceil_mul_bounds hN hl

private theorem auxiliary_index_card_le (d : NumberFieldBoundParameters F s r) (hl : 0 < d.absolute_value_constant) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.absolute_value_constant ≤
      (if i.val < j then number_field_bound_at_index d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.absolute_value_constant) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (size_log_bounds d hl hL    i hij his).2
    simp only [ite_eq_left hij, number_field_bound_at_index, dite_eq_left his]
    linarith
  · have := (size_mul_absolute_value_bounds d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem card_below_le_index (d : NumberFieldBoundParameters F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra global_bound_of_local_estimates_1
        exact absurd (h.trans (hmono (not_lt.mp global_bound_of_local_estimates_1))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem index_succ_le_card_below (d : NumberFieldBoundParameters F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem threshold_le_of_first_le (d : NumberFieldBoundParameters F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := index_succ_le_card_below d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem lt_threshold_or_index_zero (d : NumberFieldBoundParameters F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := card_below_le_index d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem local_derivation_defect_antitone (d : NumberFieldBoundParameters F s r) (j : ℕ) : d.local_derivation_defect (j + 1) ≤ d.local_derivation_defect j := by
  conv_rhs => rw [NumberFieldBoundParameters.local_derivation_defect]
  split_ifs with h
  · rw [NumberFieldBoundParameters.local_derivation_defect, ite_eq_left (by omega)]
  · omega

private theorem defect_pred_eq (d : NumberFieldBoundParameters F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.local_derivation_defect (j - 1) = d.local_derivation_defect j + (2 * d.local_derivation_defect j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, NumberFieldBoundParameters.local_derivation_defect, ite_eq_right (by omega)]

private theorem factorial_defect_bound (d : NumberFieldBoundParameters F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.local_derivation_defect j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.local_derivation_defect (j + 0) = d.y := by rw [NumberFieldBoundParameters.local_derivation_defect, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have h_loc_20176 : d.local_derivation_defect j = d.local_derivation_defect (j + 1) + (2 * d.local_derivation_defect (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [NumberFieldBoundParameters.local_derivation_defect, ite_eq_right (by omega)]
    have hz : d.local_derivation_defect j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.local_derivation_defect (j + 1) + 6 * (d.K + 1)) := by
      rw [h_loc_20176]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.local_derivation_defect j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.local_derivation_defect (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.local_derivation_defect (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem local_defect_factorial_bound (d : NumberFieldBoundParameters F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.local_derivation_defect j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := factorial_defect_bound d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.local_derivation_defect j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.local_derivation_defect j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr

private theorem logarithmic_field_height_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold logarithmic_field_height
  positivity

private theorem one_le_height_1 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height_1 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height_1
  linarith

private theorem polynomial_le_congruence_bound (hF : siegel_generator_iteration_bounds) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  have h := ((hF 0).2.2 (power_growth_bound 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = power_growth_bound 0 g := by simp only [power_growth_bound]; ring

private theorem scale_error_bound_1 {T y K J l N2 bounded_range_condition n j gradient_eq_fderiv_sum G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * gradient_eq_fderiv_sum) (hN2 : 0 ≤ N2) (h_le_2783 : N2 ≤ bounded_range_condition) (hlo_200 : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (eval2_smul_of_is_homogeneous : 3 * K * T * bounded_range_condition + 3 * K * T + T * bounded_range_condition ≤ 7 * P) (h_le_6341 : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (h_loc_21509 : G ≤ J) (h_le_448 : G * gradient_eq_fderiv_sum ≤ J) (hfe : 0 ≤ gradient_eq_fderiv_sum) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) h_le_6341
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn form_nonneg_of_mem (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have h_loc_4856 : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right h_loc_4856 hc0
  have e1 : K * T * N2 ≤ K * T * bounded_range_condition := mul_le_mul_of_nonneg_left h_le_2783 (by positivity)
  have e2 : T * N2 ≤ T * bounded_range_condition := mul_le_mul_of_nonneg_left h_le_2783 (by linarith)
  have spe_100 : T * (n + 1) ^ 2 * gradient_eq_fderiv_sum ≤ P * gradient_eq_fderiv_sum := mul_le_mul_of_nonneg_right h_le_6341 hfe
  have finite_prime_condition_of_max_valuation_diff : 1000 * P * gradient_eq_fderiv_sum ≤ G * gradient_eq_fderiv_sum := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem combined_scale_estimate {T y D K J R Γ SL U Q InvolutionPreservingRepresentation E c n j SeparatingLevelCoordinates fin_100 : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hlo_118 : 0 ≤ R) (hR : R ≤ 2 * K * J) (h_loc_4295 : 2 * K * J ≤ SeparatingLevelCoordinates)
    (special_linear : SL ≤ j * SeparatingLevelCoordinates) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_le_69 : InvolutionPreservingRepresentation ≤ Q + U)
    (h_measurable_7 : SeparatingLevelCoordinates ≤ fin_100) (h_loc_10976 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (blo_104 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + InvolutionPreservingRepresentation + y * fin_100 - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * fin_100) := by
  have h_le_1255 : 0 ≤ SeparatingLevelCoordinates := le_trans (by positivity) h_loc_4295
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have projection_eq_of_bracket_eq_zero : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have transpose_mul_form_eq_form_mul : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have closed_pair_orbit_bound : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hlo_118
  have mul_vec_mem : (2 * y + 1) * R ≤ (2 * y + 1) * SeparatingLevelCoordinates :=
      mul_le_mul_of_nonneg_left (hR.trans h_loc_4295) (by linarith)
  have meromorphic_data : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * SeparatingLevelCoordinates) := mul_le_mul_of_nonneg_left special_linear (by linarith)
  have eip_100 : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * SeparatingLevelCoordinates ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * fin_100 :=
          mul_le_mul_of_nonneg_left h_measurable_7 (by positivity)
  have h_loc_6805 : j * SeparatingLevelCoordinates ≤ K * SeparatingLevelCoordinates := mul_le_mul_of_nonneg_right hj h_le_1255
  have h_loc_2733 : (K + 1) * (2 * K * J) ≤ (K + 1) * SeparatingLevelCoordinates := mul_le_mul_of_nonneg_left h_loc_4295 (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) blo_104
  linarith

private theorem quadratic_error_bound_1 {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem refined_scale_estimate {T y D K J R Γ SL U Q InvolutionPreservingRepresentation E c n j h_loc_19327 exists_preimage_of_mem_degree_zero k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hlo_118 : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (special_linear : SL ≤ K * (h_loc_19327 + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_le_69 : InvolutionPreservingRepresentation ≤ Q + U)
    (h_ne_zero_861 : h_loc_19327 ≤ exists_preimage_of_mem_degree_zero) (h_lt_325 : J ≤ k * h_loc_19327) (hk : 1 ≤ k) (h_mem_1604 : k * Z ≤ T)
    (int_109 : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (h_loc_10976 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (blo_104 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + InvolutionPreservingRepresentation + (y + 3) * exists_preimage_of_mem_degree_zero - T * exists_preimage_of_mem_degree_zero) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have h_loc_4923 : w ≤ Z := by nlinarith
  have h_diff : 0 ≤ Z := hw0.trans h_loc_4923
  have h_le_5885 : Z ≤ T := le_trans (le_mul_of_one_le_left h_diff hk) h_mem_1604
  have h_loc_14361 : 0 ≤ h_loc_19327 := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have projection_eq_of_bracket_eq_zero : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have transpose_mul_form_eq_form_mul : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have closed_pair_orbit_bound : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hlo_118
  have mul_vec_mem : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have meromorphic_data : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (h_loc_19327 + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left special_linear (by linarith)
  have eip_100 : (T - y - 3) * h_loc_19327 ≤ (T - y - 3) * exists_preimage_of_mem_degree_zero := mul_le_mul_of_nonneg_left h_ne_zero_861 (by nlinarith)
  have h_loc_6805 : 0 ≤ (T - w - k * (Z - w)) * h_loc_19327 := mul_nonneg (by nlinarith) h_loc_14361
  have h_loc_2733 : 0 ≤ (Z - w) * (k * h_loc_19327 - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) blo_104
  nlinarith

theorem reduction_hypothesis_holds : arithmetic_polynomial_evaluation_of_core := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ hlo_118 hR hΓ
  obtain ⟨hk, hs, hr, h_arg_14449, h_loc_10976, h_loc_15266, hKW, -, h_loc_16402, h_le_8422, -, -, h_arg_10641, -, -, -, -, hMin, h_loc_1625,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have h_le_2524 : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have h_le_1198 : d.T ≤ g := h_loc_15266.trans h_le_8422
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have h_le_5129 : 6 * (d.local_derivation_defect j + 6 * (d.K + 1)) ≤ Y := by
    refine (local_defect_factorial_bound d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have h_loc_19227 : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := h_loc_16402
  have h_le_5853 : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_7550 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) h_loc_19227
  have h_loc_11725 : 2 * d.local_derivation_defect j + 1 ≤ d.T := by omega
  have hG := polynomial_le_congruence_bound hF g
  generalize hom_congruence_of_trace_nondegenerate 0 2 g = PlaneCurveParametrizationData at hG h_arg_10641
  have h_mem_2016 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (PlaneCurveParametrizationData : ℝ) := by exact_mod_cast hG
  have h_loc_4654 : (0 : ℝ) ≤ PlaneCurveParametrizationData := Nat.cast_nonneg _
  have hfe := logarithmic_field_height_nonneg_1 F
  have hh := one_le_height_1 c
  have h_loc_21509 : (PlaneCurveParametrizationData : ℝ) ≤ d.J := by nlinarith
  have h_le_448 : (PlaneCurveParametrizationData : ℝ) * logarithmic_field_height F ≤ d.J := by nlinarith
  have h_loc_7132 : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) h_mem_2016) h_loc_21509
  have h_loc_16143 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos h_loc_7132 h_loc_16143).le
  obtain ⟨level_ne_one, exc_100⟩ := absolute_value_constant_bounds d hx
  have h_loc_9606 : 0 < d.absolute_value_constant := lt_of_lt_of_le (div_pos h_loc_7132 h_loc_16143) level_ne_one
  have hl : 10 * (d.K : ℝ) * d.T * d.absolute_value_constant ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left exc_100 h_loc_16143.le
    rwa [mul_add, mul_div_cancel₀ _ h_loc_16143.ne', mul_one] at this
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_4501 : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := h_loc_1625 a
    rw [div_lt_iff₀ h_lt_380] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos h_loc_7132 h_lt_380) (h_loc_1625 a)
  set l := d.absolute_value_constant with h_arg_66
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with h_arg_776
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with h_loc_22225
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with h_arg_1752
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [h_loc_22225, h_arg_1752, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have h_loc_2933 := sum_initial_eq_range d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then number_field_bound_at_index d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => auxiliary_index_card_le d h_loc_9606 hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then number_field_bound_at_index d n else 0) + cc) :=
          sum_fin_filter_eq_range (fun n => (if n < j.val then number_field_bound_at_index d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, h_arg_776, h_loc_2933, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (size_mul_absolute_value_bounds d h_loc_9606 i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have h_le_69 : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ h_loc_9606.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_le_1895 : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.local_derivation_defect j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * logarithmic_field_height F) ≤ d.J := by
    have h_le_2783 : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have preserves_sum_symplectic_forms : d.K ≤ g + 1 := by omega
    have coordinate_valuation_data : d.T ≤ g + 1 := by omega
    have h_le_8752 : s + r ≤ g + 1 := by omega
    have h_le_4936 : s + r + 1 ≤ g + 1 := by omega
    have eval2_smul_of_is_homogeneous : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul preserves_sum_symplectic_forms coordinate_valuation_data) (Nat.pow_le_pow_left h_le_8752 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul preserves_sum_symplectic_forms coordinate_valuation_data
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul coordinate_valuation_data (Nat.pow_le_pow_left h_le_8752 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      nlinarith
    have h_le_6341 : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul coordinate_valuation_data (Nat.pow_le_pow_left h_le_4936 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine scale_error_bound_1 (T := d.T) (y := d.local_derivation_defect j) (K := d.K) (l := l)
        (bounded_range_condition := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (PlaneCurveParametrizationData : ℝ)) rfl rfl (by positivity) h_le_2783 h_loc_9606.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast h_arg_14449) (by exact_mod_cast h_loc_11725) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ h_mem_2016 h_loc_21509 h_le_448 hfe
    · exact_mod_cast eval2_smul_of_is_homogeneous
    · exact_mod_cast h_le_6341
  have h_loc_13757 : ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) = d.T - 2 * d.local_derivation_defect j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub h_loc_11725]; push_cast; ring
  rw [h_loc_13757]
  have h_loc_9874 : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast h_loc_10976
  have hy0 : (0 : ℝ) ≤ d.local_derivation_defect j := Nat.cast_nonneg _
  have h_loc_1886 : 2 * (d.local_derivation_defect j : ℝ) + 1 ≤ d.T := by exact_mod_cast h_loc_11725
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * logarithmic_field_height F := by positivity
  have h_loc_16762 : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have h_loc_17870 : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have h_le_7275 : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases differentiable_matrix_germ : j.val = d.first
  ·
    have hb : d.T * d.lower_place_index j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.local_derivation_defect j + 3) * d.lower_place_index j := by
      have h1 : d.lower_place_index j ≤ ∑ i, d.size j i := by
        unfold NumberFieldBoundParameters.lower_place_index; rw [dite_eq_left hs0]; exact h_le_1895 _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have ten_101 : (d.exists_joint_modular_model j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.local_derivation_defect j + 3) * ((d.lower_place_index j : ℝ) * l) - d.T * ((d.lower_place_index j : ℝ) * l) := by
      rw [NumberFieldBoundParameters.exists_joint_modular_model, ite_eq_left differentiable_matrix_germ, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_ne_zero_861 : d.L ⟨0, hs⟩ ≤ (d.lower_place_index j : ℝ) * l := by
      unfold NumberFieldBoundParameters.lower_place_index; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (size_log_bounds d h_loc_9606 hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, h_le_7275]
    have special_linear : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have h_lt_325 := hL ⟨0, hs⟩
      have h_loc_11169 : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [h_arg_776, h_loc_2933]
      calc ∑ n ∈ Finset.range j.val, number_field_bound_at_index d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold number_field_bound_at_index; rw [dite_eq_left hns]
            rcases lt_threshold_or_index_zero d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right h_loc_17870 (by positivity)
    have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h_mem_1604 : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast h_loc_19227
    have h_loc_23723 : 6 * ((d.local_derivation_defect j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast h_le_5129
    have key := refined_scale_estimate hΓ hlo_118 hR special_linear hQ hU h_le_69 h_ne_zero_861 (h_le_4501 _) val_151 h_mem_1604
      (quadratic_error_bound_1 hy0 h_loc_16762 h_loc_23723) h_loc_9874 hy0 hE h_loc_16762 hB h_loc_7132.le
    rw [← ten_101] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm differentiable_matrix_germ)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have h_lt_1037 : j.val - 1 < s + r := by omega
    have h_lt_182 : j.val - 1 < s := by omega
    have hlast : d.upper_place_index j = d.size j ⟨j.val - 1, h_lt_1037⟩ := by
      unfold NumberFieldBoundParameters.upper_place_index; rw [dite_eq_left h_lt_1037]
    have prime_measure_eq_2 : 6 * (d.local_derivation_defect (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (local_defect_factorial_bound d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have factorial_smul_divided_power := defect_pred_eq d hj1 hjs
    have hb : d.local_derivation_defect (j.val - 1) * d.upper_place_index j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.local_derivation_defect j * d.upper_place_index j := by
      have h1 : d.local_derivation_defect (j.val - 1) ≤ d.T := by omega
      have h2 : d.upper_place_index j ≤ ∑ i, d.size j i := by rw [hlast]; exact h_le_1895 _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have ten_101 : (d.exists_joint_modular_model j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.local_derivation_defect j * ((d.upper_place_index j : ℝ) * l) - (d.local_derivation_defect j +
            ((2 * d.local_derivation_defect j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.upper_place_index j : ℝ) * l) := by
      rw [NumberFieldBoundParameters.exists_joint_modular_model, ite_eq_right differentiable_matrix_germ, Nat.cast_sub hb, factorial_smul_divided_power]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_loc_4295 : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, h_lt_182⟩ :=
      threshold_le_of_first_le d hmono _ (by show d.first ≤ j.val - 1; omega)
    have h_measurable_7 : d.L ⟨j.val - 1, h_lt_182⟩ ≤ (d.upper_place_index j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, h_lt_182⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, h_lt_1037⟩ : ℝ) * l :=
        (size_log_bounds d h_loc_9606 hL (j := j.val) ⟨j.val - 1, h_lt_1037⟩ (by show j.val - 1 < j.val; omega)
          h_lt_182).1
      linarith only [h0, h_le_7275]
    have special_linear : SL ≤ j.val * d.L ⟨j.val - 1, h_lt_182⟩ := by
      rw [h_arg_776, h_loc_2933]
      calc ∑ n ∈ Finset.range j.val, number_field_bound_at_index d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, h_lt_182⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold number_field_bound_at_index; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, h_lt_182⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := combined_scale_estimate hΓ hlo_118 hR h_loc_4295 special_linear hQ hU h_le_69 h_measurable_7 h_loc_9874 hy0 h_loc_1886 hE
        (Nat.cast_nonneg _) h_loc_17870 h_loc_16762 hB
      h_loc_7132.le
    rw [← ten_101] at key
    exact key

end w_arith.FixedDegree_1
