import P.RadicalMapMaximalIdealOfReducedFibers_M83655

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

private theorem abc_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_div_le {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x / y) ≤ ht x + ht y := by
  unfold AbcStatement_1.ht
  rw [← add_div, div_eq_mul_inv x y]
  gcongr
  calc Height.logHeight₁ (x * y⁻¹) ≤ Height.logHeight₁ x + Height.logHeight₁ y⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = Height.logHeight₁ x + Height.logHeight₁ y := by rw [Height.logHeight₁_inv]

private theorem one_le_logarithmic_field_height (F : Type) [Field F] [NumberField F] : 1 ≤ logarithmic_field_height F := by
  unfold logarithmic_field_height log_discriminant
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith

private theorem size_le_of_genus_bound (hF : siegel_generator_iteration_bounds) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
    hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ N ∧ ∀ x, x ≤ (N + 2) ^ 14 → x ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  obtain ⟨h_le_3110, -, h_loc_23921⟩ := hF 0
  obtain ⟨hmono, ten_101, -, -⟩ := h_loc_23921 (power_growth_bound 0) h_le_3110
  have h1 : (g + 1) ^ 3 ≤ (power_growth_bound 0)^[0 + 1] g :=
    ten_101 0 g (g + 1) 3 (by simp only [Function.iterate_zero, id_eq]; omega) (by norm_num)
  refine ⟨(power_growth_bound 0)^[10] g, hmono 0 10 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) = (power_growth_bound 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (power_growth_bound 0)^[9] ((power_growth_bound 0)^[1] g) := hmono 9 9 _ _ le_rfl h1
      _ = (power_growth_bound 0)^[10] g := (Function.iterate_add_apply _ 9 1 g).symm
  · intro x hx
    have h2 := ten_101 10 g ((power_growth_bound 0)^[10] g + 2) 14 (by omega) (by norm_num)
    calc x ≤ _ := hx
      _ ≤ (power_growth_bound 0)^[11] g := h2
      _ ≤ (power_growth_bound 0)^[81] g := hmono 11 81 g g (by norm_num) le_rfl
      _ = hom_congruence_of_trace_nondegenerate 0 2 g := rfl

private theorem scaled_derivative_valuation_le (N : ℕ) :
    (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) ≤
      (N + 2) ^ 14 := by
  have hm : 2 ≤ N + 2 := by omega
  calc (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)
      ≤ ((N + 2) * (N + 2)) * ((2 * ((N + 2) * (N + 2) * (N + 2) * (N + 2))) * 10 *
          (N + 2) * (N + 2)) := by
        gcongr ?_ * ((?_ * 10) * ?_ * ?_)
        · nlinarith
        · have ha : N * N * (N + 1) * (N + 1) ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            gcongr <;> omega
          have hb : 2 + N ^ 2 ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            have : 2 + N ^ 2 ≤ (N + 2) * (N + 2) := by nlinarith
            calc 2 + N ^ 2 ≤ (N + 2) * (N + 2) * 1 * 1 := by simpa using this
              _ ≤ _ := by gcongr <;> omega
          omega
        · omega
        · omega
    _ = 20 * (N + 2) ^ 8 := by ring
    _ ≤ 64 * (N + 2) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (N + 2) ^ 6 * (N + 2) ^ 8 := by
        apply Nat.mul_le_mul_right
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left hm 6
    _ = (N + 2) ^ 14 := by ring

section Data
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r)

private theorem local_derivation_defect_eq : d.local_derivation_defect s = d.y := by
  rw [NumberFieldBoundParameters.local_derivation_defect]
  simp

private theorem local_derivation_defect_step {j : ℕ} (hj : j < s) :
    d.local_derivation_defect j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.local_derivation_defect (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [NumberFieldBoundParameters.local_derivation_defect]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.local_derivation_defect (j + 1))]

private theorem local_derivation_defect_factorial_bound (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.local_derivation_defect j + 12 * (d.K + 1)) ≤
      2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
  induction n with
  | zero =>
    intro j hn hj
    obtain rfl : j = s := by omega
    rw [local_derivation_defect_eq]
    simp
  | succ n ih =>
    intro j hn hj
    have hjs : j < s := by omega
    have h := ih (j + 1) (by omega) (by omega)
    calc (j + 2).factorial * (d.local_derivation_defect j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.local_derivation_defect (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (local_derivation_defect_step d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.local_derivation_defect (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring

private theorem scaled_pairing_sub_quad_le {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.local_derivation_defect j ≤ d.T := by
  have key : d.local_derivation_defect j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [NumberFieldBoundParameters.local_derivation_defect]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := local_derivation_defect_factorial_bound d (s - j) j rfl h.le
      calc d.local_derivation_defect j ≤ (j + 2).factorial * (d.local_derivation_defect j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.local_derivation_defect j ≤ _ := key
    _ ≤ 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d.T := hT

private theorem ratio_le_absolute_value_constant : d.J / (10 * d.K * d.T) ≤ d.absolute_value_constant := by
  unfold NumberFieldBoundParameters.absolute_value_constant NumberFieldBoundParameters.eval_weighted_homogeneous_scale
  calc d.J / (10 * d.K * d.T) = Real.log (Real.exp (d.J / (10 * d.K * d.T))) :=
        (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

private theorem ceil_div_absolute_value_constant_le {x : ℝ} {C : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (blo_104 : 0 < d.J)
    (hx : x ≤ C * d.J) : ⌈x / d.absolute_value_constant⌉₊ ≤ C * 10 * d.K * d.T := by
  have hK' : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hT' : (0 : ℝ) < d.T := by exact_mod_cast hT
  have hq : 0 < d.J / (10 * d.K * d.T) := by positivity
  have hs := ratio_le_absolute_value_constant d
  have hpos : 0 < d.absolute_value_constant := lt_of_lt_of_le hq hs
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  push_cast
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc x ≤ C * d.J := hx
    _ = C * 10 * d.K * d.T * (d.J / (10 * d.K * d.T)) := by field_simp
    _ ≤ C * 10 * d.K * d.T * d.absolute_value_constant := by gcongr

private theorem auxiliary_index_card_le {B : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (blo_104 : 1 ≤ d.J)
    (hsr : s + r ≤ d.K) (hL : ∀ a, d.L a ≤ B * d.J) (j : ℕ) (k : Fin (s + r)) :
    d.size j k ≤ (B + d.K ^ 2) * 10 * d.K * d.T := by
  have h_loc_16021 : (0 : ℝ) < d.J := by linarith
  have hB : (0 : ℝ) ≤ B * d.J := by positivity
  have exh_100 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.K : ℝ) ^ 2 * d.J := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (((s + r) ^ 2 : ℕ) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hsr 2
    have h0 : (0 : ℝ) ≤ ((s + r) ^ 2 : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (d.K : ℝ) ^ 2 := by positivity
    calc (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (d.K : ℝ) ^ 2 * 1 := by linarith
      _ ≤ (d.K : ℝ) ^ 2 * d.J := by gcongr
  unfold NumberFieldBoundParameters.size
  split_ifs with h
  · apply ceil_div_absolute_value_constant_le d hK hT h_loc_16021
    have hm : max (d.L ⟨k, h.2⟩) 0 ≤ B * d.J := max_le (hL _) hB
    push_cast at exh_100 ⊢
    linarith
  · apply ceil_div_absolute_value_constant_le d hK hT h_loc_16021
    push_cast at exh_100 ⊢
    linarith

private theorem joint_modular_model_le {Z : ℕ} (int_109 : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.local_derivation_defect j ≤ d.T)
    (j : ℕ) : d.exists_joint_modular_model j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
  have hsum : ∑ i, d.size j i ≤ (s + r) * Z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (d.size j) Z (fun i _ => int_109 j i)
  have hsup : Finset.univ.sup (d.size j) ≤ Z := Finset.sup_le fun i _ => int_109 j i
  have h_loc_15793 : d.lower_place_index j ≤ Z := by
    unfold NumberFieldBoundParameters.lower_place_index
    split_ifs
    · exact int_109 _ _
    · exact Nat.zero_le _
  have hlast : d.upper_place_index j ≤ Z := by
    unfold NumberFieldBoundParameters.upper_place_index
    split_ifs
    · exact int_109 _ _
    · exact Nat.zero_le _
  have h1 : d.T * ∑ i, d.size j i ≤ d.T * ((s + r) * Z) := Nat.mul_le_mul_left _ hsum
  have h_loc_23498 := hy j
  unfold NumberFieldBoundParameters.exists_joint_modular_model
  split_ifs
  · have : (d.local_derivation_defect j + 3) * d.lower_place_index j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) h_loc_15793
    omega
  · have : d.local_derivation_defect j * d.upper_place_index j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega

end Data

private theorem quotient_size_coset_estimate {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : NumberFieldBoundParameters F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (h_loc_11784 : quot_of_size_height_bound G)
    (hQ : ∀ a l, Quo_100 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (blo_104 : height_1 c + logarithmic_field_height F ≤ d.J)
    (h_loc_16413 : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (weighted_transpose d.x V l b) + 2 * logarithmic_field_height F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with h_arg_5284
  have hfe := one_le_logarithmic_field_height F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => abc_height_nonneg _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => abc_height_nonneg _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have h_mem_999 : ∑ q, ht (c q) + 1 + logarithmic_field_height F ≤ d.J := by
    unfold height_1 at blo_104; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have h_loc_5629 : ∀ l b, ht (weighted_transpose d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := h_loc_11784 ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 := height_div_le (V b l) (d.x l)
    have h3 : ht (V b l) ≤ M * (d.J + d.K * d.J) := by
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    show ht (V b l / d.x l) ≤ _
    have h4 := hxl l
    push_cast
    nlinarith
  have hsum : ∑ l, ∑ b, ht (weighted_transpose d.x V l b) ≤
      (((s + r) * s : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) := by
    calc ∑ l, ∑ b, ht (weighted_transpose d.x V l b)
        ≤ ∑ _l : Fin s ⊕ Fin r, ∑ _b : Fin s, (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => h_loc_5629 l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have abv_100 : logarithmic_field_height F ≤ d.J := by linarith
  calc d.L a ≤ _ := h_loc_16413 a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring

theorem arithmetic_polynomial_degree_condition_holds : arithmetic_polynomial_degree_condition := by
  intro hF h_loc_11784 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, h_loc_10976, h_loc_15266, hKW, hθ, h_loc_16402, h_le_8422, -, -, blo_104, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, h_loc_16413, -⟩ := hMin
  obtain ⟨h_arg_12179, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, h_loc_11898, hMN, hN⟩ := size_le_of_genus_bound hF g
  have h_loc_9611 : (1 : ℝ) ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
    have : 1 ≤ hom_congruence_of_trace_nondegenerate 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := one_le_logarithmic_field_height F
  have hc1 : 1 ≤ height_1 c := by
    unfold height_1
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => abc_height_nonneg _
    linarith
  have hJ' : height_1 c + logarithmic_field_height F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) h_loc_9611) blo_104
  have hL := quotient_size_coset_estimate d c V h_loc_11784 hQ hx hsr hJ' h_loc_16413
  have int_109 := auxiliary_index_card_le d hK hT (by linarith) hsr hL
  have hy := scaled_pairing_sub_quad_le d hk h_loc_16402
  have h_le_7632 : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have h_le_5949 : d.T ≤ N := by omega
  have h_loc_20193 : (d.K * d.K * (hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have exists_mvpolynomial_of_bivariate := scaled_derivative_valuation_le N
  have h_le_92 : 1 ≤ d.first := le_max_left _ _
  have h_le_1560 : d.first ≤ s := by
    refine max_le hs ?_
    calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have eval_weighted_homogeneous_smul_1 : 0 ≤ d.absolute_value_constant := by
    have := ratio_le_absolute_value_constant d
    have : 0 ≤ d.J / (10 * d.K * d.T) := by
      apply div_nonneg (by linarith)
      positivity
    linarith
  simp only [SplitIndexSystem.RankLevelSizeBounds, NumberFieldBoundParameters.exists_bounded_multiplicities]
  refine ⟨h_le_92, h_le_1560, by rw [local_derivation_defect_eq]; exact hθ, h_arg_12179, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hN _ ?_, fun i => hN _ ?_⟩
    · refine le_trans (joint_modular_model_le d int_109 hy j) (le_trans ?_ exists_mvpolynomial_of_bivariate)
      calc d.T * ((s + r) * _) + _ + (d.T + 3) * _
          ≤ N * (N * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)) +
            (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N +
            (N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) := by
            gcongr
            omega
        _ = _ := by ring
    · refine le_trans (int_109 j i) (le_trans h_loc_20193 (le_trans ?_ exists_mvpolynomial_of_bivariate))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 norm_inv_two_mul_i_le_one
    have eva_108 : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.upper_place_index (i + 1) = d.size (i + 1) i := by
      unfold NumberFieldBoundParameters.upper_place_index
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold NumberFieldBoundParameters.exists_joint_modular_model
    rw [ite_eq_right_of_eq_false _ _ (eq_false eva_108), hlast, Nat.add_sub_cancel]
    exact le_tsub_add
  · refine ⟨d.lower_place_index d.first, ?_, ?_⟩
    · intro i hi
      have h0 : 0 < s + r := by omega
      unfold NumberFieldBoundParameters.lower_place_index
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      unfold NumberFieldBoundParameters.size
      have ha : ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < d.first ∧ ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < s :=
        ⟨h_le_92, hs⟩
      have hb : (i : ℕ) < d.first ∧ (i : ℕ) < s := ⟨hi, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ eval_weighted_homogeneous_smul_1
      gcongr
      exact hmono (Fin.mk_le_mk.2 (Nat.zero_le _))
    · unfold NumberFieldBoundParameters.exists_joint_modular_model
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.RelativeForm_1

namespace is_polynomial_locus
variable {F : Type} [Field F]

theorem det_identity_update_col {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F) :
    ((1 : Matrix ι ι F).updateCol i₀ c).det = c i₀ := by
  have h : c = fun k => ∑ i, c i • (1 : Matrix ι ι F) k i := by
    ext k; simp [Matrix.one_apply]
  conv_lhs => rw [h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one]
  simp

theorem identity_update_col_mul_apply {ι κ : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F)
    (M : Matrix ι κ F) (l : ι) (k : κ) :
    ((1 : Matrix ι ι F).updateCol i₀ c * M) l k = c l * M i₀ k + if l = i₀ then 0 else M l k := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [Matrix.updateCol_self]
  congr 1
  rw [Finset.sum_congr rfl fun m hm => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hm)]]
  simp [Matrix.one_apply]

theorem column_update_matrix_relation {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (i₀ : ι) (a : ι → F)
    (u : F) (hu : u ≠ 0) (ha : a i₀ ≠ 0) (N : Matrix ι κ F) (Y : Matrix ι κ F)
    (B : Matrix κ κ F)
    (h : ((1 : Matrix ι ι F).updateCol i₀ fun l => a l / u)⁻¹ * N = Y * B) (l : ι) (k : κ) :
    u * N l k = ∑ i, (u * (if l = i₀ then 0 else Y l i) + a l * Y i₀ i) * B i k := by
  set A := (1 : Matrix ι ι F).updateCol i₀ fun l => a l / u with hA
  have dif_105 : IsUnit A.det := by
    rw [hA, det_identity_update_col]
    exact (div_ne_zero ha hu).isUnit
  have hN : N = A * (Y * B) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ dif_105, Matrix.one_mul]
  rw [hN, hA, identity_update_col_mul_apply]
  simp only [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  split_ifs
  · simp
    field_simp
  · field_simp
    ring

theorem exists_triangular_valuation_cover (hD : absolute_value_comparison_1) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) :
    M = (valuation_cover_of_finite_data M τ).1 * (valuation_cover_of_finite_data M τ).2 ∧ ∀ i k, k < i → (valuation_cover_of_finite_data M τ).2 i k = 0 := by
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · have hex : ∃ p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F, matrix_factorization_condition M τ p.1 p.2 := by
      obtain ⟨Y, B, h_loc_22259⟩ := hD F ι n M τ h
      exact ⟨(Y, B), h_loc_22259⟩
    have := Classical.epsilon_spec hex
    exact ⟨this.1, this.2.1⟩
  · exact ⟨(Matrix.mul_one M).symm, fun i k hik => Matrix.one_apply_ne hik.ne'⟩

end is_polynomial_locus

open is_polynomial_locus in
theorem polynomial_locus_holds : is_polynomial_locus := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  have hx : ∀ l, d.x l ≠ 0 := hP.2.2.2.2.2.2.2.2.2.2.2.1.ne_zero
  have hu : ∀ a, d.u a ≠ 0 := fun a => (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 a).1
  have wed_100 : ∀ b, d.bool_scalar b ≠ 0 := by
    intro b
    unfold NumberFieldBoundParameters.bool_scalar
    split_ifs
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne')
    · exact one_ne_zero
  refine ⟨by simp [NumberFieldBoundParameters.specialization_at_marked_point, NumberFieldBoundParameters.bool_scalar], fun f => ?_⟩
  dsimp only [NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point]
  refine ⟨fun l => ⟨?_, ?_⟩, rfl, fun j => ⟨?_, ?_, fun l k' => ?_, ?_⟩⟩
  · have hz : d.u (ch.shape f).real ^ (-((ch.shape f).e l)) =
        d.u (ch.shape f).real ^ (-((ch.shape f).e l)).toNat /
          d.u (ch.shape f).real ^ ((ch.shape f).e l).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu _)]
      congr 1
      omega
    rw [hz]
    have := pow_ne_zero ((ch.shape f).e l).toNat (hu (ch.shape f).real)
    field_simp
  · exact div_mul_cancel₀ _ (mul_ne_zero (hx l) (zpow_ne_zero _ (hu _)))
  · intro h i
    simp [h]
  · intro q hq
    exact (exists_triangular_valuation_cover hD _ _).2 _ _ hq
  · have hfr : (d.exists_bounded_multiplicities ch).valuation_comparison_of_linear_forms (d.specialization_at_marked_point ch e) j l k' = d.valuation_comparison_of_linear_forms (ch.π j) j l k' := rfl
    change _ * _ * (d.exists_bounded_multiplicities ch).valuation_comparison_of_linear_forms (d.specialization_at_marked_point ch e) j l k' = _
    rw [hfr]
    have hM : d.indexed_valuation_matrix ch (ch.shape f) j =
        (d.chart_matrix_pair ch f j).1 * (d.chart_matrix_pair ch f j).2 :=
      (exists_triangular_valuation_cover hD _ _).1
    unfold NumberFieldBoundParameters.indexed_valuation_matrix at hM
    rw [Matrix.mul_assoc] at hM
    by_cases hk : (ch.shape f).kind = 1
    · simp only [valuative_matrix, hk, ↓reduceIte] at hM
      have height_bihomogeneous_le := column_update_matrix_relation (ch.shape f).i₀ (fun l => ((ch.shape f).e l : F)) _ (hu _)
        (by exact_mod_cast (hC.1 f).2.2 hk) _ _ _ hM l k'
      rw [Matrix.mul_diagonal] at height_bihomogeneous_le
      simp only [hk, true_and, ↓reduceIte]
      linear_combination height_bihomogeneous_le
    · simp only [valuative_matrix, hk, ↓reduceIte, Matrix.one_mul] at hM
      have h3 := congrFun (congrFun hM l) k'
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h3
      simp only [hk, false_and, ↓reduceIte, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum, ← h3]
      ring
  · rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (wed_100 _)))
end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField

private lemma valuation_cover_diagonal_ne_zero (hD : absolute_value_comparison_1) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (valuation_cover_of_finite_data M τ).2 i i ≠ 0 := by
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · obtain ⟨Y, B, h_loc_22259⟩ := hD F ι n M τ h
    have hs : matrix_factorization_condition M τ (Classical.epsilon fun p :
        Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        matrix_factorization_condition M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => matrix_factorization_condition M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        matrix_factorization_condition M τ p.1 p.2) ⟨(Y, B), h_loc_22259⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma bool_scalar_ne_zero {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r)
    (b : Bool) : d.bool_scalar b ≠ 0 := by
  have eval_weighted_homogeneous_smul_1 : d.eval_weighted_homogeneous_scale ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [NumberFieldBoundParameters.bool_scalar, eval_weighted_homogeneous_smul_1]

theorem polynomial_matrix_estimate : arithmetic_polynomial_height_condition := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_loc_14065.ne_zero l, fun a => ⟨(hK.1 a).1, bool_scalar_ne_zero d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact valuation_cover_diagonal_ne_zero hD _ _ i

end w_arith.FixedDegree_1

end
