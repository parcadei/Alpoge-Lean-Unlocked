module
public import P.IntegralHeightCondition_M15122
public import P.LeIterateOfLeOfLe_M13081
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

def cubic_solution_pair_count_bound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (solution_pairs a b c).encard ≤ G (finrank ℚ F + H)

private lemma log_abs_number_field_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma le_iterate_of_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((polynomial_presentation_property G hG).2.2.2.1 i j b b hij le_rfl)

private lemma window_max_bound {G : ℕ → ℕ} (hG : Num_100 G) (d H X B₀ B₁ finite_feature_condition : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_loc_24104 : finite_feature_condition = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + finite_feature_condition) + G (d + finite_feature_condition))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ h_loc_24104
  obtain ⟨-, -, -, hmono, h_arg_3746, h_loc_102, -⟩ := polynomial_presentation_property G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    le_iterate_of_le_iterate hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_loc_102 b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (h_arg_3746 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have coordinate_variable := (h_arg_3746 4 b _ _ s1 s1).2.2.2.2.2
  have h_loc_9798 := (h_arg_3746 3 b _ _ (hc 1 (by norm_num)) hH).1
  have h_loc_17557 := (h_arg_3746 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) coordinate_variable).2.1
  have h_loc_2538 := (h_arg_3746 6 b _ _ h_loc_17557 (up 6 h_loc_9798 (by norm_num))).2.1
  have a1 := (h_arg_3746 3 b _ _ hH (hc 2400 (by norm_num))).1
  have exi_122 := (h_arg_3746 7 b _ _ (up 7 a1 (by norm_num)) h_loc_2538).1
  have p2 := (h_arg_3746 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) coordinate_variable).2.1
  have h_loc_13013 := (h_arg_3746 6 b _ _ p2 (up 6 h_loc_9798 (by norm_num))).2.1
  have c1 := (h_arg_3746 8 b _ _ exi_122 (up 8 hH (by norm_num))).1
  have c2 := (h_arg_3746 9 b _ _ c1 (up 9 h_loc_13013 (by norm_num))).1
  have evr_100 := (h_arg_3746 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (h_arg_3746 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) exi_122).1
  have e2 := (h_arg_3746 11 b _ _ (up 11 e1 (by norm_num)) evr_100).1
  have hb := (h_arg_3746 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have is_homogeneous_det_1 := (h_arg_3746 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (h_arg_3746 14 b _ _ is_homogeneous_det_1 is_homogeneous_det_1).2.2.2.2.2
  have h_loc_20335 := (h_arg_3746 15 b _ _ gg gg).1
  have preserves_sum_symplectic_forms := (h_arg_3746 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have mul_106 := (h_arg_3746 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) preserves_sum_symplectic_forms).2.1
  have h_loc_5065 := (h_arg_3746 5 b _ _ mul_106 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have h_loc_6375 := (h_arg_3746 5 b _ _ mul_106 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_arg_3746 16 b _ _ (up 16 h_loc_5065 (by norm_num)) h_loc_20335).1
  exact max_le (up 99 h_loc_6375 (by norm_num)) (up 99 tot (by norm_num))

private lemma height_bound_of_fibre_growth (eventually_uniform_galois_estimate : padic_coordinate_height_condition) (h_arg_9243 : coordinate_and_rescaled_coefficient_heights)
    (sum : integral_point_property) {G : ℕ → ℕ} (facts : field_growth_function_condition G) (fibre : linear_ideal_degree_growth_condition G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (h_mem_1800 : ht c ≤ H) (h_le_1965 : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ finite_feature_condition : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_loc_24104 : finite_feature_condition = 100 * (1 + B₀ + B₁)) :
    (solution_pairs a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + finite_feature_condition) + G (finrank ℚ F + finite_feature_condition))) : ℕ) := by
  by_cases h_loc_18716 : (solution_pairs a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_loc_18716.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := elliptic_discriminant_estimate eventually_uniform_galois_estimate h_arg_9243 sum fibre hc hΔ (not_le.1 h_loc_18716)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have h_lt_325 : 0 ≤ L := log_abs_number_field_discr_nonneg F
  have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h_ne_zero_173 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_le_3843 : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_loc_24386
  have h_loc_1607 : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have h_loc_21675 : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have h_loc_2381 : (finite_feature_condition : ℝ) = 100 * (1 + B₀ + B₁) := by rw [h_loc_24104]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨ScaledLaurentMonomialData, -, hh⟩ := eventually_uniform_galois_estimate
  have h_loc_18225 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have h_loc_21985 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_loc_18225]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have homogeneous_component_mem_move : ∀ p ∈ solution_pairs a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ weighted_coordinate_sum (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = weighted_coordinate_sum a b p.1 := by
    intro p hp
    have h_loc_11649 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_loc_11649, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : solution_pairs a b c ⊆ {p ∈ solution_pairs a b c | (B₁ : ℝ) < weighted_coordinate_sum a b p.1} ∪
      {p ∈ solution_pairs a b c | weighted_coordinate_sum a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (weighted_coordinate_sum a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ solution_pairs a b c | (B₁ : ℝ) < weighted_coordinate_sum a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ solution_pairs a b c | (B₁ : ℝ) < weighted_coordinate_sum a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ solution_pairs a b c | (B₁ : ℝ) < weighted_coordinate_sum a b p.1}) trivial hc h_loc_21985 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(homogeneous_component_mem_move q hq.1).1, fun w abv_100 hc' ha hb hw => hq.1.2 w u abv_100 hc' ha hb ?_⟩
        rwa [← h_loc_18225])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(homogeneous_component_mem_move q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have h_loc_13044 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ solution_pairs a b c | weighted_coordinate_sum a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + finite_feature_condition) + G (finrank ℚ F + finite_feature_condition) := by
    have hN := (facts F).2 finite_feature_condition
    refine (curve_card_le_double _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ finite_feature_condition}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_loc_11649, hw⟩ := homogeneous_component_mem_move p hp.1
    have h2 := (h_arg_9243 F _ _ _ _ h_loc_11649 h_loc_21985).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (finite_feature_condition : ℝ)
    linarith
  calc (solution_pairs a b c).encard
      ≤ {p ∈ solution_pairs a b c | (B₁ : ℝ) < weighted_coordinate_sum a b p.1}.encard +
        {p ∈ solution_pairs a b c | weighted_coordinate_sum a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + finite_feature_condition) + G (finrank ℚ F + finite_feature_condition) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem log_estimate_of_fibre_growth (eventually_uniform_galois_estimate : padic_coordinate_height_condition) (h_arg_9243 : coordinate_and_rescaled_coefficient_heights) (sum : integral_point_property)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : field_growth_function_condition G) (fibre : linear_ideal_degree_growth_condition G) : cubic_solution_pair_count_bound G' := by
  intro F _ _ a b c H hc h_mem_1800 h_le_1965 hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨finite_feature_condition, h_loc_24104⟩ : ∃ finite_feature_condition, finite_feature_condition = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (height_bound_of_fibre_growth eventually_uniform_galois_estimate h_arg_9243 sum facts fibre hc h_mem_1800 h_le_1965 hΔ hX hB₀ hB₁ h_loc_24104).trans ?_
  exact_mod_cast (window_max_bound hL.1 _ H X B₀ B₁ finite_feature_condition hX hB₀ hB₁ h_loc_24104).trans (hL.2 _)

end Corollaries_1.Integral
