module
public import P.IntegralHeightCondition_M15122
public import P.UniformWeierstrassEstimate_M03162
public import P.IntegralNumberFieldEstimate_M85716
public import P.RationalPointsSubsetSolutionPairs_M72470
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem elliptic_discriminant_estimate (eventually_uniform_galois_estimate : padic_coordinate_height_condition) (h_arg_9243 : coordinate_and_rescaled_coefficient_heights)
    (sum : integral_point_property) {G : ℕ → ℕ} (fibre : linear_ideal_degree_growth_condition G) {F : Type} [Field F] [NumberField F] {a b c : F}
    (hc : c ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hN : ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) < (solution_pairs a b c).encard) :
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
      ht c + 2400 + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨ScaledLaurentMonomialData, -, hH⟩ := eventually_uniform_galois_estimate
  set N₀ := 2 * G (2 * 10 ^ 6) + 20 with hN₀
  set S := {p ∈ solution_pairs a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : solution_pairs a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (solution_pairs a b c).encard ≤ ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (weierstrass_axis_points_encard_le a b)
        _ = _ := by rw [hN₀]; push_cast; ring
    exact absurd hN (not_lt.mpr this)
  have h_loc_22759 : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have h_loc_11649 : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => weighted_coordinate_sum a b p.1) '' S
  have h_le_6269 : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (h_loc_11649 p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (h_loc_22759.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ weighted_coordinate_sum a b p.1 := fun p hp => csInf_le h_le_6269 ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  have h_loc_3054 := (h_arg_9243 F a b P₀.1 P₀.2 (h_loc_11649 P₀ hP₀) hdisc).2
  have h_le_2929 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← h_le_2929]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * h_loc_11649 p hp
  have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
  obtain ⟨_, ⟨p, hp, rfl⟩, h_loc_22142⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
    (u ^ 4 * a) (u ^ 6 * b) c _ trivial hc (by rw [h_le_2929]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT
    (by rw [hinj.encard_image, hk]; exact hS)
  have hinv := (hH F a b p.1 p.2 (h_loc_11649 p hp) hdisc).2.2.1 u hu
  rw [hinv, hk] at h_loc_22142
  refine ⟨u, hu, ?_⟩
  set L := Real.log |(discr F : ℝ)|
  set E : ℝ := (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) with hE
  have h_loc_1940 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith [log_abs_discr_nonneg_2 F])
  rw [max_eq_right h_loc_1940] at h_loc_22142
  have h1 := hinf p hp
  have h_loc_8826 : 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) = 400 * E := by rw [hE]; ring
  rw [h_loc_8826]
  push_cast at h_loc_22142
  linarith

private lemma le_iterate_of_le_of_le {G : ℕ → ℕ} (hG : Num_100 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((polynomial_presentation_property G hG).2.2.2.1 i j b b hij le_rfl)

private lemma affine_bound_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (d : ℕ) :
    2400 + 400 * G (2 * 10 ^ 6 + d) ≤ G^[99] d := by
  obtain ⟨-, -, -, hmono, h_arg_3746, h_loc_102, -⟩ := polynomial_presentation_property G hG
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] d := fun n hn => hn.trans (h_loc_102 d)
  have hd : d ≤ G^[3] d := hmono 0 3 d d (by norm_num) le_rfl
  have h4 := (h_arg_3746 3 d _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have h5 := (h_arg_3746 4 d _ _ h4 h4).2.2.2.2.2
  have abv_100 := (h_arg_3746 5 d _ _ (le_iterate_of_le_of_le hG d 5 (hc 400 (by norm_num)) (by norm_num)) h5).2.1
  have h7 := (h_arg_3746 6 d _ _ (le_iterate_of_le_of_le hG d 6 (hc 2400 (by norm_num)) (by norm_num)) abv_100).1
  exact le_iterate_of_le_of_le hG d 99 h7 (by norm_num)

private lemma prime_power_window_max_bound {G : ℕ → ℕ} (hG : Num_100 G) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) ≤ G^[99] 0 := by
  obtain ⟨-, -, -, -, h_arg_3746, h_loc_102, -⟩ := polynomial_presentation_property G hG
  have up := fun {x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] 0) (hij : i ≤ j) => le_iterate_of_le_of_le hG 0 j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] 0 := fun n hn => hn.trans (h_loc_102 0)
  have preserves_sum_symplectic_forms := (h_arg_3746 3 0 _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have coordinate_variable := (h_arg_3746 3 0 _ _ (hc (2 * 10 ^ 6 + 1) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have exi_122 := (h_arg_3746 5 0 _ _ (up 5 (hc 2400 (by norm_num)) (by norm_num))
    (h_arg_3746 4 0 _ _ (up 4 (hc 400 (by norm_num)) (by norm_num)) coordinate_variable).2.1).1
  have deformed_anticommutator := (h_arg_3746 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) coordinate_variable).2.1
  have evr_100 := (h_arg_3746 7 0 _ _ (h_arg_3746 6 0 _ _ exi_122 (up 6 deformed_anticommutator (by norm_num))).1 (up 7 (hc 10 (by norm_num)) (by norm_num))).1
  have s1 := (h_arg_3746 7 0 _ _ (up 7 (hc 1 (by norm_num)) (by norm_num)) (up 7 exi_122 (by norm_num))).1
  have s2 := (h_arg_3746 8 0 _ _ s1 evr_100).1
  have hH := (h_arg_3746 9 0 _ _ (up 9 (hc 100 (by norm_num)) (by norm_num)) s2).2.1
  have g1 := (h_arg_3746 10 0 _ _ (up 10 (hc 1 (by norm_num)) (by norm_num)) hH).1
  have prime_weight_term := (h_arg_3746 11 0 _ _ g1 g1).2.2.2.2.2
  have gg := (h_arg_3746 12 0 _ _ prime_weight_term prime_weight_term).1
  have mul_106 := (h_arg_3746 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) preserves_sum_symplectic_forms).2.1
  have h_loc_5065 := (h_arg_3746 5 0 _ _ mul_106 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have h_loc_6375 := (h_arg_3746 5 0 _ _ mul_106 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_arg_3746 13 0 _ _ (up 13 h_loc_5065 (by norm_num)) gg).1
  exact max_le (up 99 h_loc_6375 (by norm_num)) (up 99 tot (by norm_num))

private lemma solution_pairs_encard_le (eventually_uniform_galois_estimate : padic_coordinate_height_condition) (h_arg_9243 : coordinate_and_rescaled_coefficient_heights)
    (sum : integral_point_property) {G : ℕ → ℕ} (facts : field_growth_function_condition G) (fibre : linear_ideal_degree_growth_condition G) {a b : ℚ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (solution_pairs a b 1).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) : ℕ) := by
  set X := G (2 * 10 ^ 6 + 1)
  set B₀ := 2400 + 400 * X
  set B₁ := B₀ + 2 * X + 10
  set finite_feature_condition := 100 * (1 + B₀ + B₁)
  by_cases h_loc_18716 : (solution_pairs a b 1).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_loc_18716.trans (by exact_mod_cast le_max_left _ _)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hL : Real.log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, logHeight₁_one]
  obtain ⟨u, hu, hab⟩ := elliptic_discriminant_estimate eventually_uniform_galois_estimate h_arg_9243 sum fibre one_ne_zero hΔ (not_le.1 h_loc_18716)
  rw [hd, hL, h1] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : ((B₀ : ℕ) : ℝ) = 2400 + 400 * (G (2 * 10 ^ 6 + 1) : ℝ) := by simp only [B₀, X]; norm_cast
    rw [e]; linarith
  obtain ⟨ScaledLaurentMonomialData, -, hh⟩ := eventually_uniform_galois_estimate
  have h_loc_18225 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have h_loc_21985 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_loc_18225]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have homogeneous_component_mem_move : ∀ p ∈ solution_pairs a b 1, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ weighted_coordinate_sum (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = weighted_coordinate_sum a b p.1 := by
    intro p hp
    have h_loc_11649 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_loc_11649, (hh ℚ a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : solution_pairs a b 1 ⊆ {p ∈ solution_pairs a b 1 | (B₁ : ℝ) < weighted_coordinate_sum a b p.1} ∪
      {p ∈ solution_pairs a b 1 | weighted_coordinate_sum a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (weighted_coordinate_sum a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ solution_pairs a b 1 | (B₁ : ℝ) < weighted_coordinate_sum a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ solution_pairs a b 1 | (B₁ : ℝ) < weighted_coordinate_sum a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 ℚ
      (u ^ 4 * a) (u ^ 6 * b) 1 ((fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ solution_pairs a b 1 | (B₁ : ℝ) < weighted_coordinate_sum a b p.1}) trivial one_ne_zero h_loc_21985 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(homogeneous_component_mem_move q hq.1).1, fun w abv_100 hc' ha hb hw => hq.1.2 w u abv_100 hc' ha hb ?_⟩
        rwa [← h_loc_18225])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk, hd, hL, h1] at hp
    dsimp only at hp
    rw [(homogeneous_component_mem_move q hq.1).2] at hp
    have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    rw [max_eq_right (by positivity)] at hp
    have := hq.2
    simp only [B₁, B₀, X] at this hab'
    push_cast at this hab' hp
    linarith
  have hlo : {p ∈ solution_pairs a b 1 | weighted_coordinate_sum a b p.1 ≤ B₁}.encard ≤ G (1 + finite_feature_condition) + G (1 + finite_feature_condition) := by
    have hN := (facts ℚ).2 finite_feature_condition
    rw [hd] at hN
    refine (curve_card_le_double _ (fun x => x ^ 3 + a * x + b) {x : ℚ | ht x ≤ finite_feature_condition}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_loc_11649, hw⟩ := homogeneous_component_mem_move p hp.1
    have h2 := (h_arg_9243 ℚ _ _ _ _ h_loc_11649 h_loc_21985).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (finite_feature_condition : ℝ)
    simp only [finite_feature_condition]
    push_cast
    linarith
  calc (solution_pairs a b 1).encard
      ≤ {p ∈ solution_pairs a b 1 | (B₁ : ℝ) < weighted_coordinate_sum a b p.1}.encard +
        {p ∈ solution_pairs a b 1 | weighted_coordinate_sum a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (1 + finite_feature_condition) + G (1 + finite_feature_condition) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem integral_extension_estimate_1 : integral_height_condition_12 := by
  intro eventually_uniform_galois_estimate h_arg_9243 sum G G' hlift facts fibre
  have hG := hlift.1
  have h_le_2507 : 2 * G (2 * 10 ^ 6) + 25 ≤ G' 0 := by
    have := (affine_bound_le_iterate hG 0).trans (hlift.2 0)
    simp only [add_zero] at this
    omega
  refine ⟨fun a b hΔ h_loc_10644 => ?_, fun F _ _ a b c hc hΔ hN => ?_⟩
  · have h_ne_zero_531 : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    refine (Set.encard_le_encard (rational_points_subset_solution_pairs                        h_loc_10644)).trans
      ((solution_pairs_encard_le eventually_uniform_galois_estimate h_arg_9243 sum                              facts fibre h_ne_zero_531).trans ?_)
    exact_mod_cast (prime_power_window_max_bound hG).trans (hlift.2 0)
  · obtain ⟨u, hu, h⟩ := elliptic_discriminant_estimate eventually_uniform_galois_estimate h_arg_9243 sum fibre hc hΔ
      (lt_of_le_of_lt (by exact_mod_cast h_le_2507) hN)
    refine ⟨u, hu, h.trans ?_⟩
    have hL := log_abs_discr_nonneg_2 F
    have hK : (2400 : ℝ) + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (affine_bound_le_iterate hG _).trans (hlift.2 _)
    have hX : (0 : ℝ) ≤ G (2 * 10 ^ 6 + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]

end Corollaries_1.Integral
